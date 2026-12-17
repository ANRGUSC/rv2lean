"""Validate the frozen campaign, count one result per ELF and report resources."""
from collections import Counter,defaultdict
import csv
import hashlib
import json
from pathlib import Path
import re

HERE=Path(__file__).resolve().parent
FREEZE='2c8c8cabfdcb7c4bb3dba3be4cbb75e6d8ae7e84'
MANIFEST='c6923150ebbe604a02cc20da6b1ae2d0fc88917574715e599e3f9fb3e6ff1a66'

def require(ok,why):
    if not ok: raise ValueError(why)

def key(x):
    return x['project'],x['symbol']

def score(rows,expected,callback=False):
    grouped=defaultdict(list)
    for r in rows:
        grouped[key(r)].append(r)
    require(set(grouped)==expected,'retry cohort mismatch')
    winners={}
    for k,attempts in grouped.items():
        if callback:
            require([r['sparse'] for r in attempts] in (['0'],['0','1']),'callback order')
            selected=[r for r in attempts if r['status']=='conditional']
            require((selected and selected==attempts[-1:]) or
                    (not selected and len(attempts)==2),'incomplete callback pass')
        else:
            require(all(r['winner'] in ('0','1') for r in attempts),'bad winner flag')
            selected=[r for r in attempts if r['winner']=='1']
            require(len(selected)<=1 and bool(selected)==any(r['status']=='total' for r in attempts),
                    'winner mismatch')
        if not selected: continue
        r,=selected
        require(re.fullmatch('[0-9a-f]{64}',r['digest']) and int(r['proof_bytes'])>0,
                'missing proof identity')
        require(int(r['cuts'])>=0,'negative refusal count')
        if callback:
            require(int(r['callbacks'])>0 and r['exit']=='0' and r['timeout']=='False',
                    'no checked callback')
            category='conditional'
        else:
            method=r['method']
            require(r['status']=='total' and method.removeprefix('restricted-') in
                    ('inputs','fields','descriptors'),'invalid proof class')
            require(method.startswith('restricted-')==bool(int(r['cuts'])),'refusal mismatch')
            category='restricted' if int(r['cuts']) else 'no-refusals'
        winners[k]=category
    return winners

def report():
    data=(HERE/'blind.jsonl').read_bytes()
    require(hashlib.sha256(data).hexdigest()==MANIFEST,'manifest drift')
    cases=list(map(json.loads,data.splitlines()))
    pending=set(map(key,cases))
    require(len(pending)==len(cases)==200,'cohort mismatch')
    results={}
    for arm,jobs in [('15',4),('90',4),('600',2),('callbacks',2)]:
        if not pending: break
        label='blind-'+arm
        pool=json.loads((HERE/(label+'-pool.json')).read_text())
        with (HERE/(label+'.csv')).open() as f:
            rows=list(csv.DictReader(f))
        callback=arm=='callbacks'
        require(pool['jobs']==jobs and pool['cases']==len(pending),'wrong pool')
        if callback:
            require(pool['seconds_per_attempt']==30,'wrong callback budget')
        else:
            require(pool['seconds']==int(arm) and pool['manifest_sha256']==MANIFEST and
                    pool['revision']==FREEZE,'wrong revision or budget')
        wins=score(rows,pending,callback)
        results.update(wins)
        pending.difference_update(wins)
        cpu=sum(int(r['cpu_ms'] or 0) for r in rows)/1000
        proof=sum(int(r['proof_bytes']) for r in rows if r.get('winner')=='1' or r['status']=='conditional')
        print(label,pool['cases'],len(wins),dict(Counter(results.values())),
              f"wall {pool['elapsed']:.2f} s, child CPU {cpu:.2f} s, "
              f"peak {pool['pool_peak_kib']/2**20:.3f} GiB, "
              f"integral {pool['pool_kib_s']/2**20:.2f} GiB s, {proof} bytes")
        print('attempts',dict(Counter(r['status'] for r in rows)))
    for project in sorted({p for p,s in map(key,cases)}):
        print(project,dict(Counter(results.get(key(x),'unresolved') for x in cases
                                   if x['project']==project)))
    print('unresolved',sorted(pending))
    return results

if __name__=='__main__': report()
