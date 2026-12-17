"""Cross-check the post-disclosure and strict-extension ledgers without replaying Lean."""
from collections import Counter, defaultdict
import csv
import json
import re

from blind_report import HERE, key, require, score, report


def read(label):
    with (HERE/(label+'.csv')).open() as f:
        return list(csv.DictReader(f))


def resource(label,rows):
    data=json.loads((HERE/(label+'-pool.json')).read_text())
    print(label,len(rows),'checks',round(data['elapsed'],2),'wall s',
          round(sum(int(r['cpu_ms']) for r in rows)/1000,2),'child CPU s',
          round(data['pool_peak_kib']/2**20,3),'peak GiB',
          round(data['pool_kib_s']/2**20,2),'GiB s')


def providers(name,expected,manifest):
    cases=read(name)
    require(len(cases)==len(expected) and set(map(key,cases))==expected,'provider keys')
    for r in cases:
        require(r['status']=='linked' and r['sha256']==manifest[key(r)]
                and int(r['calls'])>=int(r['sites'])>0 and
                all(re.fullmatch('[0-9a-f]{64}',r[k]) for k in ('proof_sha256','provider_sha256')),
                'unchecked provider')
    stages=read(name+'-stages')
    require(all(r['exit']=='0' and r['timeout']=='False' for r in stages),'provider failure')
    for r in cases:
        group=[s for s in stages if key(s)==key(r)]
        require([s['stage'] for s in group]==['compile','link','generate','lean'] and
                sum(int(s['cpu_ms']) for s in group)==int(r['cpu_ms']),'bad provider stages')
    print(name,len(cases),'linked',sum(int(r['calls']) for r in cases),'probe calls',
          sum(int(r['cuts'])>0 for r in cases),'restricted')


def post():
    hashes={key(r):r['sha256'] for name in ('test','blind') for r in
            map(json.loads,(HERE/(name+'.jsonl')).read_text().splitlines())}
    frozen=report()
    new=read('post-blind')
    remaining=set(map(key,map(json.loads,(HERE/'blind.jsonl').read_text().splitlines())))-frozen.keys()
    wins=score(new,remaining)
    require(len(wins)==len(remaining)==3,'post-disclosure closure drift')
    resource('post-blind',new)
    print('post-disclosure union',Counter({**frozen,**wins}.values()))
    providers('post-providers',{k for k,v in frozen.items() if v=='conditional'},hashes)
    providers('replay-providers',{key(r) for r in read('heldout-callbacks') if r['status']=='conditional'},hashes)


def extensions(check_sources=False):
    from generalize import inventory
    pairs=inventory()
    index={key(x):r.get('digest') or r.get('proof_sha256') for x,r in pairs}
    cases={key(x):x for x,r in pairs}
    require(len(index)==377,'restricted cohort mismatch')
    proposed=set()
    proofs={}
    for label in ('extensions','recovered','branches'):
        inv=read(label+'-inventory')
        require(len(inv)==len(index) and {key(r):r['old_digest'] for r in inv}==index,'prior digests')
        expected={key(r):int(r['candidates']) for r in inv if int(r['candidates'])}
        require(not proposed.intersection(expected),'duplicate proposal cohort')
        proposed.update(expected)
        rows=read(label)
        groups=defaultdict(list)
        for r in rows:
            groups[key(r)].append(r)
        require(groups.keys()==expected.keys(),'incomplete checking pass')
        for k,group in groups.items():
            for i,r in enumerate(group):
                require(r['attempt'] in ('path'+str(i),'metadata'+str(i)) and
                        re.fullmatch('[0-9a-f]{64}',r['sha256']),'candidate order')
                if check_sources:
                    from hashlib import sha256
                    from check_extensions import authenticate
                    x=cases[k]
                    src=HERE/'build'/label/x['sha256'][:16]/(r['attempt']+'.lean')
                    require(sha256(src.read_bytes()).hexdigest()==r['sha256'],'source drift '+str(src))
                    authenticate(x,src.read_text(),r['attempt'].startswith('path'))
                if r['status']=='strict':
                    require(r['exit']=='0' and r['timeout']=='False' and i+1==len(group),'strict audit')
                    proofs[k]=r['attempt'][:-1]
            require(len(group)<=expected[k] and (k in proofs or len(group)==expected[k]),'unattempted proof')
        resource(label,rows)
        print('final outcomes',Counter(group[-1]['status'] for group in groups.values()))
    print('strict',len(proofs),'of',len(proposed),'proposed, among',len(index),Counter(proofs.values()))
    prior={key(r) for r in read('speed-before-wider') if r['strict']=='1'}
    print('overlap with previous strict functions',len(prior.intersection(proofs)))
    for split in ('dev','test'):
        keys=set(map(key,map(json.loads,(HERE/(split+'.jsonl')).read_text().splitlines())))
        print(split,len(keys.intersection(proofs)),'of',len(keys.intersection(index)))


def paired():
    for label in ('batch-study','compiled-study','term-study','frame-study'):
        rows=read(label)
        require(all(r['exit']=='0' and r['timeout']=='False' for r in rows),'failed check')
        cohorts=[]
        for mode in sorted({r['mode'] for r in rows}):
            group=[r for r in rows if r['mode']==mode]
            symbols=[s for r in group for s in r['symbols'].split()] if 'symbols' in group[0] else list(map(key,group))
            cohorts.append(symbols)
            print(label,mode,*[round(sum(int(r[c]) for r in group)/1000,3)
                               for c in ('wall_ms','cpu_ms')],
                  round(max(int(r['rss_kib']) for r in group)/2**20,3),
                  round(sum(float(r['pool_kib_s']) for r in group)/2**20,2))
        require(len(cohorts)==2 and cohorts[0]==cohorts[1] and len(cohorts[0])==32,'unpaired study')


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-sources',action='store_true',help='also check local extension digests and ELF instructions')
    args=parser.parse_args()
    post()
    paired()
    extensions(args.check_sources)
