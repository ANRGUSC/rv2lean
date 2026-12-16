"""Reconstruct development milestones from checked-in results, without running Lean."""
from collections import Counter
import csv
import json
import re
from hashlib import sha256
from adaptive import HERE, read_ledger, score, require


def read(name):
    with (HERE/(name+".csv")).open() as f:
        return list(csv.DictReader(f))


def key(r):
    return r["project"],r["symbol"]


def report(name,values):
    counts = Counter(values.values())
    total = counts[1]+counts[2]
    print(f"{name:20} {counts[2]:3} {counts[1]:3} {total:3}/800 {total/8:.3f}%")


def ledger(name,outstanding,manifest,previous):
    rows = read(name)
    require(len(rows)==len(outstanding) and {key(r) for r in rows}==outstanding,
            'expected exactly the previously unresolved development entries')
    stages = read(name+'-stages')
    require({key(s) for s in stages}==outstanding,'incorrect stage cohort')
    for r in rows:
        k = key(r)
        require(r['sha256']==manifest[k] and r['status'] in ('closed','linked','failed'),
                'invalid composition record')
        parts = [s for s in stages if key(s)==k]
        require(max(int(s['tree_kib']) for s in parts)==int(r['tree_kib']) and
                sum(int(s['cpu_ms']) for s in parts)==int(r['cpu_ms']) and
                sum(int(s['wall_ms']) for s in parts)<=int(r['elapsed_ms'])+len(parts) and
                max(int(s['rss_kib']) for s in parts)==int(r['rss_kib']) and
                sum(int(s['tree_kib_s']) for s in parts)==int(r['tree_kib_s']),'invalid accounting')
        if r['status']=='failed':
            require(not r['proof_sha256'] and int(parts[-1]['exit']),'invalid failure')
            continue
        require(not r['failure'] and int(r['cuts'])>=0 and int(r['steps'])>=int(r['pcs'])>0 and
                all(s['exit']=='0' and s['timeout']=='False' for s in parts) and
                re.fullmatch('[0-9a-f]{64}',r['proof_sha256']) and int(r['source_bytes'])>0,
                'missing kernel check or proof digest')
        extended = r['status']=='linked'
        require(extended==bool(r['provider'])==bool(r['provider_sha256'])==(int(r['sites'])>0)
                and int(r['calls'])>=int(r['sites']),'provider classification mismatch')
        prefix = ['compile','link','generate'] if extended else ['generate']
        require([s['stage'] for s in parts] in
                (prefix+['lean'],prefix+['image','summary','witness']),'incomplete check')
        if extended:
            require(k in previous and re.fullmatch('[0-9a-f]{64}',r['provider_sha256']),
                    'missing provider digest or open caller')
    pool = json.loads((HERE/(name+'-pool.json')).read_text())
    require(all(pool[f]>0 for f in ('peak_kib','kib_s','elapsed_ms','jobs','seconds')) and
            pool['elapsed_ms']>=max(int(r['elapsed_ms']) for r in rows),'invalid pool accounting')
    return rows


def composition(values):
    """Reconstruct disjoint outcomes, refusing stale or incomplete records."""
    from check import LOCKS
    raw = (HERE/'dev.jsonl').read_bytes()
    require(sha256(raw).hexdigest()==LOCKS['dev'][1],'development manifest drift')
    manifest = {key(r):r['sha256'] for r in map(json.loads,raw.splitlines())}
    outstanding = {k for k,v in values.items() if not v}
    previous = {key(r) for r in read('frontier') if r['status']=='conditional'}
    from layouts import PROVIDERS
    pilot = ledger('composition-pilot',outstanding,manifest,previous)
    rows = ledger('composition',outstanding,manifest,previous)
    require(all(r['provider']==PROVIDERS.get(r['symbol'],'') for r in rows+pilot),
            'wrong callback implementation')
    require(all(r['status']!='failed' for r in rows),'unexpected failure in the completed replay')
    linked = {key(r) for r in rows if r['status']=='linked'}
    for r in rows:
        if r['status']=='closed':
            values[key(r)] = 1 if int(r['cuts']) else 2
    callers = previous & outstanding
    require(len(callers)==11,'incorrect postcondition cohort')
    effects = ledger('composition-effects',callers,manifest,previous)
    initial = {key(r):r for r in ledger('composition-empty',callers,manifest,previous)}
    originals = {key(r):r for r in rows}
    for r in effects:
        old = originals[key(r)]
        require(initial[key(r)]['status']==old['status'] and
                r['provider']==old['provider'],'unexpected provider change')
        require(r['status'] in ('linked','closed') and r['sha256']==manifest[key(r)] and
                r['provider_sha256']==old['provider_sha256'] and r['status']==old['status'] and
                re.fullmatch('[0-9a-f]{64}',r['proof_sha256']) and r['proof_sha256']!=old['proof_sha256'],
                'inconsistent postcondition replay')
    require(len(linked)==len(PROVIDERS),'incomplete provider set')
    report('Original + new',values)
    print('Conditional only',len(linked),'with checked external instances, unresolved',
          len(outstanding-linked-{k for k in outstanding if values[k]}))


def main():
    groups = read_ledger(HERE/"adaptive.csv")
    keys = {key(g[0]) for g in groups}
    for file,field,label in [("dev-results","baseline","Baseline"),("dev-results","candidate","Automatic"),
                             ("contracts-results","status","Contracts")]:
        rows = read(file)
        require(len(rows)==800 and {key(r) for r in rows}==keys,"wrong cohort")
        report(label,{key(r):2 if r[field]=="total" else 0 for r in rows})
    values = dict.fromkeys(keys,0)
    for file in ("dev-domains","dispatch","recovery"):
        for r in read(file):
            if r["method"] and r.get("status","total")=="total":
                values[key(r)] = max(values[key(r)],1 if int(r["blocked"]) else 2)
        report(file,values)
    values = {key(g[0]):max(map(score,g)) for g in groups}
    report("Adaptive replay",values)
    late = read("late")+read("memory")+read("frontier")
    for tier in ("repair","regions","smt","joint","stack","fields","deep","latch","callee","wide","extended"):
        rows = [r for r in late if r["tier"]==tier]
        for r in rows:
            values[key(r)] = max(values[key(r)],score(r))
        report(tier,values)
        print("  attempts",len(rows),"CPU s",sum(int(r["cpu_ms"]) for r in rows)/1000,
              "wall sum s",sum(int(r["wall_ms"]) for r in rows)/1000,
              "peak KiB",max((int(r["rss_kib"]) for r in rows),default=0))

    for name in ("speed-after","speed-recovery","speed-large","speed-precision","speed-forward","speed-final"):
        for r in read(name):
            require(key(r) in keys,"unknown development function")
            if r.get("winner","1")=="1" and r["status"]=="total":
                require(bool(r.get("digest") or r.get("proof_sha256")),"missing proof digest")
                values[key(r)] = max(values[key(r)],score(r))
        report(name,values)
    composition(values)


if __name__=="__main__":
    main()
