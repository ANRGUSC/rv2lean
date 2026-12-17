"""Check proposed strict unions and compare every emitted instruction to its ELF."""
import hashlib, time, threading, json
from concurrent.futures import ThreadPoolExecutor, as_completed
from collections import Counter
from generalize import inventory,save,read,build,HERE,key,require,budget
from composition import audit
from paired import monitor

def authenticate(x,text,dual):
    raw=(build.OUT/x['project']/'images'/(x['symbol']+'.elf')).read_bytes()
    require(hashlib.sha256(raw).hexdigest()==x['sha256'],'wrong ELF')
    from portfolio import authenticate as compare
    compare(raw,text,x['address'],dual)

def check(item,label):
    x,r=item
    folder=build.OUT/label/x['sha256'][:16]
    group=[]
    for src in sorted(folder.glob('*.lean'),key=lambda p:p.stem[-1]):
        code=src.read_text()
        dual=src.name.startswith('path')
        authenticate(x,code,dual)
        log=src.with_suffix('.log')
        stats=budget.measure(['lean','-j1','-M2400','-s65536','-DwarningAsError=true',src],log,90)
        status='timeout' if stats['timeout'] else 'unchecked'
        if stats['exit']==0 and not stats['timeout']:
            expected=['Combined.'+n for n in ('preserve','retain','strict','transform_correct','transform_frame')] if dual else [
                'Case'+x['sha256'][:16]+'.Wider.'+n for n in ('preserve','strictly_larger','transform_correct','transform_frame')]
            audit(log.read_text(),expected)
            status='strict'
        elif 'is false' in log.read_text(errors='replace'):
            status='witness rejected'
        group.append(dict(project=x['project'],symbol=x['symbol'],attempt=src.stem,status=status,**stats,
                          source_bytes=src.stat().st_size,sha256=hashlib.sha256(src.read_bytes()).hexdigest()))
        if status=='strict':break
    require(group,'missing candidate')
    return group

def main(label='extensions'):
    cases=inventory()
    rows=read(label+'-inventory')
    require([key(x) for x,r in cases]==list(map(key,rows)),'wrong cohort')
    selected=[pair for pair,r in zip(cases,rows) if int(r['candidates'])]
    selected.sort(key=lambda p:max(q.stat().st_size for q in (build.OUT/label/p[0]['sha256'][:16]).glob('*.lean')))
    stats=dict(pool_peak_kib=0,pool_kib_s=0.)
    stop=threading.Event()
    th=threading.Thread(target=monitor,args=(stop,stats),daemon=True)
    start=time.monotonic()
    th.start()
    groups={}
    try:
        with ThreadPoolExecutor(3) as pool:
            tasks={pool.submit(check,p,label):key(p[0]) for p in selected}
            for t in as_completed(tasks):
                groups[tasks[t]]=t.result()
                print(len(groups),len(selected),Counter(g[-1]['status'] for g in groups.values()),flush=True)
    finally:
        stop.set()
        th.join()
    stats.update(elapsed=time.monotonic()-start,jobs=3,seconds=90)
    save(HERE/(label+'.csv'),[r for x,_ in cases for r in groups.get(key(x),[])])
    (HERE/(label+'-pool.json')).write_text(json.dumps(stats,indent=2)+'\n')

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('label',nargs='?',choices=['extensions','recovered','branches'],default='extensions')
    main(parser.parse_args().label)
