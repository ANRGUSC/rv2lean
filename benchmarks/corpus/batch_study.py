"""Paired, order-balanced rechecking of 32 SHA-ordered development certificates."""
from pathlib import Path
import json,hashlib,threading
from types import SimpleNamespace
from generalize import HERE,build,read,key,save,require,budget,lift,firmware
from inputs import with_inputs
from return_rules import append_rules
from recheck_batch import command,response
from paired import monitor

def sources(root):
    records={key(r):r for r in read('speed-final') if r['tier']=='standard' and
             r['winner']=='1' and r['method']=='inputs'}
    entries=sorted((x for x in map(json.loads,(HERE/'dev.jsonl').read_text().splitlines())
                    if key(x) in records),key=lambda x:x['sha256'])[:32]
    lift.prepared=True
    for x in entries:
        name='Case'+x['sha256'][:16]
        raw=(build.OUT/x['project']/'images'/(x['symbol']+'.elf')).read_bytes()
        require(hashlib.sha256(raw).hexdigest()==x['sha256'],'ELF drift')
        args=SimpleNamespace(symbol=None,address=x['address'],size=x['bytes'],auto=True,
                             include=[],target=[],explore=False,sparse=False,esp32_c3=False,idf_app=None)
        report=dict(sha256=x['sha256'],_prepared=True)
        span,data=firmware.select(raw,args,report)
        src=lift.generate(raw,name,report=report,selection=span,auto=True)
        if data: src=src.replace('def image :',data+'def image :',1)
        src=with_inputs(append_rules(src,name),name)
        require(hashlib.sha256(src.encode()).hexdigest()==records[key(x)]['digest'],'proof drift '+name)
        path=root/(name+'.lean')
        path.write_text(src)
        yield path,x

def main():
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiled',type=Path,help='path to the compiled tools/Batch.lean runner')
    compiled=parser.parse_args().compiled
    label='compiled-study' if compiled else 'batch-study'
    root=build.OUT/label
    root.mkdir(exist_ok=True)
    pairs=list(sources(root))
    require(len(pairs)==32,'incomplete cohort')
    print('sources',len(pairs),flush=True)
    rows=[]
    for i in range(0,len(pairs),8):
        block=pairs[i:i+8]
        for mode in (('single','batch') if i%16==0 else ('batch','single')):
            jobs=[block] if mode=='batch' else [[p] for p in block]
            for j,job in enumerate(jobs):
                files=[p for p,x in job]
                log=root/f'{mode}-{i}-{j}.log'
                stats=dict(pool_peak_kib=0,pool_kib_s=0.)
                stop=threading.Event()
                th=threading.Thread(target=monitor,args=(stop,stats),daemon=True)
                th.start()
                try:
                    cmd=(([compiled,*files] if compiled else command(files)) if mode=='batch' else
                         ['lean','-j1','-M2400','-s65536','-DwarningAsError=true',*files])
                    usage=budget.measure(cmd,log,180)
                finally:
                    stop.set()
                    th.join()
                require(usage['exit']==0 and not usage['timeout'],str(log))
                body=response(log.read_text(),len(files)) if mode=='batch' else []
                rows.append(dict(block=i//8,mode=mode,n=len(job),symbols=' '.join(x['symbol'] for _,x in job),
                                 **usage,**stats,body_ms=' '.join(map(str,body))))
            print(i,mode,flush=True)
    save(HERE/(label+'.csv'),rows)

if __name__=='__main__':main()
