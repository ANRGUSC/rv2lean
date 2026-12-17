"""Isolate memory sensitivity by changing only the register-domain frame proof."""
from hashlib import sha256
from generalize import read,build,save,require,HERE,budget
from paired import monitor
import threading

def main():
    d=build.OUT/'frame-limits'
    d.mkdir(exist_ok=True)
    rows=[]
    for r in read('post-blind'):
        if r['winner']!='1' or r['method']!='inputs': continue
        paths=[p for p in (build.OUT/'post-blind').glob('*.lean') if sha256(p.read_bytes()).hexdigest()==r['digest']]
        src,=paths
        text=src.read_text()
        generic='layoutCheck.domain_frame v h i sep'
        specific='layoutCheck.result_frame h.2 v (Flow.Layout.entry_inputs v h.1) i sep'
        require(text.count(generic)==1,'unexpected proof')
        for mode in (('original','generic') if not rows else ('generic','original')):
            path=d/(r['symbol']+mode+'.lean')
            code=text.replace(generic,specific) if mode=='original' else text
            path.write_text(code)
            stats=dict(pool_peak_kib=0,pool_kib_s=0.)
            stop=threading.Event()
            th=threading.Thread(target=monitor,args=(stop,stats),daemon=True)
            th.start()
            try:
                log=path.with_suffix('.log')
                usage=budget.measure(['lean','-j1','-M1024','-s65536','-DwarningAsError=true',path],log,60)
            finally:
                stop.set()
                th.join()
            reason='checked' if not usage['exit'] else 'failed'
            if usage['exit'] and 'memory' in log.read_text(errors='replace'):
                reason='memory'
            rows.append(dict(symbol=r['symbol'],mode=mode,limit_mib=1024,status=reason,
                             **usage,**stats,digest=sha256(code.encode()).hexdigest()))
            print(rows[-1],flush=True)
    require(len(rows)==4,'cohort drift')
    save(HERE/'frame-limits.csv',rows)

if __name__=='__main__': main()
