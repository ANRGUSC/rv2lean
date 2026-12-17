"""Exploratory follow-up. Never overwrite the prospective campaign."""
import json, os, sys, threading, time, subprocess
from blind_report import report,key,require
import heldout,paired
from generalize import HERE,ROOT,build,save
import fast

def main():
    results=report()
    cases=[x for x in heldout.blind_inputs() if key(x) not in results]
    require(len(cases)==3,'residual cohort drift')
    directory=build.OUT/'post-blind'
    directory.mkdir(exist_ok=False)
    os.environ['RV2LEAN_BENCH_PREPARED']=json.dumps(fast.prepare(ROOT))
    pool=dict(pool_peak_kib=0,pool_kib_s=0.,jobs=1,seconds=120)
    stop=threading.Event()
    th=threading.Thread(target=paired.monitor,args=(stop,pool),daemon=True)
    start=time.monotonic()
    th.start()
    rows=[]
    try:
        for case in cases:
            path=directory/('Case'+case['sha256'][:16])
            with path.with_suffix('.log').open('w') as log:
                subprocess.run([sys.executable,paired.__file__,'_worker',ROOT,directory,'120',json.dumps(case)],
                               cwd=ROOT,stdout=log,stderr=log,check=True)
            group=json.loads(path.with_suffix('.rows').read_text())
            paired.audit(case,directory,group)
            rows.extend(group)
            print(case['symbol'],next((r for r in group if r['winner']),group[-1]),flush=True)
    finally:
        stop.set()
        th.join()
    pool.update(elapsed=time.monotonic()-start,cases=len(cases))
    save(HERE/'post-blind.csv',rows)
    (HERE/'post-blind-pool.json').write_text(json.dumps(pool,indent=2)+'\n')

if __name__=='__main__':main()
