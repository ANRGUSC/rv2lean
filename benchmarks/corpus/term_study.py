"""Paired ablation of direct reflection proof terms vs nested tactic invocations."""
from batch_study import sources,build,save,HERE,budget,require,monitor,threading
import argparse,hashlib

def direct(text):
    return text.replace('(by decide)','(of_decide_eq_true rfl)')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--frame',action='store_true',help='compare generic versus specialized frame proofs')
    args=parser.parse_args()
    label='frame-study' if args.frame else 'term-study'
    root=build.OUT/label
    root.mkdir(exist_ok=True)
    rows=[]
    for i,(path,x) in enumerate(sources(root)):
        other=path.with_name('Direct'+path.name)
        text=path.read_text()
        if args.frame:
            old='layoutCheck.result_frame h.2 v (Flow.Layout.entry_inputs v h.1) i sep'
            require(text.count(old)==1,'missing specialized proof')
            other.write_text(text.replace(old,'layoutCheck.domain_frame v h i sep'))
        else:
            other.write_text(direct(text))
        for f in ([path,other] if i%2==0 else [other,path]):
            stop=threading.Event()
            stats=dict(pool_peak_kib=0,pool_kib_s=0.)
            th=threading.Thread(target=monitor,args=(stop,stats),daemon=True)
            th.start()
            try:
                usage=budget.measure(['lean','-j1','-M2400','-s65536','-DwarningAsError=true',f],
                                     f.with_suffix('.log'),90)
            finally:
                stop.set()
                th.join()
            rows.append(dict(project=x['project'],symbol=x['symbol'],mode=('generic' if args.frame else 'direct') if f==other else 'original',
                             **usage,**stats,source_bytes=f.stat().st_size,
                             digest=hashlib.sha256(f.read_bytes()).hexdigest()))
        print(i,[(r['mode'],r['wall_ms'],r['exit']) for r in rows[-2:]],flush=True)
    save(HERE/(label+'.csv'),rows)

if __name__=='__main__': main()
