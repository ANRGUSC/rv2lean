"""Restart branch exploration for restricted cases with no previous alternative."""
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
from generalize import HERE,build,read,key,inventory,save,require,lift,portfolio,reconstruct
from recover_sources import REVISIONS,archive,replay,clear
from branch_cover import paths

def propose(packed):
    pair,row,second,dest=packed
    x,r=pair
    res=dict(row,candidates=0,status='outside follow-up')
    require(key(x)==key(row)==key(second),'cohort drift')
    if 'no alternative' not in (row['status'],second['status']): return res
    lift.prepared=True
    directory=build.OUT/'branches'/x['sha256'][:16]
    directory.mkdir(exist_ok=True,parents=True)
    clear(directory)
    raw=(build.OUT/x['project']/'images'/(x['symbol']+'.elf')).read_bytes()
    require(hashlib.sha256(raw).hexdigest()==x['sha256'],'ELF drift')
    name,prior,info,plan=(replay(pair,row,dest,second['producer']) if second['producer']
                          else reconstruct(raw,x,r))
    n=0
    for alt in paths(raw,x,info,plan):
        src=portfolio.merge(prior,alt,name,'Other',share=True)
        (directory/f'path{n}.lean').write_text(src)
        n+=1
        if n==2: break
    return dict(res,candidates=n,status='candidate' if n else 'no alternative')

def main():
    with TemporaryDirectory() as tmp:
        dest=Path(tmp)
        for sha in set(REVISIONS.values()):
            archive(dest,sha)
        pairs=inventory()
        work=zip(pairs,read('extensions-inventory'),read('recovered-inventory'),[dest]*len(pairs),strict=True)
        with ProcessPoolExecutor(2) as pool:
            rows=[]
            for r in pool.map(propose,work):
                rows.append(r)
                if r['candidates']: print(r['symbol'],r['candidates'],flush=True)
        save(HERE/'branches-inventory.csv',rows)

if __name__=='__main__':main()
