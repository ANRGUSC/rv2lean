"""Replay historical producer revisions in isolation, with exact digest matching."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import json, subprocess, sys, hashlib
from generalize import ROOT,HERE,build,read,key,inventory,save,require,produce

# Producer choices are hints only. A source with a different digest is rejected.
REVISIONS={
    'adaptive':'c30bfc5b815fdc6557b6c172f98260e9a38762ac',
    'late':'abf132e310a66e616896f509526b4312a2807325',
    'memory':'15904a7ccbeff33a98d1ed6fa29b2146a84e7a68',
    'frontier':'abe1b6c884caadec2df79707f45b920f7b5bd522',
    'speed-after':'e6508f827b02b1fc34cfa3503d2abf06bdb5ca68',
    'speed-recovery':'e6508f827b02b1fc34cfa3503d2abf06bdb5ca68',
    'speed-forward':'1a9a9285858f888f3fe18f94004eddf6a35b179b',
}
def revisions():
    return {r.get('digest') or r.get('proof_sha256'):sha for ledger,sha in REVISIONS.items()
            for r in read(ledger) if r['status']=='total'}

def archive(dest,sha):
    path=dest/sha
    path.mkdir()
    data=subprocess.check_output(['git','archive',sha,'tools'],cwd=ROOT)
    subprocess.run(['tar','-xf','-','-C',path],input=data,check=True)

def replay(pair,row,dest,sha):
    x,r=pair
    require(key(x)==key(row),'inventory drift')
    path=build.OUT/x['project']/'images'/(x['symbol']+'.elf')
    require(hashlib.sha256(path.read_bytes()).hexdigest()==x['sha256'],'ELF drift')
    result=json.loads(subprocess.check_output(
        [sys.executable,HERE/'reconstruct.py',dest/sha/'tools',path],
        text=True,input=json.dumps([x,r]),cwd=ROOT))
    if result:
        require(hashlib.sha256(result[1].encode()).hexdigest()==row['old_digest'],'source mismatch')
    return result

def main():
    previous=read('extensions-inventory')
    mapping=revisions()
    with TemporaryDirectory() as tmp:
        dest=Path(tmp)
        for sha in set(REVISIONS.values()):
            archive(dest,sha)
        def proposal(data):
            pair,row=data
            x,r=pair
            require(key(x)==key(row),'wrong cohort')
            res=dict(row,candidates=0,producer='')
            if row['status']!='source digest mismatch':
                return dict(res,status='previously inventoried')
            sha=mapping[row['old_digest']]
            prior=replay(pair,row,dest,sha)
            res['producer']=sha
            if not prior: return res
            directory=build.OUT/'recovered'/x['sha256'][:16]
            directory.mkdir(exist_ok=True,parents=True)
            clear(directory)
            n=produce(x,r,directory,prior)
            print(x['symbol'],n,flush=True)
            return dict(res,candidates=n,status='candidate' if n else 'no alternative')
        with ThreadPoolExecutor(2) as pool:
            rows=list(pool.map(proposal,zip(inventory(),previous,strict=True)))
    save(HERE/'recovered-inventory.csv',rows)

def clear(directory):
    for pattern in ('path[0-9].lean','metadata[0-9].lean'):
        for f in directory.glob(pattern):
            f.unlink()

if __name__=='__main__':main()
