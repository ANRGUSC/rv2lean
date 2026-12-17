"""Post-disclosure strict extension study, keyed by historical source digest."""
from collections import Counter
import csv, hashlib, json, sys
from types import SimpleNamespace
from check import HERE, manifests, require
import build
from history import read, key
from paired import ROOT
sys.path.insert(0,str(ROOT/'tools'))
import lift, budget, sparse, firmware, probe, realize, portfolio
from reconstruct import reconstruct
from widen import decoded

def inventory():
    manifests()
    ledgers=['adaptive','late','memory','frontier','speed-after','speed-recovery',
             'speed-large','speed-precision','speed-forward','speed-final',
             'heldout-15','heldout-90','heldout-600']
    values={}
    for name in ledgers:
        for r in read(name):
            if r['status']!='total' or r.get('winner','1')!='1': continue
            k=key(r)
            if k not in values or values[k]['method'].startswith('restricted-'):
                values[k]=r
    out={k:r for k,r in values.items() if r['method'].startswith('restricted-')}
    for r in read('composition'):
        if r['status']=='closed' and int(r['cuts']):
            out[key(r)]=dict(r,tier='fixture',method='restricted-fixture')
    require(len(out)==377,'restricted inventory drift: '+str(len(out)))
    items=[json.loads(line) for split in ('dev','test') for line in (HERE/(split+'.jsonl')).read_text().splitlines()]
    return [(x,out[key(x)]) for x in items if key(x) in out]

def alternatives(raw,x,report,old):
    info={}
    args=SimpleNamespace(symbol=None,address=x['address'],size=x['bytes'],auto=True,
                         include=[],target=[],explore=True,sparse=True,esp32_c3=False,idf_app=None)
    span,_=firmware.select(raw,args,info)
    targets={int(k,0):tuple(int(z,0) for z in ([v] if isinstance(v,str) else v)) for k,v in info['indirect'].items()}
    g=sparse.search_graph(span,info,targets,{int(k,0):v for k,v in info['refused'].items()},decoded)
    info['refine']=True
    plans=probe.proposals(g,info,1024,record=True)
    cuts={int(p,0) for p in report['flow']['blocked']}
    fields=set(old['fields'])
    choices={}
    for plan in plans:
        hits=cuts.intersection(plan['visited'])
        diff=set(plan['fields'])-fields
        if not (hits or diff): continue
        k=(tuple(sorted(hits)),tuple(sorted(diff)))
        if k not in choices: choices[k]=plan
    for (hits,extra),plan in sorted(choices.items(),key=lambda t:(not t[0][0],t[1]['steps'])):
        yield hits,plan

def produce(x,r,d,restored=None):
    lift.prepared=True
    raw=(build.OUT/x['project']/'images'/(x['symbol']+'.elf')).read_bytes()
    require(hashlib.sha256(raw).hexdigest()==x['sha256'],'ELF mismatch')
    name,old,report,prior=restored or reconstruct(raw,x,r)
    count=0
    for hits,plan in alternatives(raw,x,report,prior):
        if hits:
            try:
                alt,stats=realize.realize(raw,'Other',plan['args'],dict(plan['patches']),limit=4096)
            except (ValueError,RecursionError): continue
            mode='path'
        elif prior['fields']:
            from widen import extension
            src=old.replace('import RV2Lean.','import RV2Lean.Widen\nimport RV2Lean.',1)+extension(name,plan,'sparse_selection' in report)
            src+=''.join('#print axioms '+name+'.Wider.'+n+'\n' for n in ('preserve','strictly_larger','transform_correct','transform_frame'))
            mode='metadata'
        else: continue
        if hits: src=portfolio.merge(old,alt,name,'Other')
        (d/(mode+str(count)+'.lean')).write_text(src)
        count+=1
        if count>=3: break
    return count

def propose(pair):
    x,r=pair
    d=build.OUT/'extensions'/x['sha256'][:16]
    d.mkdir(exist_ok=True,parents=True)
    for pattern in ('path[0-9].lean','metadata[0-9].lean'):
        for f in d.glob(pattern):
            f.unlink()
    result=dict(project=x['project'],symbol=x['symbol'],tier=r['tier'],old_digest=r.get('digest') or r['proof_sha256'])
    if r['tier']=='fixture':
        return dict(result,candidates=0,status='manual fixture')
    try:
        n=produce(x,r,d)
        return dict(result,candidates=n,status='candidate' if n else 'no alternative')
    except (KeyError,ValueError,RecursionError,IndexError) as ex:
        return dict(result,candidates=0,status=str(ex)[:120])

def save(path,rows):
    with path.open('w') as f:
        w=csv.DictWriter(f,rows[0].keys(),lineterminator='\n')
        w.writeheader()
        w.writerows(rows)

if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    pairs=inventory()
    print(len(pairs),flush=True)
    with ProcessPoolExecutor(2) as pool:
        data=[]
        for i,r in enumerate(pool.map(propose,pairs),1):
            data.append(r)
            if i%20==0: print(i,Counter(v['status'] for v in data),flush=True)
    save(HERE/'extensions-inventory.csv',data)
