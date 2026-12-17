"""Replay the proposal renderer. Historical emitters run in a separate process."""
import hashlib
import json
from pathlib import Path
import sys
from types import SimpleNamespace

if __name__ == '__main__':
    sys.path.insert(0,sys.argv[1])
    sys.path.append(str(Path(__file__).resolve().parents[2]/'tools'))

import budget, lift, firmware, sparse
from inputs import explored

def reconstruct(raw,x,row):
    tier=row['tier']
    flags,_=budget.options(tier,[{'tier':'deep','status':'timeout'}] if tier=='extended' else [])
    args=SimpleNamespace(symbol=None,address=x['address'],size=x['bytes'],auto=True,
                         include=[],target=[],explore=True,sparse='--sparse' in flags,esp32_c3=False,idf_app=None)
    info=dict(sha256=x['sha256'],_prepared=True)
    for k in ('sparse','expanded','refine','focus'):
        if '--'+k in flags: info[k]=True
    if '--extended-check' in flags: info['extended_check']=True
    if '--rescue' in flags:
        mode=flags[flags.index('--rescue')+1]
        info['rescue']=mode
        if mode in ('deep','wide','callee','latch'): info['bytes_mode']=True
        if mode in ('wide','callee','latch'): info['rank_solver']=True
    info['search_steps']=262144 if tier=='wide' else 65536 if info.get('expanded') else 512 if tier=='focus' else 8192
    span,data=firmware.select(raw,args,info)
    name='Case'+x['sha256'][:16]
    code=lift.generate(raw,name,report=info,selection=span,auto=True)
    if data: code=code.replace('def image :',data+'def image :',1)
    if not args.sparse:
        from return_rules import append_rules
        code=append_rules(code,name)
    for plan in info['proposals']:
        kind='descriptors' if plan['fields'] else 'inputs'
        src=explored(code,name,plan)
        if args.sparse:
            src=sparse.loaded_theorem(src,name,kind)
            if info.get('expanded'):
                src=src.replace('set_option maxHeartbeats 4000000','set_option maxHeartbeats 40000000').replace('set_option maxRecDepth 8192','set_option maxRecDepth 32768')
        if hashlib.sha256(src.encode()).hexdigest()==(row.get('digest') or row['proof_sha256']):
            return name,src,info,plan
    raise ValueError('source digest mismatch')


if __name__=='__main__':
    from fast import decode
    def decoded(words,driver):
        for word in words:
            result = decode(int(word))
            yield lift.Insn(*result) if result else None
    lift.decode_words=decoded
    lift.prepared=True
    x,r=json.load(sys.stdin)
    raw=Path(sys.argv[2]).read_bytes()
    try:
        name,src,info,plan=reconstruct(raw,x,r)
        print(json.dumps([name,src,{'flow':{'blocked':list(info['flow']['blocked'])},
                                    'sparse_selection':True},plan]))
    except ValueError as ex:
        if str(ex)!='source digest mismatch': raise
        print('null')
