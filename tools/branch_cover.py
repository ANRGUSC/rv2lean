"""Search paths left out by a successful restricted certificate.

Restart comparison feedback even for a short successful first path. A proposal
must hit an explicit refusal. Only the checked union determines strictness.
"""
from itertools import chain, islice
from types import SimpleNamespace
from feedback import Branches
import firmware, lift, sparse, probe
from inputs import explored
from widen import decoded

def paths(raw,x,report,old):
    info={}
    args=SimpleNamespace(symbol=None,address=x['address'],size=x['bytes'],auto=True,
                         include=[],target=[],explore=True,sparse=True,esp32_c3=False,idf_app=None)
    span,_=firmware.select(raw,args,info)
    targets={int(k,0):tuple(int(z,0) for z in ([v] if isinstance(v,str) else v))
             for k,v in info['indirect'].items()}
    graph=sparse.search_graph(span,info.copy(),targets,{int(k,0):v for k,v in info['refused'].items()},decoded)
    blocked={int(pc,0) for pc in report['flow']['blocked']}
    if not blocked.intersection(graph.index.keys()-graph.refused.keys()): return
    patterns={int(addr,0)+j:b for addr,w in info['pointer_slots'].items()
              for j,b in enumerate(int(w,0).to_bytes(4,'little'))}
    seeds=[(tuple(old['args']),old['fill'],{**patterns,**dict(old['patches'])})]
    ptr=(4096,8192,12288,16384,20480,24576,28672,32768)
    for abi in [ptr,(4096,8192,1,1,1,1,1,1),*probe.ABIS]:
        seeds.extend((abi,fill,patterns) for fill in (0,1,16,4096,0xffffffff))
    branches=Branches()
    found={}
    for abi,fill,memory in islice(chain(seeds,branches.candidates()),192):
        plan=probe.search(graph,abi,fill,memory,2048,record=True,branches=branches,
                          field_limit=128,sp=old.get('sp',probe.SIZE))
        if not plan: continue
        hits=tuple(sorted(blocked.intersection(plan['visited'])))
        if hits and (hits not in found or plan['steps']<found[hits]['steps']):
            found[hits]=plan
    for plan in sorted(found.values(),key=lambda p:p['steps']):
        # Reuse the probe's exact fill, stack and word descriptors.
        config=dict(info,expanded=True,sparse=True,refine=True,_executed=plan['visited'])
        try:
            code=lift.generate(raw,'Other',report=config,selection=span,auto=True)
            other=sparse.loaded_theorem(explored(code,'Other',plan),'Other',
                                        'descriptors' if plan['fields'] else 'inputs')
            yield other.replace('set_option maxHeartbeats 4000000\n','set_option maxHeartbeats 40000000\n')
        except (KeyError,ValueError,RecursionError):
            continue
