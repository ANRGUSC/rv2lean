"""Render a common external RX bank and one proved contract per distinct entry."""
from compose import component
from firmware import require

def render(raw,span,bindings):
    base,entry,_,data=span
    require(len(data)%4==0 and entry in bindings.values(),'missing primary provider')
    cells=',\n    '.join('('+', '.join(map(hex,data[i:i+4]))+')' for i in range(0,len(data),4))
    source=f"""
namespace Provider
def image : Image where
  base := {base:#x}
  entry := {entry:#x}
  text := [
    {cells} ]
"""
    choices={}
    for i,pc in enumerate(sorted(set(bindings.values()))):
        label=f'Part{i}'
        body,_=component(raw,pc,label,False,forward=True)
        source+=body+f"""
def cb{i} : Flow.Callback (Sparse.overlay image (Sparse.machine Caller.image)) :=
  ⟨{label}.image.entry, by decide, {label}.contract
     (Sparse.subprovider {label}.image image (Sparse.machine Caller.image)
       (by decide +kernel) (by decide) (by decide))⟩
"""
        choices[pc]=f'cb{i}'
    source+="""
def resolve (pc : Nat) : Flow.Callback (Sparse.overlay image (Sparse.machine Caller.image)) :=
"""
    for pc,target in sorted(bindings.items()):
        source+=f'  if pc = {pc:#x} then {choices[target]} else\n'
    return source+'  '+choices[entry]+'\nend Provider\n'
