"""Select disjoint instructions without relocating either code or the PC."""
from hashlib import sha256
from types import SimpleNamespace

from cfg import CFG, BRANCH, RETURN
from budget import EXPANDED_GRAPH, EXPANDED_SELECTION
from firmware import require
from flow import extract
from probe import proposals


def search_graph(selection, report, targets, refused, decode):
    base, entry, _, data = selection
    pcs = report.pop("discovered_pcs")
    index = {pc:i for i,pc in enumerate(pcs)}
    words = [int.from_bytes(data[pc-base:pc-base+4],"little") for pc in pcs]
    # A common prologue or load only needs to be decoded once per search.
    unique = list(dict.fromkeys(words))
    instructions = dict(zip(unique,decode(list(map(str,unique)), "tools/Decode.lean"),strict=True))
    ops = [instructions[w] for w in words]
    for pc, op in zip(pcs,ops):
        if op is None or op.op in ("fence","ebreak","ecall"):
            refused[pc] = "unsupported instruction"
    indirect = {index[k]:tuple(index[t] for t in ts) for k,ts in targets.items()}
    return SimpleNamespace(pc=pcs, index=index, entry=index[entry], ops=ops,
                           refused=refused, indirect=indirect)


def select_graph(g, report, targets):
    # Use whole discovered functions when small enough. Otherwise use one
    # returning proposal and make every outgoing edge an explicit refusal.
    from collections import Counter
    stops = Counter() if report.get("refine") and not report.get("rescue") else None
    plans = proposals(g,report,report.pop("search_steps",512),record=True,stops=stops)
    if not plans and stops:
        import sys
        reasons = {reason for reason,_ in stops}
        if "field cap" in reasons:
            print("rv2lean-retry: fields",file=sys.stderr)
        elif reasons=={"stack bounds"}:
            print("rv2lean-retry: stack",file=sys.stderr)
    require(plans, "no returning sparse probe")
    whole, limit = (EXPANDED_GRAPH,EXPANDED_SELECTION) if report.get("expanded") else (384,512)
    focused = report.get("focus") or len(g.pc)>whole or bool(g.refused)
    if focused:
        keep = set(plans[0]["visited"])
        if report.get("refine"):
            plans = [plan for plan in plans if keep.issuperset(plan["visited"])]
        else:
            plans = [plans[0]]
    else:
        keep = set(g.pc)
    require(len(keep)<=limit,f"sparse proof exceeds {limit} instructions")
    for plan in plans:
        del plan["visited"]
    report["proposals"] = plans
    report["sparse_selection"] = dict(discovered=len(g.pc),focused=bool(focused),
                                       addresses=list(map(hex,sorted(keep))))
    # Add a placeholder node for every omitted successor. Never decode or
    # execute a placeholder. Flow.blocked requires proof of its unreachability.
    nodes = set(keep)
    for pc in keep:
        ins = g.ops[g.index[pc]]
        require(pc not in g.refused,"refused instruction selected")
        if ins.op == "jal":
            nodes.add(pc+ins.args[1])
        elif ins.op == "jalr":
            if ins.args != RETURN:
                nodes.update(targets[pc])
        elif ins.op in BRANCH:
            nodes.add(pc+ins.args[-1])
        if ins.op not in ("jal","jalr") or ins.args[0]:
            nodes.add(pc+4)
    require(all(pc%4==0 and 0 < pc < 2**32 for pc in nodes),"invalid sparse successor")
    pcs = sorted(nodes)
    cuts = {pc:g.refused.get(pc,"outside sparse selection") for pc in nodes-keep}
    # CFG treats refused nodes as terminals before consulting the operation.
    ops = [g.ops[g.index[pc]] if pc in keep else None for pc in pcs]
    return CFG(ops,pcs,pcs.index(g.pc[g.entry]),targets,cuts), sorted(keep)


def plan_source(pcs,actions,indexed):
    if not indexed:
        return "def blocks : Plan := [\n    "+",\n    ".join(actions)+" ]"

    def build(lo,hi):
        if hi==lo+1:
            return f"(.leaf {pcs[lo]:#x} ({actions[lo]}))"
        mid = (lo+hi)//2
        return f"(.fork {pcs[mid]:#x}\n    {build(lo,mid)}\n    {build(mid,hi)})"

    return f"""def tree : Sparse.Tree := {build(0,len(pcs))}

def blocks : Plan := tree.entries.map Prod.snd

theorem mapped : tree.Matches image.locations blocks := by
  exact ⟨rfl,rfl,by decide +kernel⟩"""


def generate_sparse(raw,name,selection,report,targets,refused,decode,action,alu,cond,lit):
    base, entry, _, data = selection
    probe = search_graph(selection,report,targets,refused,decode)
    graph, pcs = select_graph(probe,report,targets)
    report["refused"] = {hex(k):v for k,v in sorted(refused.items())}
    program = [graph.ops[graph.index[pc]] for pc in pcs]
    expr = extract(graph,[4]*len(graph.pc),False,alu,cond,lit,report,True)
    require("def layoutCheck :" in expr,report.get("flow_skipped","no sparse proof"))
    cells = ",\n    ".join("("+", ".join(hex(b) for b in data[pc-base:pc-base+4])+")" for pc in pcs)
    actions = [f"/- {pc:08x} {op.pretty()} -/ fun s => {action(op)}"
               for pc,op in zip(pcs,program)]
    indexed = report.get("expanded",False)
    ops = ", ".join(f".{i.op} " + " ".join(map(lit,i.args)) for i in program)
    return f"""-- RV2Lean sparse selection. Missing PCs leave this selection.
-- ELF SHA-256 {sha256(raw).hexdigest()}
import RV2Lean.{"Indexed" if indexed else "Sparse"}

open Machine.RiscV RV2Lean
namespace {name}
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : Sparse.Code where
  entry := {entry:#x}
  locations := [{", ".join(map(hex,pcs))}]
  text := [
    {cells} ]

{plan_source(pcs,actions,indexed)}

theorem checked : Sparse.Checked image blocks := by
  constructor
  · rfl
  apply validate [{ops}]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (Sparse.dispatch image.locations blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (Sparse.machine image) stop fuel s = lifted stop fuel s := by
  rw [Sparse.specialize checked]
  rfl

{expr}end {name}
"""


def loaded_theorem(src,name,kind):
    end = "end "+name+"\n"
    pre = "entryConditions v" if kind=="descriptors" else "entryConditions v.regs v.ram.length"
    return src.removesuffix(end).replace("Total (machine image)", "Total (Sparse.machine image)") + f"""
/-- Transfer successful executions to any full image with these instruction bytes. -/
theorem transform_loaded (rom : Image) (loaded : Sparse.Loaded image rom)
    (v : Flow.Values) (h : {pre}) :
    Total (machine rom) (v.atPC image.entry)
      ((transform v h).get 10) (transform v h).ram (transform v h).log :=
  loaded.total (transform_correct v h)

{end}"""
