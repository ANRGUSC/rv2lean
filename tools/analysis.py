"""Conservative address and register hints. No assumption enters a Lean theorem."""
from collections import deque

LOADS = {"lb":1, "lbu":1, "lh":2, "lhu":2, "lw":4}
STORES = {"sb":1, "sh":2, "sw":4}
BRANCHES = {"beq","bne","blt","bge","bltu","bgeu"}
CLOBBER = {1,5,6,7,*range(10,18),28,29,30,31}


def writes(inst):
    return set() if inst.op in BRANCHES or inst.op in STORES else {inst.args[0]}-{0}


def hints(graph):
    # Facts in the worklist denote initial-register-plus-constant, modulo 2^32.
    # Intersections at joins drop conflicting facts. Loop back edges can only
    # remove facts, so this worklist terminates even on irreducible control flow.
    entry={i:(f"a{i-10}",0) for i in range(10,18)}
    entry.update({0:("absolute",0),2:("sp",0)})
    before={graph.entry:entry}
    queue=deque([graph.entry])
    while queue:
        i=queue.popleft()
        inst=graph.ops[i]
        a,env=inst.args,before[i]
        out=env.copy()
        for r in writes(inst) | (CLOBBER if i in graph.calls else set()):
            out.pop(r,None)
        if a[0]:
            if inst.op in ("lui","auipc"):
                page=(graph.pc[i] if inst.op=="auipc" else 0)+a[1]*4096
                out[a[0]]=("absolute",page%(2**32))
            elif inst.op=="addi" and a[1] in env:
                name,off=env[a[1]]
                out[a[0]]=(name,off+a[2])
            elif inst.op=="add" and 0 in a[1:] and a[1]+a[2] in env:
                out[a[0]]=env[a[1]+a[2]]
        for j in graph.succ[i]:
            if j not in before:
                before[j]=out
                queue.append(j)
            else:
                joint={k:v for k,v in out.items() if before[j].get(k)==v}
                if joint!=before[j]:
                    before[j]=joint
                    queue.append(j)
    accesses=[]
    stack=[]
    for i in sorted(before):
        ins=graph.ops[i]
        env=before[i]
        a=ins.args
        if ins.op=="addi" and a[:2]==(2,2):
            stack.append(dict(pc=hex(graph.pc[i]),delta=a[2],
                              relative_to_entry=env[2][1]+a[2] if 2 in env and env[2][0]=="sp" else None))
        read=ins.op in LOADS
        if not read and ins.op not in STORES: continue
        base=a[1] if read else a[0]
        name,off=env.get(base,(None,None))
        if off is not None:
            off+=a[2]
            if name=="absolute": off%=2**32
        accesses.append(dict(pc=hex(graph.pc[i]),mode="read" if read else "write",
                             width=(LOADS if read else STORES)[ins.op],register=base,
                             base=name,offset=off))
    return dict(stack_adjustments=stack,memory_accesses=accesses)


def induction(graph, loop, invariant):
    """Propose header-relative recurrences. Rank and span obligations are
    hints only. No hint bypasses a path, a load check or a Lean step.
    """
    # A second latch or internal cycle can change the update frequency.
    # Decline these cases unless a future analysis proves an exact count.
    if (any(other.head == loop.head and other.latch != loop.latch for other in graph.loops)
            or any(i in loop.nodes and j in loop.nodes and j != loop.head
                   for i,j in graph.feedback)):
        return []
    stores = {}
    for i in sorted(loop.nodes):
        for r in writes(graph.ops[i]) | (CLOBBER if i in graph.calls else set()):
            stores.setdefault(r, []).append(i)
    candidates = []
    for reg, sites in sorted(stores.items()):
        if len(sites) != 1:
            continue
        at = sites[0]
        ins = graph.ops[at]
        if (ins.op != "addi" or ins.args[:2] != (reg, reg) or not ins.args[2]
                or not graph.dominates(at, loop.latch)):
            continue
        delta = ins.args[2]
        streams, guards = [], []
        for i in sorted(loop.nodes):
            op, args = graph.ops[i].op, graph.ops[i].args
            pc = hex(graph.pc[i])
            if op in LOADS or op in STORES:
                base = args[1] if op in LOADS else args[0]
                if base != reg:
                    continue
                if graph.dominates(at, i):
                    extra = delta
                elif graph.dominates(i, at):
                    extra = 0
                else:
                    continue
                streams.append(dict(pc=pc, mode="read" if op in LOADS else "write",
                                    width=(LOADS if op in LOADS else STORES)[op],
                                    offset=args[2]+extra, byte_step=delta))
            elif op in BRANCHES and reg in args[:2]:
                bound = args[1] if args[0] == reg else args[0]
                if bound and bound not in invariant:
                    continue
                inside = graph.succ[i] & loop.nodes
                if len(inside) != 1 or len(graph.succ[i]) != 2:
                    continue
                taken = graph.index[graph.pc[i]+args[2]] in inside
                # Normalize the comparison that continues the loop.
                cmp = {"beq":"==", "bne":"!=", "blt":"<", "bltu":"<",
                       "bge":">=", "bgeu":">="}[op]
                if not taken:
                    cmp = {"==":"!=", "!=":"==", "<":">=", ">=":"<"}[cmp]
                if reg != args[0]:
                    cmp = {"<":">", ">=":"<="}.get(cmp, cmp)
                if cmp != "!=" and cmp not in (("<","<=") if delta > 0 else (">",">=")):
                    continue
                guards.append(dict(pc=pc, bound_register=bound, continue_if=cmp,
                                   signed=op in {"blt","bge"},
                                   distance="bound - value" if delta > 0 else "value - bound",
                                   requires_exact_hit=cmp == "!="))
        candidates.append(dict(register=reg, update=hex(graph.pc[at]), delta=delta,
                               rank_candidates=guards, streams=streams))
    return candidates
