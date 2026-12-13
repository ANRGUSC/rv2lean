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
