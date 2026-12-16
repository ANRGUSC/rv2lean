"""Late, bounded witness proposals. All candidates must pass concrete replay and Lean."""
from collections import deque
from analysis import LOADS, BRANCHES
from probe import SIZE, MASK, search

BASES = tuple(0x4000*(i+1) for i in range(8))


def layouts(graph, fixed, steps, deep):
    """Separate ABI buffers from counts. Relocate observed heap roots on demand."""
    queue = deque()
    seen = set()
    for fill in (0,1,0x20000,0xffffffff):
        for n in (1,2,3,4,8):
            queue.append((BASES[:n]+(1,)*(8-n),fill,fixed,{}))
    # Include aliasing and small signed-offset buffers.
    for value in (0,1,2,4,8,16,32,64,256,1024):
        queue.append(((16384,16384,1,1,1,1,1,1),value,fixed,{}))
        queue.append(((32768,65536,1,2,3,4,5,6),value,fixed,{}))
    while queue and len(seen)<96:
        args,fill,patches,roots = queue.popleft()
        key = args,fill,tuple(sorted(patches.items()))
        if key in seen:
            continue
        seen.add(key)
        pending = {}
        spans = {}

        def access(origin,p,width,offset):
            if not origin:
                return
            _,delta,arg,slot = origin
            root = arg,slot
            lo = delta+offset
            a,b = spans.get(root,(lo,lo+width))
            spans[root] = min(a,lo),max(b,lo+width)
            if root not in roots and (slot is not None or p+width>SIZE or p<1024):
                pending[root] = True

        plan = search(graph,args,fill,patches,steps,record=True,layout=access if deep else None)
        yield plan
        if not deep or len(roots)>=12:
            continue
        # Allocate around the observed range, including negative offsets.
        # Re-run from entry to discover pointers inside newly initialized regions.
        for arg,slot in list(pending)[:3]:
            lo,hi = spans[arg,slot]
            if hi-lo>32768:
                continue
            fresh = 0x30000+len(roots)*0x9000
            for start in (BASES[0],fresh):
                word = (start-min(0,lo)+3)&~3
                if not 0<word<=MASK:
                    continue
                newargs,mem = args,patches
                if arg is not None:
                    newargs = args[:arg]+(word,)+args[arg+1:]
                else:
                    if any(slot+i in fixed for i in range(4)):
                        continue
                    mem = dict(patches)
                    mem.update(enumerate(word.to_bytes(4,"little"),slot))
                candidate = newargs,fill,mem,{**roots,(arg,slot):word}
                if start==fresh and len(roots)<6 and (arg,slot)==next(iter(pending)):
                    queue.appendleft(candidate)
                else:
                    queue.append(candidate)


def possible_return(g):
    """Cheap overapproximation of control flow before importing a solver."""
    work = [g.pc[g.entry]]
    seen = set()
    while work:
        pc = work.pop()
        if pc in seen or pc in g.refused or pc not in g.index:
            continue
        seen.add(pc)
        i = g.index[pc]
        op = g.ops[i]
        if op.op=="jalr":
            if op.args==(0,1,0):
                return True
            work.extend(g.pc[j] for j in g.indirect.get(i,()))
        elif op.op=="jal":
            work.append(pc+op.args[1])
        elif op.op in BRANCHES:
            work.append(pc+op.args[2])
        if op.op not in ("jal","jalr") or op.args[0]:
            work.append(pc+4)
    return False


def candidates(g,report,fixed,steps,record):
    mode = report["rescue"]
    steps = min(8192,steps)
    if not possible_return(g):
        raise ValueError("no reachable return in selected graph")
    if mode in ("repair","regions"):
        trials = layouts(g,fixed,steps,mode=="regions")
    else:
        if mode=="joint" and not any(ins and ins.op in LOADS for ins in g.ops):
            raise ValueError("no memory reads for joint synthesis")
        from symbolic import solve
        trials = solve(g,fixed,steps,mode=="joint",report)
    plans = {}
    count = 0
    for plan in trials:
        count += 1
        if plan:
            key = tuple(plan["args"]),plan["fill"],tuple(plan["patches"])
            plans[key] = plan
    report["rescue_trials"] = count
    # Prefer witnesses using synthesized bytes, then small proof graphs.
    result = sorted(plans.values(),key=lambda p:(not p["patches"],p["steps"],len(p["fields"])))
    if not record:
        for plan in result:
            plan.pop("visited",None)
    return result
