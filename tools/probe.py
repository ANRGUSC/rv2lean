"""Small untrusted witness search. A simulated return is only a proposal.
Lean independently checks access bounds, targets, progress and the ABI frame.
The published domain never uses a probe's step count or its return value."""
from analysis import LOADS, STORES, BRANCHES
from discover import signed
from feedback import Branches, extend

MASK = (1 << 32) - 1
SIZE = 1 << 20
# Address-sized arguments, short counts in each common count position and
# a second nonzero descriptor pattern. No symbol or project-specific rules.
ABIS = ((256,768,8,4,2,1,3,5), (256,4,2,1,8,3,5,7),
        (4,256,1,2,3,8,5,7), (64,128,1,1,1,1,1,1), (1,2,3,4,5,6,7,8))


def alu(op,x,y):
    if op in ('add','addi'): return x+y
    if op == 'sub': return x-y
    if op in ('or','ori'): return x|y
    if op in ('and','andi'): return x&y
    if op in ('xor','xori'): return x^y
    if op in ('sll','slli'): return x << (y&31)
    if op in ('srl','srli'): return x >> (y&31)
    if op in ('sra','srai'): return signed(x,32) >> (y&31)
    if op in ('slt','slti'): return int(signed(x,32)<signed(y,32))
    if op in ('sltu','sltiu'): return int(x < (y&MASK))
    if op == 'mul': return x*y
    if op == 'mulhu': return x*y >> 32
    if op == 'mulh': return signed(x,32)*signed(y,32) >> 32
    if op == 'mulhsu': return signed(x,32)*y >> 32
    if op in ('div','divu','rem','remu'):
        if not y: return x if op.startswith('rem') else MASK
        if not op.endswith('u'): x,y = signed(x,32),signed(y,32)
        q = abs(x)//abs(y)*(-1 if x*y < 0 else 1)
        return x-y*q if op.startswith('rem') else q
    raise ValueError(f"unsupported probe instruction {op}")


def repairs(origin, values, args, fill, patches):
    """Solve through moves, spills and affine offsets. Always restart at entry."""
    if not origin:
        return
    _, delta, arg, slot = origin
    for value in values:
        word = (value - delta) & MASK
        if arg is not None:
            if word:
                yield args[:arg]+(word,)+args[arg+1:],fill,patches
        elif not any(slot+j in patches for j in range(4)):
            yield args,fill,{**patches, **{slot+j:b for j,b in enumerate(word.to_bytes(4,"little"))}}


def table_guards(g, tables):
    """Find range tests immediately before an indexed word dispatch."""
    guards = set()
    for site in tables:
        i = g.index[int(site,0)]
        for j in range(i-1,max(i-12,-1),-1):
            op = g.ops[j]
            if op is None or g.pc[j]+4 != g.pc[j+1]:
                break
            if op.op in BRANCHES:
                if op.op in ("bltu","bgeu") and g.pc[j]+op.args[2] > g.pc[i]:
                    guards.add(j)
                break
            if op.op in ("jal","jalr"):
                break
    return guards


def search(g, args, fill, patches, steps, *, record=False, retries=None, guards=(), feedback=None,
           branches=None, layout=None, sp=SIZE, field_limit=24, stops=None, visit=None,
           literal_fields=False, shadow=None):
    """With a `shadow` dict, dependencies also follow bytes through memory.
    Without it, a byte reloaded from inside a stored word loses its origin."""
    reg = [0]*32
    reg[2], reg[10:18] = sp, args
    # Track dependencies on initial memory separately from pointer origins.
    deps = [frozenset()]*32
    origin = [None]*32
    for i in range(10,18):
        origin[i] = f"(mask (r {i}))", 0, i-10, None
    mem, spills, fields, visited = {}, {}, set(), set()
    used, transfers = set(), set()
    pc = g.pc[g.entry]
    tried = set()
    sources = [None]*32
    if branches:
        for j in range(8):
            sources[10+j] = (("reg",j,4),)
    for step in range(steps):
        if pc not in g.index or pc in g.refused:
            if stops is not None:
                stops[g.refused.get(pc,"missing PC"),pc] += 1
            return None
        visited.add(pc)
        i = g.index[pc]
        if visit is not None:
            visit(pc,g.ops[i],reg,mem)
        op, a = g.ops[i].op, g.ops[i].args
        d, src = a[:2]
        nextpc, tag, trace = pc+4, None, frozenset()
        lineage = None
        if op in BRANCHES:
            fields.update(deps[d] | deps[src])
            x,y = reg[d],reg[src]
            if op in ('blt','bge'):
                x,y = signed(x,32),signed(y,32)
            if feedback is not None and pc not in tried:
                tried.add(pc)
                # Drive the next run to the opposite side of comparisons.
                # An origin is only a guess. Always restart at entry.
                for ireg,other in ((d,y),(src,x)):
                    feedback(origin[ireg], (other,other-1,other+1), args,fill,patches)
            taken = {'beq':x==y,'bne':x!=y,'blt':x<y,'bge':x>=y,'bltu':x<y,'bgeu':x>=y}[op]
            if branches and pc not in tried:
                tried.add(pc)
                branches.branch(pc,taken,sources[d],sources[src],x,y,args,fill,patches)
            if taken:
                nextpc = pc+a[2]
                if i in guards and retries is not None:
                    # Try small unsigned indices on the in-range arm.
                    idx = src if op == 'bltu' else d
                    retries.extend(repairs(origin[idx],(0,1,2),args,fill,patches))
            d = 0
        elif op == 'jal':
            if not d and not src:
                if stops is not None:
                    stops['step cap',pc] += 1
                return None
            v, nextpc = pc+4, pc+src
        elif op == 'jalr':
            fields.update(deps[src])
            v, nextpc = pc+4, (reg[src]+a[2]) & 0xfffffffe
            if a == (0,1,0) or pc in getattr(g,"alternate_returns",()):
                if nextpc == 0 and a == (0,1,0):
                    if len(fields) > field_limit:
                        if stops is not None:
                            stops["field cap",pc] += 1
                        return None
                    return dict(**({"sp":sp} if sp!=SIZE else {}),args=list(args),fill=fill,fields=sorted(fields),steps=step+1,
                                instructions=len(visited),stores=len(mem),
                                patches=[(j,patches[j]) for j in sorted(used)],
                                transfers=sorted(transfers),
                                **({"visited":sorted(visited)} if record else {}))
            elif g.index.get(nextpc) not in g.indirect.get(i, ()):
                if retries is not None:
                    values = (g.pc[j]-a[2] for j in g.indirect.get(i,())[:8]
                              if g.pc[j] not in getattr(g,"code_refs",()))
                    retries.extend(repairs(origin[src],values,args,fill,patches))
                if stops is not None:
                    stops['indirect mismatch',pc] += 1
                return None
            else:
                transfers.add((hex(pc),hex(nextpc)))
        elif op in ('lui','auipc'):
            v = (pc if op=='auipc' else 0)+src*4096
        elif op in LOADS or op in STORES:
            read = op in LOADS
            base = src if read else d
            n = (LOADS if read else STORES)[op]
            p = (reg[base]+a[2]) & MASK
            if layout is not None:
                layout(origin[base],p,n,a[2])
            if p+n > SIZE:
                if stops is not None:
                    stops["stack bounds" if base==2 else "other bounds",pc] += 1
                if feedback is not None:
                    feedback(origin[base],(4096-a[2],65536-a[2]),args,fill,patches)
                return None
            fields.update(deps[base])
            if read:
                # The witness needs only the initialized bytes actually read.
                used.update(j for j in range(p,p+n) if j in patches and j not in mem)
                v = sum(mem.get(j,patches.get(j,fill >> (8*(j%4)) & 255)) << (8*(j-p))
                        for j in range(p,p+n))
                if op in ('lb','lh'): v = signed(v,8*n)
                if n == 4 and p in spills:
                    tag, trace = spills[p]
                elif not any(j in mem for j in range(p,p+n)):
                    if branches:
                        lineage = (("mem",p,n),)
                    loc = hex(p)
                    if origin[base] and not literal_fields:
                        root, delta, _, _ = origin[base]
                        loc = f"(addImm {root} ({delta+a[2]}))"
                    if len(loc)>256:
                        if stops is not None:
                            stops["descriptor depth",pc] += 1
                        return None
                    trace = deps[base] | {loc}
                    if n == 4: tag = f"(readWord {loc})", 0, None, p
                if shadow is not None and tag is None:
                    trace = trace | deps[base]
                    for j in range(p,p+n):
                        if j in mem:
                            trace |= shadow.get(j,frozenset())
                        elif origin[base] and not literal_fields:
                            # A split word needs each of its remaining bytes.
                            byte = f"(addImm {origin[base][0]} ({origin[base][1]+a[2]+j-p}))"
                            trace |= {byte if len(byte)<=256 else hex(j)}
                        else:
                            trace |= {hex(j)}
            else:
                for q in range(p-3,p+n):
                    spills.pop(q,None)
                for j in range(n):
                    mem[p+j] = (reg[src] >> (8*j)) & 255
                    if shadow is not None: shadow[p+j] = deps[src]
                if n == 4: spills[p] = origin[src], deps[src]
                d = 0
        else:
            imm = op.endswith('i') or op == 'sltiu'
            b = a[2]
            v = alu(op,reg[src],b if imm else reg[b])
            if branches:
                lineage = extend(sources[src],op,reg[src],b if imm else reg[b])
            trace = deps[src] if imm else deps[src] | deps[b]
            if op in ("addi","add"):
                root = src if imm or origin[src] else b
                if origin[root]:
                    loc,delta,arg,slot = origin[root]
                    tag = loc,delta+v-reg[root],arg,slot
        if d:
            sources[d] = lineage
            reg[d], origin[d], deps[d] = v & MASK, tag, trace
        pc = nextpc
    if stops is not None:
        stops['step cap',pc] += 1
    return None


def proposals(g,report,steps=512,*,record=False,stops=None):
    patches = {int(addr,0)+j:b for addr,x in report['pointer_slots'].items()
               for j,b in enumerate(int(x,0).to_bytes(4,'little'))}
    mode = report.get("rescue")
    sp = SIZE-256 if mode=="stack" else SIZE
    limit = 512 if mode in ("deep","wide","callee","latch") else 128 if mode=="fields" else 24
    if mode and mode not in ("stack","fields","deep","wide","callee","latch"):
        from rescue import candidates
        return candidates(g,report,patches,steps,record)
    tables = report.get("tables",{})
    guards = table_guards(g,tables)
    plans, seen = [], set()
    queue = [(args,fill,patches) for fill in (16,0) for args in ABIS]
    refine = report.get("refine",False)
    if refine:
        # Separate pointer-shaped inputs from small counts. Keep the same
        # nonzero ABI convention as the original development experiment.
        queue.extend((args,fill,patches) for args in (
            (4096,8192,1,1,1,1,1,1), (4096,1,8192,1,1,1,1,1),
            (4096,8192,12288,1,1,1,1,1), (1,4096,8192,1,1,1,1,1),
            (4096,8192,12288,16384,20480,24576,28672,32768),
        ) for fill in (4096,0))

    def suggest(source,values,args,fill,memory):
        if len(queue)>=256:
            return
        queue.extend(repairs(source,values,args,fill,memory))

    for args,fill,memory in queue:
        key = args,fill,tuple(sorted(memory.items()))
        if key in seen:
            continue
        seen.add(key)
        # Spend the full step budget on the initial seeds. Cap each
        # additional candidate to prevent quadratic growth on long loops.
        bound = min(steps,8192) if refine and len(seen)>10 else steps
        plan = search(g,args,fill,memory,bound,record=record,
                      sp=sp,field_limit=limit,stops=stops,feedback=suggest if refine else None,
                      retries=queue if len(queue)<40 else None, guards=guards)
        if plan:
            plans.append(plan)
        if len(seen) >= (96 if refine else 40):
            break
    if refine and (not plans or min(p["steps"] for p in plans)>128):
        # Restart from the entry for each proposed branch flip. Bit-field
        # traces can expose e.g. the length in a packed record header.
        from itertools import chain
        branches = Branches()
        tested = set()
        seeds = [(ABIS[0],fill,patches) for fill in (0,16)]
        for args,fill,memory in chain(seeds,branches.candidates()):
            key = args,fill,tuple(sorted(memory.items()))
            if key in tested:
                continue
            tested.add(key)
            plan = search(g,args,fill,memory,min(steps,2048),record=record,branches=branches,
                          sp=sp,field_limit=limit,stops=stops)
            if plan:
                plans.append(plan)
            if len(tested)>=64:
                break
        report["bit_probes"] = len(tested)
    if not plans and mode in ("wide","callee","latch"):
        from deep import layouts
        for args,fill,memory in layouts(g,patches):
            plan = search(g,args,fill,memory,min(8192,steps),record=record,sp=sp,field_limit=limit)
            if plan:
                report["cyclic_patch"] = True
                plans.append(plan)
                break
    # In a table-bearing image prefer a witness reaching an inferred site.
    # This is a probe diagnostic, never a premise about machine execution.
    plans.sort(key=lambda p:(not any(pc in tables for pc,_ in p["transfers"]),
                             bool(p["fields"]),not p["fill"] and bool(p["fields"]),
                             -p["instructions"],len(p["fields"]),p["steps"]))
    if refine:
        # After costly attempts failed, favor a small proof over the longest
        # trace. This score supplies no trusted fact about the program.
        plans.sort(key=lambda p:(p["steps"],len(p["fields"]),p["instructions"]))
        report["searched_inputs"] = len(seen)
    return plans
