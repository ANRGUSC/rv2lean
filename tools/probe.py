"""Small untrusted witness search. A simulated return is only a proposal.
Lean independently checks access bounds, targets, progress and the ABI frame.
The published domain never uses a probe's step count or its return value."""
from analysis import LOADS, STORES, BRANCHES
from discover import signed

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


def search(g, args, fill, patches, steps, *, record=False):
    reg = [0]*32
    reg[2], reg[10:18] = SIZE, args
    # Track dependencies on initial memory separately from pointer origins.
    deps = [frozenset()]*32
    origin = [None]*32
    for i in range(10,18):
        origin[i] = f"(mask (r {i}))", 0
    mem, spills, fields, visited = {}, {}, set(), set()
    pc = g.pc[g.entry]
    for step in range(steps):
        if pc not in g.index or pc in g.refused:
            return None
        visited.add(pc)
        i = g.index[pc]
        op, a = g.ops[i].op, g.ops[i].args
        d, src = a[:2]
        nextpc, tag, trace = pc+4, None, frozenset()
        if op in BRANCHES:
            fields.update(deps[d] | deps[src])
            x,y = reg[d],reg[src]
            if op in ('blt','bge'):
                x,y = signed(x,32),signed(y,32)
            if {'beq':x==y,'bne':x!=y,'blt':x<y,'bge':x>=y,'bltu':x<y,'bgeu':x>=y}[op]:
                nextpc = pc+a[2]
            d = 0
        elif op == 'jal':
            v, nextpc = pc+4, pc+src
        elif op == 'jalr':
            fields.update(deps[src])
            v, nextpc = pc+4, (reg[src]+a[2]) & 0xfffffffe
            if a == (0,1,0):
                if nextpc == 0:
                    if len(fields) > 24: return None
                    return dict(args=list(args),fill=fill,fields=sorted(fields),steps=step+1,
                                instructions=len(visited),stores=len(mem),
                                **({"visited":sorted(visited)} if record else {}))
            elif g.indirect.get(i) != g.index.get(nextpc) or i not in g.indirect:
                return None
        elif op in ('lui','auipc'):
            v = (pc if op=='auipc' else 0)+src*4096
        elif op in LOADS or op in STORES:
            read = op in LOADS
            base = src if read else d
            n = (LOADS if read else STORES)[op]
            p = (reg[base]+a[2]) & MASK
            if p+n > SIZE: return None
            fields.update(deps[base])
            if read:
                v = sum(mem.get(j,patches.get(j,fill >> (8*(j%4)) & 255)) << (8*(j-p))
                        for j in range(p,p+n))
                if op in ('lb','lh'): v = signed(v,8*n)
                if p in spills:
                    tag, trace = spills[p]
                elif not any(j in mem for j in range(p,p+n)):
                    loc = hex(p)
                    if origin[base]:
                        root, delta = origin[base]
                        loc = f"(addImm {root} ({delta+a[2]}))"
                    if len(loc)>256: return None
                    trace = deps[base] | {loc}
                    if n == 4: tag = f"(readWord {loc})", 0
            else:
                for q in range(p-3,p+n):
                    spills.pop(q,None)
                for j in range(n):
                    mem[p+j] = (reg[src] >> (8*j)) & 255
                if n == 4: spills[p] = origin[src], deps[src]
                d = 0
        else:
            imm = op.endswith('i') or op == 'sltiu'
            b = a[2]
            v = alu(op,reg[src],b if imm else reg[b])
            trace = deps[src] if imm else deps[src] | deps[b]
            if op == 'addi' and origin[src]:
                tag = origin[src][0], origin[src][1]+b
        if d:
            reg[d], origin[d], deps[d] = v & MASK, tag, trace
        pc = nextpc
    return None


def proposals(g,report,steps=512,*,record=False):
    patches = {int(addr,0)+j:b for addr,x in report['pointer_slots'].items()
               for j,b in enumerate(int(x,0).to_bytes(4,'little'))}
    plans = []
    for fill in (16,0):
        for args in ABIS:
            plan = search(g,args,fill,patches,steps,record=record)
            if plan:
                plan['patches'] = sorted(patches.items())
                plans.append(plan)
    # Favor no assumptions on memory. Within a tier prefer a nonzero
    # descriptor, then a larger fraction of the CFG and shorter traces.
    plans.sort(key=lambda p:(bool(p['fields']),not p['fill'] and bool(p['fields']),
                             -p['instructions'],len(p['fields']),p['steps']))
    return plans
