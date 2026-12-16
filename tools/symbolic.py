"""Optional bounded RV32IM path search. No solver result is a proof premise."""
import time

from analysis import BRANCHES, LOADS, STORES
from probe import SIZE, search


def arithmetic(z, op, x, y):
    if op in ("add","addi"): return x+y
    if op=="sub": return x-y
    if op in ("and","andi"): return x&y
    if op in ("or","ori"): return x|y
    if op in ("xor","xori"): return x^y
    if op in ("sll","slli"): return x<<(y&31)
    if op in ("srl","srli"): return z.LShR(x,y&31)
    if op in ("sra","srai"): return x>>(y&31)
    if op in ("slti","slt","sltiu","sltu"):
        cond = z.ULT(x,y) if op.endswith("u") else x<y
        return z.If(cond,z.BitVecVal(1,32),z.BitVecVal(0,32))
    if op=="mul": return x*y
    if op in ("mulhu","mulh","mulhsu"):
        a = z.ZeroExt if op=="mulhu" else z.SignExt
        b = z.SignExt if op=="mulh" else z.ZeroExt
        return z.Extract(63,32,a(32,x)*b(32,y))
    if op=="divu": return z.UDiv(x,y)
    if op=="div": return z.If(y==0,z.BitVecVal(-1,32),x/y)
    if op=="remu": return z.URem(x,y)
    if op=="rem": return z.SRem(x,y)
    raise ValueError("unsupported symbolic instruction "+op)


def solve(g,fixed,steps,joint,report):
    import z3 as z
    word = lambda n:z.BitVecVal(n,32)
    inputs = [z.BitVec("a%d"%i,32) for i in range(8)]
    regs = [word(0)]*32
    regs[2],regs[10:18] = word(SIZE),inputs
    initial = (z.Array("ram",z.BitVecSort(32),z.BitVecSort(8)) if joint
               else z.K(z.BitVecSort(32),z.BitVecVal(0,8)))
    for addr,value in fixed.items():
        initial = z.Store(initial,word(addr),z.BitVecVal(value,8))
    solver = z.Solver()
    solver.set(timeout=250,max_memory=512,random_seed=0)
    solver.add(*[x!=0 for x in inputs])
    deadline = time.monotonic()+6
    stats = report["solver"] = dict(version=z.get_version_string(),checks=0,nodes=0,models=0)
    seen = set()

    def exhausted():
        return (time.monotonic()>=deadline or stats["nodes"]>=4096 or
                stats["checks"]>=80 or stats["models"]>=12)

    def feasible():
        if exhausted():
            return False
        stats["checks"] += 1
        return solver.check()==z.sat

    def witness(reads):
        # Materialize only bytes read by this path. Writes are replayed in order.
        for trial in range(3):
            # Prefer small arguments and aligned reads, without making either mandatory.
            if trial==0:
                solver.push()
                solver.add(*[z.ULE(x,SIZE//2) for x in inputs])
                solver.add(*[(addr & (width-1))==0 for addr,width in reads])
                ok = feasible()
                model = solver.model() if ok else None
                solver.pop()
                if not ok:
                    continue
            else:
                if not feasible():
                    return
                model = solver.model()
            number = lambda x:model.eval(x,model_completion=True).as_long()
            args = tuple(map(number,inputs))
            patches = dict(fixed)
            if joint:
                for address,width in reads:
                    start = number(address)
                    for j in range(start,start+width):
                        patches[j] = number(z.Select(initial,word(j)))
            stats["models"] += 1
            key = args,tuple(sorted(patches.items()))
            if key not in seen:
                seen.add(key)
                yield search(g,args,0,patches,steps,record=True)
            solver.add(z.Or(*[x!=v for x,v in zip(inputs,args)]))

    def visit(pc,r,mem,reads,depth,path):
        # push/pop shares the path prefix and restores the parent on backtracking.
        while depth<32 and len(path)<min(512,steps) and not exhausted():
            if pc not in g.index or pc in g.refused or path.count(pc)>=4:
                return
            path += (pc,)
            stats["nodes"] += 1
            i = g.index[pc]
            ins = g.ops[i]
            op,a = ins.op,ins.args
            d,s = a[:2]
            nxt = pc+4
            if op in BRANCHES or op=="jalr":
                if op in BRANCHES:
                    x,y = r[d],r[s]
                    cond = {"beq":x==y,"bne":x!=y,"blt":x<y,"bge":x>=y,
                            "bltu":z.ULT(x,y),"bgeu":z.UGE(x,y)}[op]
                    edges = [(pc+a[2],cond),(nxt,z.Not(cond))]
                else:
                    target = z.simplify((r[s]+a[2])&0xfffffffe)
                    if a==(0,1,0):
                        solver.push()
                        solver.add(target==0)
                        yield from witness(reads)
                        solver.pop()
                        if z.is_bv_value(target) and target.as_long()==0:
                            return
                        edges = [(p+4,target==p+4) for p in sorted(set(path))
                                 if g.ops[g.index[p]].op in ("jal","jalr")
                                 and g.ops[g.index[p]].args[0]==1]
                    else:
                        edges = [(g.pc[j],target==g.pc[j]) for j in g.indirect.get(i,())[:8]]
                    if d:
                        r[d] = word(nxt)
                for dest,cond in sorted(edges,key=lambda e:path.count(e[0])):
                    if dest not in g.index or dest in g.refused or exhausted():
                        continue
                    solver.push()
                    solver.add(cond)
                    if feasible():
                        yield from visit(dest,r.copy(),mem,reads,depth+1,path)
                    solver.pop()
                return
            if op=="jal":
                v,nxt = word(nxt),pc+s
            elif op in ("lui","auipc"):
                v = word(s*4096+(pc if op=="auipc" else 0))
            elif op in LOADS or op in STORES:
                load = op in LOADS
                n = (LOADS if load else STORES)[op]
                addr = z.simplify(r[s if load else d]+a[2])
                solver.add(z.ULE(addr,SIZE-n))
                if load:
                    if len(reads)>=64:
                        return
                    reads += ((addr,n),)
                    parts = [z.Select(mem,addr+j) for j in reversed(range(n))]
                    v = z.Concat(*parts) if n>1 else parts[0]
                    if n<4:
                        v = (z.SignExt if op in ("lb","lh") else z.ZeroExt)(32-8*n,v)
                else:
                    for j in range(n):
                        mem = z.Store(mem,addr+j,z.Extract(8*j+7,8*j,r[s]))
                    d = 0
            else:
                y = word(a[2]) if op.endswith("i") or op=="sltiu" else r[a[2]]
                v = arithmetic(z,op,r[s],y)
            if d:
                r[d] = z.simplify(v)
            pc = nxt
    yield from visit(g.pc[g.entry],regs,initial,(),0,())
