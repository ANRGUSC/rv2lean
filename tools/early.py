"""Prove bounded first-zero loops. Recognize taken and falling exit edges."""
from textwrap import indent
from cfg import RETURN
from slices import VOLATILE


def early(L,start,alu):
    if L.graph.calls or len(L.graph.loops)!=1: return ""
    code=L.code
    loop=L.graph.loops[0]
    h,k=loop.head,loop.latch
    # A compiler can rotate the loop so the latch precedes the header.
    # Follow the two real successors and require one unique entry jump.
    rotated = k + 1 == h and k >= start+3 and code[k].op == "beq"
    if len(loop.nodes)!=4 or h-start>12 or h+1>=len(code): return ""
    if rotated:
        jump = k-2
        if code[jump].op!="jal" or code[jump].args[0]!=0 or L.graph.succ[jump]!={h}: return ""
        exit_pc=L.graph.index[L.pc[k]+code[k].args[2]]
    else:
        if k-h<3 or code[k].op!="bne": return ""
        exit_pc=k+1
    if code[h].op not in ("srai","srli","slli","andi","addi","ori","xori"):
        return ""
    reg,src,_=code[h].args
    count,limit,_=code[k].args
    if (src!=reg or len({count,limit,reg})!=3 or not {count,limit,reg}<=VOLATILE
        or code[k-1].op!="addi" or code[k-1].args!=(count,count,1)): return ""
    test=code[h+1]
    if test.op not in ("beq","bne") or test.args[:2]!=(reg,0): return ""
    target=L.graph.index[L.pc[h+1]+test.args[2]]
    eq=test.op=="beq"
    success,cont=(target,h+2) if eq else (h+2,target)
    if cont!=k-1 or loop.exits!={success,exit_pc}: return ""
    def ret(i): return i<len(code) and code[i].op=="jalr" and code[i].args==RETURN
    if not ret(exit_pc+1) or code[exit_pc].op!="addi" or code[exit_pc].args[:2]!=(10,0): return ""
    fallback=code[exit_pc].args[2]%(2**32)
    def copy(i,r):
        x=code[i]
        return (x.op=="add" and x.args==(10,0,r)) or (x.op=="addi" and x.args==(10,r,0))
    direct=ret(success) and count==10
    if not direct and not (copy(success,count) and ret(success+1)): return ""
    def returnAt(i,prev):
        width=f" {L.widths[i]}" if L.c else ""
        prefix="C." if L.c else ""
        return [f"let out := {{{prev} with pc := 0}}",
                f"@step {i} out exact {prefix}ret_zero {prev}{width} hr"]
    # Prefix abstract interpretation records constants and the original input.
    env={10:"input"}
    prev="a"
    intro=[]
    for i in range(start,jump if rotated else h):
        ins=code[i]
        if ins.op not in ("add","addi"): return ""
        d,a,b=ins.args
        if d not in VOLATILE: return ""
        if ins.op=="addi" and a==0: value=b%(2**32)
        elif ins.op=="add" and a==0 and b==10 and env.get(b)=="input": value=env[b]
        elif ins.op=="addi" and b==0 and a==10 and env.get(a)=="input": value=env[a]
        else: return ""
        env[d]=value
        term=alu(ins,lambda r:f"(read {prev} {r})")
        if value=="input":
            move="Nat.zero_add" if ins.op=="add" else "add_zero, mask_mask"
            intro.extend([f"have copy{i} : read {prev} 10 = mask x := rfl"])
            moveproof=f"rw [copy{i}, {move}, mask_mask, mask_mask]"
        intro.extend([f"let p{i} := @next{i} (write {prev} {d} ({term}))",
                      f"@step {i} p{i} volatile {prev} {d} rfl"])
        if value=="input":
            intro.extend([f"have init{i} : read p{i} {d} = mask x := by",
                          f"  change mask (mask ({term.replace(f'(read {prev} 0)','0')})) = _",
                          f"  {moveproof}"])
            env[d]=f"init{i}"
        prev=f"p{i}"
    if rotated:
        op = f"C.jumpTo {prev} {L.widths[jump]}" if L.c else f"jump {prev}"
        intro += [f"let entry := {{{prev} with pc := @pc{h}}}",
                  f"@step {jump} entry change {op} 0 (unsigned (Int.ofNat {prev}.pc + {code[jump].args[-1]})) = _; rw [show {prev}.pc = @pc{jump} from rfl]; rfl"]
        prev = "entry"
    bound=env.get(limit)
    if env.get(count)!=0 or not isinstance(bound,int) or not 0<bound<2**32 or not isinstance(env.get(reg),str):
        return ""
    init="rfl" if env[reg]=="input" else env[reg]
    intro+= [f"exact search_correct {bound-1} 0 (mask x) {prev} rfl {init} rfl rfl rfl"]
    def arm(hit):
        taken=(eq==hit)
        rel="=" if eq else "≠"
        hyp="zero" if hit else "nz"
        proof=hyp if eq or not hit else "(not_not_intro zero)"
        rhs=f"{{b with pc := @pc{target}}}" if taken else f"@next{h+1} b"
        lines=[f"have choice : {'' if taken else '¬ '}read b {reg} {rel} 0 := {proof}",
               f"let c := {rhs}", f"@step {h+1} c branch b {'yes' if taken else 'no'} choice read b {reg} {rel} 0"]
        if hit:
            last="c"
            if not direct:
                extra=code[success].op=="add"
                val=f"0 + read c {count}" if extra else f"addImm (read c {count}) 0"
                lines.extend([f"let d := @next{success} (write c 10 ({val}))",f"@step {success} d volatile c 10 rfl"])
                last="d"
            lines+=returnAt(success+int(not direct),last)
            if direct: lines+=["have result : read out 10 = j := index"]
            else:
                simp="Nat.zero_add" if extra else "add_zero, mask_mask"
                lines+=["have result : read out 10 = j := by",f"  change mask (mask ({val})) = _",
                        f"  rw [{simp}, mask_mask, read_mask]", "  exact index"]
            lines+=["exact ⟨0, by rw [← result]; rfl⟩"]
        return indent("\n".join(lines),"      ")
    src=L.total(L.template("early"))
    test = "read d @COUNT " + ("=" if rotated else "≠") + " read d @LIM"
    for key,val in {
            "@ENDTEST": test if rotated else "¬ " + test,
            "@ENDPROOF": "rank" if rotated else "not_not_intro rank",
            "@ENDSTATE": "{d with pc := @pc@EXIT}" if rotated else "@next@BACK d",
            "@MORESTATE": "@next@BACK d" if rotated else "{d with pc := @pc@HEAD}",
            "@ENDCHOICE": "yes" if rotated else "no",
            "@MORECHOICE": "no" if rotated else "yes",
            "@TEST": test}.items():
        src=src.replace(key,val)
    for key,val in {"@INIT":indent("\n".join(intro),"  "),"@FOUND":arm(True),"@MORE":arm(False),
                    "@DONE":indent("\n".join(returnAt(exit_pc+1,"e")),"        "),
                    "@BACK":k,"@STEP":k-1,"@HEAD":h,"@EXIT":exit_pc,"@REG":reg,"@COUNT":count,
                    "@BOUND":bound,"@LIM":limit,"@FALLBACK":fallback,
                    "@OP":alu(code[h],lambda r:"x")}.items():
        src=src.replace(key,str(val))
    return L.expand(src)
