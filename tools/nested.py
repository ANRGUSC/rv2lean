"""Reconstruct indexed inner folds followed by a countdown update.

Recover induction variables from the two natural loops. An outer zero-trip
guard can select a duplicate loop or bypass just the inner body. The inner
latch may compare an increasing index or a separate remaining count.
"""
from textwrap import indent
from cfg import RETURN
from slices import need, Mismatch, VOLATILE

BINARY={"add":"+","mul":"*","or":"|||","and":"&&&","xor":"^^^"}


def recover(L,start):
    pairs=[(i,o) for i in L.graph.loops for o in L.graph.loops if i.nodes < o.nodes]
    if len(pairs)!=1 or L.graph.calls: return ""
    try: return indexed(L,start,*pairs[0])
    except Mismatch: return ""


def subst(src,**roles):
    for key in sorted(roles,key=len,reverse=True):
        src=src.replace("@"+key,str(roles[key]))
    return src


def indexed(L,start,inner,outer):
    code=L.code
    def op(i):
        need(0<=i<len(code))
        return code[i].op,code[i].args
    def edge(i,r):
        name,args=op(i)
        need(name=="beq" and args[:2]==(r,0))
        return L.graph.index[L.pc[i]+args[2]]
    def ret(i):
        need(op(i)==("jalr",RETURN) and L.widths[i]==L.widths[-1])
    ret0=edge(start,11)
    ret(ret0)
    guard=start+1
    zero=edge(guard,12)
    h,k=inner.head,inner.latch
    need(inner.nodes==set(range(h,k+1)) and inner.exits=={k+1})
    need(outer.head in (guard,guard+1) and outer.exits=={outer.latch+1})
    test=op(k)
    need(test[0]=="bne")
    separate=test[1][1]==0
    init=guard+1
    idx=op(init)[1][0]
    need(op(init)==("addi",(idx,0,0)))
    fn,args=op(h)
    tmp=args[0]
    need(fn in BINARY and args[1:]==(10,10))
    need(op(h+1)==("add",(10,tmp,idx)))
    need(op(h+2)==("addi",(idx,idx,1)))
    tail=outer.latch-2
    roles={idx}
    if separate:
        neg,cnt=op(init+1)[1][0],test[1][0]
        need(len({idx,neg,cnt,tmp})==4 and h==init+3 and k==h+5 and tail==k+2)
        need(op(init+1)==("addi",(neg,0,1)) and op(init+2)==("addi",(cnt,12,0)))
        need(op(h+3)==("addi",(cnt,cnt,-1)) and op(h+4)==("addi",(neg,neg,-1)))
        need(op(k+1)==("sub",(10,tmp,neg)))
        roles.update((neg,cnt,tmp))
    else:
        need(h==init+1 and tmp==10 and k==h+3 and test[1][:2]==(12,idx) and tail==k+1)
    need(roles<=VOLATILE-{10,11,12})
    combine=op(tail)[0]
    need(combine in BINARY)
    def step(i,s,t,expr):
        r=op(i)[1][0]
        return f"let {t} := @next{i} (write {s} {r} ({expr}))\n@step {i} {t} volatile {s} {r} rfl"
    def body(steps,n=4):
        return indent("\n".join(steps)," "*n)
    src=L.total(L.template("fused"))
    calc=[step(h,"a","b",f"read a 10 {BINARY[fn]} read a 10"),
          step(h+1,"b","c",f"read b {tmp} + read b {idx}"),
          step(h+2,"c","d",f"addImm (read c {idx}) 1")]
    if separate:
        calc+=[step(h+3,"d","e",f"addImm (read d {cnt}) (-1)"),
               step(h+4,"e","f",f"addImm (read e {neg}) (-1)")]
        sub=f"sub_step t 10 (read t {tmp}) (read t {neg})"
        if L.c: sub=f"congrArg (C.data {L.widths[k+1]} t) ({sub})"
        src=subst(src,AUX=f"(left : read seed {cnt} = k+1) (minus : read seed {neg} = mask (modulus+1-j))",
            DECREMENT=f"""    have dec : read f {cnt} = k := by
      change mask (mask (addImm (read seed {cnt}) (-1))) = _
      rw [mask_mask,left,decrement (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have neg : read f {neg} = mask (modulus-j) := by
      change mask (mask (addImm (read seed {neg}) (-1))) = _
      rw [mask_mask,minus,neg_index j (by omega),mask_mask]""",
            LAST="f",TEST=f"read f {cnt} ≠ 0",EQUAL="exact not_not_intro dec",
            DIFF="exact fun bad => Nat.succ_ne_zero _ (dec.symm.trans bad)",
            INV="dec (by rw [neg,Nat.add_sub_add_right])",
            AFTER=f"""      let u := @next{k+1} (write t 10 (modulus + read t {tmp} - read t {neg}))
      @step {k+1} u volatile t 10 exact {sub}
      apply post u _ rfl rfl rfl
      change mask (mask (modulus + read b {tmp} - read f {neg})) = read f 10
      rw [mask_mask,neg,Nat.add_comm modulus,sub_neg_index _ j (by omega),prod,carry,Nat.add_comm j]""")
    else:
        src=subst(src,AUX="",LAST="d",TEST=f"read d 12 ≠ read d {idx}",
            DECREMENT="    have limit : read d 12 = j+(k+1) := hm",
            EQUAL="rw [limit,inc]; exact not_not_intro rfl",DIFF="rw [limit,inc]; exact Nat.ne_of_gt (by omega)",
            AFTER="      exact post d rfl rfl rfl rfl",INV="")
    def rounds(head,end,empty):
        need(op(end)==(combine,(10,10,11)) and op(end+1)==("addi",(11,11,-1)))
        need(op(end+2)==("bne",(11,0,L.pc[head]-L.pc[end+2])))
        ret(end+3)
        enter=[]
        prev="a"
        if head==guard:
            enter+=[f"let a := resume seed @pc{guard}"]
            if empty:
                enter += ["have eq : read a 12 = 0 := hm.trans small",f"let b := {{a with pc := @pc{end}}}",
                          f"@step {guard} b branch a yes eq read a 12 = 0"]
            else:
                enter += ["have ne : ¬ read a 12 = 0 := fun bad => small (hm.symm.trans bad)",
                          f"let b := @next{guard} a",f"@step {guard} b branch a no ne read a 12 = 0"]
            prev="b"
        else:
            enter+=[f"let a := resume seed @pc{head}"]
        if empty:
            enter+=["exact post seed (by rw [small]; rfl) rfl rfl rfl"]
        else:
            enter+=[step(init,prev,"u","0")]
            prev="u"
            if separate:
                enter += [step(init+1,"u","v","1"),step(init+2,"v","w","addImm (read v 12) 0"),
                          f"have left : read w {cnt} = m := by",
                          "  change mask (mask (addImm (read seed 12) 0)) = _",
                          "  rw [add_zero,mask_mask,mask_mask,read_mask,hm]"]
                prev="w"
            enter+=["cases m with","| zero => exact (small rfl).elim",
                    f"| succ k => exact scan k 0 {prev} out rfl (by rw [Nat.zero_add]; exact hm) "+
                    ("left (by change mask (mask 1) = mask (modulus + 1 - 0); decide +kernel) " if separate else "")+"post"]
        return subst(L.template("round"),NAME="skip" if empty else "rounds",
                     BOUND="small : m = 0" if empty else "small : m ≠ 0",OUTER=head,
                     END=end,DEC=end+1,LATCH=end+2,RETURN=end+3,ENTER=body(enter)).rstrip()
    in_loop=outer.head==guard
    if in_loop: need(zero==tail)
    else: need(any(l.head==zero and l.latch==zero+2 for l in L.graph.loops))
    both=rounds(outer.head,tail,False)+"\n\n"+rounds(guard if in_loop else zero,zero,True)
    def arm(empty):
        lines=["rw [show mask z = _ from hm]"]
        if not in_loop:
            if empty:
                lines+=[f"let t := {{b with pc := @pc{zero}}}","have ok : read b 12 = 0 := hm",f"@step {guard} t branch b yes ok read b 12 = 0"]
            else:
                lines+=[f"let t := @next{guard} b","have ok : ¬ read b 12 = 0 := fun bad => Nat.succ_ne_zero _ (hm.symm.trans bad)",f"@step {guard} t branch b no ok read b 12 = 0"]
        lines+=["exact skip n 0 a rfl eq hm rfl" if empty else "exact rounds n (m+1) a rfl eq hm (Nat.succ_ne_zero _)"]
        return body(lines,8)
    src=subst(src,ROUNDS=both,ZERO=arm(True),NONZERO=arm(False),HEAD=h,TAIL=tail,INDEX=idx,
              TMP=tmp,OP=BINARY[fn],BACK=k,BODY=body(calc),START=start,RET=ret0)
    src=subst(src,JOIN=BINARY[combine])
    return L.expand("\n".join(l.rstrip() for l in src.splitlines())+"\n")


def rotated(L,start):
    """Rotated outer loop with a negative induction variable and carry fixup."""
    import re
    loops=L.graph.loops
    if len(loops)!=2 or not loops[0].nodes<loops[1].nodes: return ""
    inner,outer=loops
    h,k=inner.head,inner.latch
    update=outer.latch-2
    base=outer.head
    if (h!=base+3 or k!=h+5 or update!=start+3 or base!=update+3 or
        inner.exits!={k+1} or len(outer.exits)!=1): return ""
    end,=outer.exits
    if end!=k+3 or end>=len(L.code) or L.widths[end]!=L.widths[-1]: return ""
    def inst(i): return L.code[i].op,L.code[i].args
    def isop(i,name,*args): return inst(i)==(name,args)
    def delta(i,j): return L.pc[j]-L.pc[i]
    one,idx,neg,tmp,test=[inst(i)[1][0] for i in (start+1,h-2,h-1,h,h+3)]
    roles={one,idx,neg,tmp,test}
    if len(roles)!=5 or not roles<=VOLATILE-{10,11,12}: return ""
    # Each rule binds the registers of one proof obligation. A branch target
    # or a register outside the inferred roles invalidates this candidate.
    if not (isop(start,"beq",11,0,delta(start,end)) and isop(start+1,"addi",one,0,1)
            and isop(start+2,"jal",0,delta(start+2,base)) and isop(end,"jalr",*RETURN)):
        return ""
    join,args=inst(update)
    if not (join in BINARY and args==(10,10,11) and isop(update+1,"addi",11,11,-1)
            and isop(outer.latch,"beq",11,0,delta(outer.latch,end))
            and isop(base,"beq",12,0,delta(base,update))
            and isop(h-2,"addi",idx,0,0) and isop(h-1,"addi",neg,0,1)):
        return ""
    fn,args=inst(h)
    if not (fn in BINARY and args==(tmp,10,10) and isop(h+1,"add",10,idx,tmp)
            and isop(h+2,"addi",neg,neg,-1) and isop(h+3,"add",test,12,neg)
            and isop(h+4,"addi",idx,idx,1) and isop(k,"bne",test,one,delta(k,h))
            and isop(k+1,"sub",10,tmp,neg) and isop(k+2,"jal",0,delta(k+2,update))):
        return ""
    src=L.total(L.template("nested"))
    registers={"14":neg,"15":idx,"17":test,"ONE":one,"TMP":tmp}
    src=re.sub(r'((?:read|write) \w+ )(14|15|17|ONE|TMP)\b',
               lambda m:m[1]+str(registers[m[2]]),src)
    src=src.replace("x*x","x"+BINARY[fn]+"x").replace(" * "," "+BINARY[fn]+" ").replace("^^^",BINARY[join])
    for j,state in [(2,"c"),(16,"h")]:
        i=start+j
        op=f"C.jumpTo {state} {L.widths[i]}" if L.c else f"jump {state}"
        proof=(f"change {op} 0 (unsigned (Int.ofNat {state}.pc + ({inst(i)[1][-1]}))) = _; "
               f"rw [show {state}.pc = {hex(L.pc[i])} from rfl]; rfl")
        src=src.replace(f"@jump{j} {state}",proof)
    sub=f"sub_step g 10 (read g {tmp}) (read g {neg})"
    if L.c: sub=f"congrArg (C.data {L.widths[k+1]} g) ({sub})"
    src=src.replace("@SUB","exact "+sub)
    src=re.sub(r'(@pc|@next|@step )(\d+)',lambda m:m[1]+str(start+int(m[2])),src)
    return L.expand(src)
