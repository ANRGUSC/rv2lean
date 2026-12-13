"""Recover a byte fold by data flow from a guarded natural loop.

The symbolic domain tracks addresses, the exclusive bound, accumulator and
current element. Each successful transfer emits a Lean equality. Unrecognized
effects, live-ins and aliases cause a conservative fallback.
"""
from textwrap import indent
from cfg import RETURN

VOLATILE = {5,6,7,*range(10,18),28,29,30,31}


class Mismatch(Exception):
    pass


def need(ok):
    if not ok:
        raise Mismatch


def recover(layout, start):
    if layout.graph.calls or len(layout.graph.loops)!=1:
        return ""
    try:
        return fold(layout, start, layout.graph.loops[0])
    except Mismatch:
        return ""


def fold(L, start, loop):
    code, graph = L.code,L.graph
    h,k = loop.head,loop.latch
    need(start<h<k and k-start<36 and loop.nodes==set(range(h,k+1)))
    need(loop.exits=={k+1} and code[k].op=="bne")
    guards = [i for i in range(start,h) if code[i].op=="beq"]
    need(len(guards)==1)
    guard=guards[0]
    need(code[guard].args[:2]==(11,0))
    zero = graph.index[L.pc[guard]+code[guard].args[2]]
    need(zero>k)
    def advance(i,prev,reg,expr):
        return [f"let q{i} := @next{i} (write {prev} {reg} ({expr}))",f"@step {i} q{i} volatile {prev} {reg} rfl"]

    def move(ins):
        need(len(ins.args)==3)
        d,a,b = ins.args
        if ins.op=="addi" and b==0: return d,a,False
        if ins.op=="add" and a==0: return d,b,True
        raise Mismatch

    def copy(i,prev):
        d,a,via_add = move(code[i])
        need(d in VOLATILE)
        val=f"read {prev} {a}"
        term=f"0 + {val}" if via_add else f"addImm ({val}) 0"
        eq="Nat.zero_add, mask_mask" if via_add else "add_zero, mask_mask, mask_mask"
        return d,a,advance(i,prev,d,term)+[
            f"have qeq{i} : read q{i} {d} = {val} := by",
            f"  change mask (mask ({term})) = _",
            f"  rw [{eq}, read_mask]"]

    # Follow both arms of the guard. In the nonempty arm infer live-in roles.
    def initial(empty):
        env={0:("zero","rfl"),10:("base","hx"),11:("length","hy")}
        prev="a"
        lines=[]
        for i in range(start, (guard+1 if empty else h)):
            ins=code[i]
            if i==guard:
                need(env.get(11)==("length","hy"))
                test=f"read {prev} 11 = 0"
                if empty:
                    lines.extend([f"have eq : {test} := hy",f"let q{i} := {{{prev} with pc := @pc{zero}}}",
                                  f"@step {i} q{i} branch {prev} yes eq {test}"])
                else:
                    lines.extend([f"have ne : ¬ {test} := fun bad => Nat.succ_ne_zero _ (hy.symm.trans bad)",
                                  f"let q{i} := @next{i} {prev}",f"@step {i} q{i} branch {prev} no ne {test}"])
            elif ins.op=="add" and ins.args[1]:
                need(not empty)
                d,a,b=ins.args
                need(d in VOLATILE and a in env and b in env)
                need({env[a][0],env[b][0]}=={"base","length"})
                term=f"read {prev} {a} + read {prev} {b}"
                lines.extend(advance(i,prev,d,term))
                lines.extend([f"have endp{i} : read q{i} {d} = left.length+1+xs.length := by",
                    f"  change mask (mask ({term})) = _",
                    f"  rw [mask_mask, show read {prev} {a} = _ from {env[a][1]}, show read {prev} {b} = _ from {env[b][1]}]",
                    "  apply Eq.trans (Nat.mod_eq_of_lt (by omega))","  omega"])
                env[d]=("end",f"endp{i}")
            else:
                d,a,steps=copy(i,prev)
                need(a in env)
                lines.extend(steps)
                env[d]=(env[a][0],f"(qeq{i}.trans {env[a][1]})")
            prev=f"q{i}"
        return env,prev,lines

    def finish(first,prev,source):
        lines=[]
        evidence="rfl"
        i=first
        while i<len(code) and code[i].op!="jalr":
            d,a,steps=copy(i,prev)
            need(a==source and i-first<5)
            lines.extend(steps)
            source,evidence,prev=d,f"(qeq{i}.trans {evidence})",f"q{i}"
            i+=1
        need(source==10 and i<len(code) and code[i].args==RETURN)
        ret=f"C.ret_zero {prev} {L.widths[i]} hr" if L.c else f"ret_zero {prev} hr"
        lines.extend([f"let done := {{{prev} with pc := 0}}", f"@step {i} done exact {ret}"])
        return lines,evidence

    pre,seed,entry=initial(False)
    empty,q,nil=initial(True)
    src=10 if code[zero].op=="jalr" else move(code[zero])[1]
    need(empty.get(src,("",))[0]=="zero")
    tail,_=finish(zero,q,src)
    nil+=["have hr : read "+q+" 1 = 0 := rfl"]+tail+[
        "refine ⟨0, ?_⟩","simp only [visits, List.append_nil]","rw [show (array []).2 = [] from rfl, ← mem]","rfl"]
    acc=10 if code[k+1].op=="jalr" else move(code[k+1])[1]
    need(pre.get(acc,("",))[0]=="zero")
    endcode,evidence=finish(k+1,"s",acc)
    endcode += [f"have out : read done 10 = read seed {acc} := {evidence}",
                "exact ⟨0, by rw [← out]; rfl⟩"]
    loads=[i for i in range(h,k) if code[i].op=="lbu"]
    need(len(loads)==1)
    ptr=code[loads[0]].args[1]
    need(pre.get(ptr,("",))[0]=="base")
    ends=[r for r in code[k].args[:2] if pre.get(r,("",))[0]=="end"]
    need(len(ends)==1)
    stop=ends[0]
    need(len({acc,ptr,stop})==3)
    env={ptr:("p","pointer"),acc:("sum","rfl"),stop:("limit","rfl")}
    prev="a"
    body=[]
    stored=None
    for i in range(h,k):
        ins=code[i]
        need(len(ins.args)==3)
        d,a,b=ins.args
        need(d in VOLATILE)
        after=f"q{i}"
        def role(r): return env.get(r,(None,))[0]
        def fact(r):
            need(r in env)
            return env[r][1]
        def rewrite(r):
            return f"show read {prev} {r} = _ from {fact(r)}"
        if ins.op=="lbu":
            need(role(a)=="p" and b==0)
            body.extend([f"let {after} := {{@next{i} (write {prev} {d} x.val) with events := seed.events ++ [Event.load left.length 1]}}",
                f"have ld : loadLE {prev} left.length 1 = some x.val := load_head (s := {prev}) mem (by omega)",
                f"@step {i} {after} change loadResult {prev} (addr {prev} {a} 0) 1 (fun v => next (write {prev} {d} v)) = _; rw [addr_zero, {rewrite(a)}]; unfold loadResult; rw [ld]; rfl",
                f"have val{i} : read {after} {d} = x.val := by",
                "  change mask (mask x.val) = _","  rw [mask_mask]",
                "  exact Nat.mod_eq_of_lt (by unfold modulus; omega)"])
            env[d]=("x",f"val{i}")
        elif ins.op=="sb":
            need(not stored and role(a) in ("inc","byte"))
            stored="x.val+1" if role(a)=="inc" else "(incByte x).val"
            lemma="store_head" if role(a)=="inc" else "store_narrow"
            if b==0 and role(d)=="p":
                offset,addr="0",f"(addr_zero {prev} {d}).trans {fact(d)}"
            elif b==-1 and role(d)=="next":
                offset,addr="(-1)",f"addr_prev {prev} {d} left.length {fact(d)}"
            else: raise Mismatch
            proof=f"store_step {prev} {d} {a} {offset} left.length ({stored}) _ ({addr}) {fact(a)} st"
            if L.c: proof=f"congrArg (C.data {L.widths[i]} {prev}) ({proof})"
            body.extend([f"let {after} := {{@next{i} {prev} with memory := left ++ incByte x :: (xs ++ right), events := {prev}.events ++ [Event.store left.length 1 ({stored})]}}",
                f"have st := {lemma} (s := next {prev}) (left := left) (x := x) (tail := xs ++ right) mem (by omega)",
                f"@step {i} {after} memory exact {proof}"])
        elif ins.op=="addi" and b==1 and role(a) in ("p","x"):
            p=role(a)=="p"
            expr=f"addImm (read {prev} {a}) 1"
            body+=advance(i,prev,d,expr)+[f"have val{i} : read {after} {d} = {'left.length' if p else 'x.val'}+1 := by",
                f"  change mask (mask ({expr})) = _"]
            if p: body+=[f"  rw [{rewrite(a)}, add_one, mask_mask, mask_mask]","  exact Nat.mod_eq_of_lt (by omega)"]
            else: body+=[f"  rw [{rewrite(a)}, byte_inc]"]
            env[d]=("next" if p else "inc",f"val{i}")
        elif ins.op=="andi" and b==255 and role(a)=="inc":
            expr=f"read {prev} {a} &&& unsigned 255"
            body+=advance(i,prev,d,expr)+[f"have val{i} : read {after} {d} = (incByte x).val := by",
                f"  change mask (mask ({expr})) = _",f"  rw [{rewrite(a)}, narrow]"]
            env[d]=("byte",f"val{i}")
        elif ins.op=="add" and a and b:
            need(role(a)=="sum" and role(b) in ("x","byte") and a==acc)
            term=f"read {prev} {a} + read {prev} {b}"
            elem="x.val" if role(b)=="x" else "(incByte x).val"
            body+=advance(i,prev,d,term)+[f"have val{i} : read {after} {d} = mask (read seed {acc} + {elem}) := by",
                f"  change mask (mask (read seed {acc} + read {prev} {b})) = _",f"  rw [mask_mask, {rewrite(b)}]"]
            env[d]=("rawSum" if role(b)=="x" else "newSum",f"val{i}")
        else:
            d,a,steps=copy(i,prev)
            body+=steps
            env[d]=(role(a),f"(qeq{i}.trans {fact(a)})")
        prev=after
    first,second,_=code[k].args
    compared=second if first==stop else first
    need(role(ptr)=="next" and role(compared)=="next" and role(stop)=="limit")
    need(role(acc)==("newSum" if stored else "rawSum"))
    body.extend([f"have px : read {prev} {ptr} = left.length+1 := {fact(ptr)}",
                 f"have cmp : read {prev} {compared} = left.length+1 := {fact(compared)}",
                 f"have value : read {prev} {acc} = mask (read seed {acc} + {'(incByte x).val' if stored else 'x.val'}) := {fact(acc)}",
                 f"have he : read {prev} {stop} = read seed {stop} := {fact(stop)}"])
    event="Event.load left.length 1"
    if stored: event+=f", Event.store left.length 1 ({stored})"
    body+=[f"have ev : {prev}.events = seed.events ++ [{event}] := by"]
    if stored: body+= [f"  change (seed.events ++ [Event.load left.length 1]) ++ [Event.store left.length 1 ({stored})] = _","  rw [List.append_assoc]"]
    body+=["  rfl"]
    entry += [f"have done := scan left x xs right {seed} rfl mem {pre[ptr][1]} {pre[stop][1]} (by omega)",
              f"rw [show read {seed} {acc} = 0 from {pre[acc][1]}, Nat.zero_add] at done","exact done"]
    src=L.template("array")
    replacements={"@HEAD":str(h),"@BACK":str(k),"@EXIT":str(k+1),
        "@PTR":str(ptr),"@STOP":str(stop),"@ACC":str(acc),"@LAST":prev,
        "@TEST":f"read {prev} {first} ≠ read {prev} {second}",
        "@FINISH":indent("\n".join(endcode),"  "),"@BODY":indent("\n".join(body),"    "),
        "@EMPTY":indent("\n".join(nil),"    "),"@ENTER":indent("\n".join(entry),"    "),
        "@FUNCTION":"bumpSum" if stored else "byteSum",
        "@MAPPED":"xs.map incByte" if stored else "xs",
        "@RESULT":"(x::xs).map incByte" if stored else "(x::xs)",
        "@ELEM":"incByte x" if stored else "x",
        "@STORE":f".store p 1 ({stored}) :: " if stored else "",
        "@MEMORY":"rfl" if stored else "exact mem", "@FRAME":"", "@NILMEM":"" if stored else f"rw [show {prev}.memory = left ++ x :: right from mem] at done", "@X":"x" if stored else "_"}
    for key,val in replacements.items(): src=src.replace(key,val)
    return L.expand("\n".join(l.rstrip() for l in src.splitlines())+"\n")
