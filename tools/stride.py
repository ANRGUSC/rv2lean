"""Infer paired input streams, scalar expression and loop variant from a natural loop."""
from textwrap import indent

from cfg import RETURN
from slices import VOLATILE, Mismatch, need


def recover(layout, start, alu):
    if layout.graph.calls or len(layout.graph.loops) != 1:
        return ""
    try:
        return generate(layout, start, layout.graph.loops[0], alu)
    except Mismatch:
        return ""


def generate(L, start, loop, alu):
    code, graph = L.code, L.graph
    h, k = loop.head, loop.latch
    need(start < h < k and loop.nodes.issubset(range(h, k+1)) and k-start < 48)
    top_test = code[k].op == "jal"
    if top_test:
        need(code[k].args[0] == 0 and code[h].op == "blt" and code[h].args[1] == 13)
        counter = code[h].args[0]
        first = graph.index[L.pc[h] + code[h].args[-1]]
        exit_pc = h+1
        need(counter in VOLATILE - set(range(10,18)) and h+1 < first < k)
    else:
        need(code[k].op == "bne" and code[k].args[0] == 13)
        other = code[k].args[1]
        need(other == 0 or other in VOLATILE - set(range(10,18)))
        first, counter, exit_pc = h, other or 13, k+1
    up = counter != 13
    need(loop.exits == {exit_pc} and set(range(first,k+1)) <= loop.nodes)
    loads = [i for i in range(first,k) if code[i].op in ("lb","lh")]
    need(len(loads) == 2)
    width = 1 if code[loads[0]].op == "lb" else 2
    need([code[i].args[1:] for i in loads] == [(10,0),(11,0)])
    need(code[loads[1]].op == code[loads[0]].op)

    # Emit explicit projections. Nested updates make definitional equality
    # compare whole symbolic states at every step (especially after stores).
    def state(i, prev, d=None, value=None, event=None, mem=None):
        pc = hex(L.pc[i] + L.widths[i])
        regs = f"{prev}.regs"
        if d is not None:
            regs = f"(fun r => if r = {d} then mask ({value}) else {regs} r)"
        ram = mem or f"{prev}.memory"
        log = f"{prev}.events" + (f" ++ [{event}]" if event else "")
        return f"let q{i} : State := ⟨{pc}, {regs}, {ram}, {log}, false, none⟩"

    def expression(ins, reg):
        if ins.op == "sub":
            # Follow sub_step so kernel reduction never unfolds addition by 2^32.
            return f"modulus + {reg(ins.args[1])} - {reg(ins.args[2])}"
        return alu(ins, reg)

    def write(i, prev, lines):
        d = code[i].args[0]
        need(d in VOLATILE)
        term = expression(code[i], lambda r: f"(read {prev} {r})")
        proof = "rfl"
        if code[i].op == "sub":
            _,a,b = code[i].args
            rule = f"sub_step {prev} {d} (read {prev} {a}) (read {prev} {b})"
            if L.c:
                rule = f"congrArg (C.data {L.widths[i]} {prev}) ({rule})"
            proof = "exact " + rule
        lines.extend([state(i, prev, d, term),
                      f"@step {i} q{i} volatile {prev} {d} {proof}"])

    # The success path must write a0 = 0, then return.
    finish, prev, zero = [], "a", {0}
    for i in range(exit_pc,len(code)):
        op, args = code[i].op, code[i].args
        if op == "jalr":
            need(args == RETURN and 10 in zero)
            ret = f"C.ret_zero {prev} {L.widths[i]} hr" if L.c else f"ret_zero {prev} hr"
            finish += [f"let done := {{{prev} with pc := 0}}", f"@step {i} done exact {ret}",
                       "exact ⟨0, rfl⟩"]
            break
        need(op in ("addi","add") and args[1] in zero and args[2] in (zero if op=="add" else {0}))
        zero.add(args[0])
        write(i, prev, finish)
        prev = f"q{i}"
    else:
        raise Mismatch

    # The entry path tracks copies and scaled strides through temporary registers.
    init, prev = [], "a"
    roles = {r:r for r in range(10,18)}
    evidence = {r:"rfl" for r in roles}
    guarded, signed = set(), False
    for i in range(start,h):
        op, args = code[i].op, code[i].args
        d = args[0]
        if op == "beq":
            need(roles.get(d) in (10,11,12) and args[1] == 0)
            role = roles[d]
            guarded.add(role)
            key = "xyz"[role-10]
            init += [f"have ne{i} : ¬ read {prev} {d} = 0 := fun e => n{key} ((show read {prev} {d} = mask {key} from {evidence[d]}).symm.trans e)",
                     f"let q{i} := @next{i} {prev}",
                     f"@step {i} q{i} branch {prev} no ne{i} read {prev} {d} = 0"]
        elif op == "bge":
            need(not top_test and args[:2] == (0,13) and roles.get(13) == 13)
            signed = True
            test = f"signed32 0 ≥ signed32 (read {prev} 13)"
            init += [f"have ne{i} : ¬ {test} := by",
                     f"  rw [show read {prev} 13 = n+1 from hn, positive_signed small, show signed32 0 = 0 from rfl]",
                     "  omega", f"let q{i} := @next{i} {prev}",
                     f"@step {i} q{i} branch {prev} no ne{i} {test}"]
        else:
            need(op in ("lui","addi","add","slli") and d not in (13,17))
            write(i, prev, init)
            role, proof = None, "rfl"
            if op == "add" and args[1] == 0 and roles.get(args[2]) == 10:
                role, proof = 10, f"copy{i}"
                init += [f"have {proof} : read q{i} {d} = mask x := by",
                         f"  change mask (mask (0 + read {prev} {args[2]})) = _",
                         f"  rw [Nat.zero_add, mask_mask, read_mask]",
                         f"  exact {evidence[args[2]]}"]
            elif op == "addi" and args[1:] == (0,0):
                role = "zero"
            elif op == "slli" and args[2] == 1 and roles.get(args[1]) in (14,15,16):
                source = roles[args[1]]
                role = ("scaled", source)
                name = {14: "dx", 15: "dy", 16: "dz"}[source]
                proof = f"(mask_mask (mask {name} * 2^1))"
            roles[d], evidence[d] = role, proof
        prev = f"q{i}"
    need(guarded == {10,11,12} and (top_test or signed))
    need(all(roles.get(j)==j for j in [10,11,12,13,17]))
    need(not up or roles.get(counter) == "zero")
    strides = []
    for role in (14,15,16):
        expected = role if width == 1 else ("scaled", role)
        regs = [r for r, v in roles.items() if v == expected]
        need(len(regs)==1)
        strides.append(regs[0])
    need(counter not in strides)
    proofs = " ".join(evidence[r] for r in [10,11,12,*strides])
    init += [f"exact scan n {'0 ' if up else ''}(streams x y z dx dy dz) ⟨s.memory, s.events⟩ (mask shift) {prev}",
             f"  rfl {proofs} rfl rfl rfl safe " + ("rfl (by rw [Nat.zero_add]; exact hn) (by simpa using small)" if up else "hn small")]

    body, prev = [], "a"
    if top_test:
        test = f"signed32 (read a {counter}) < signed32 (read a 13)"
        body += [f"have take : {test} := by",
                 f"  rw [show read a {counter} = j from idx, show read a 13 = j+(n+1) from limit,",
                 "    positive_signed small, positive_signed (show j < 2^31 by omega)]",
                 "  omega", f"let beginLoop := {{a with pc := @pc{first}}}",
                 f"@step {h} beginLoop branch a yes take {test}"]
        prev = "beginLoop"

    values, expr = {}, None
    advances, changed, stored = set(), False, False
    pointer_facts = []
    live = {10,11,12,13,17,counter,*strides}
    for i in range(first,k):
        op, args = code[i].op, code[i].args
        need(len(args)==3)
        d,a,b = args
        if i in loads:
            need(d in VOLATILE-live and a not in advances and not stored)
            key = "xy"[a-10]
            event = f"Event.load w.{key} {width}"
            val = f"unsigned (sext {8*width} {key})"
            body += [state(i, prev, d, val, event),
                     f"have ld{i} := fetch_ok {prev} b.ram w.{key} {width} hm s{key}",
                     f"@step {i} q{i} volatile {prev} {d} change loadResult {prev} (addr {prev} {a} 0) {width} (fun v => next (write {prev} {d} (unsigned (sext {8*width} v)))) = _; rw [addr_zero, show read {prev} {a} = w.{key} from h{key}]; unfold loadResult; rw [ld{i}]; rfl"]
            values[d] = ("a" if a==10 else "b", f"mask ({val})", f"(mask_mask ({val}))")
        elif op == ("sb" if width==1 else "sh"):
            need(d==12 and b==0 and 12 not in advances and not stored and values.get(a,(None,))[0]=="out")
            stored = True
            body += [state(i, prev, event=f"Event.store w.z {width} out", mem="buf.ram"),
                     f"have st := put_ok (next {prev}) b.ram w.z {width} out hm sz",
                     f"@step {i} q{i} memory change storeResult {prev} (addr {prev} 12 0) {width} (read {prev} {a}) = _; rw [addr_zero, show read {prev} 12 = w.z from hz, show read {prev} {a} = out from {values[a][2]}]; unfold storeResult; rw [st]; rfl"]
        elif op == "add" and d in (10,11,12):
            need(a==d and b==strides[d-10] and d not in advances)
            advances.add(d)
            key = "xyz"[d-10]
            write(i,prev,body)
            # State each invariant directly on the state passed to the induction
            # hypothesis. Comparing projections of different intermediate
            # states can trigger costly kernel normalization of signed loads.
            pointer_facts += [f"have p{key} : read @LAST {d} = w.advance.{key} := by",
                     f"  change mask (mask (read seed {d} + read seed {b})) = _",
                     f"  rw [mask_mask, h{key}, hd{key}]", "  rfl"]
        elif op == "addi":
            need(not changed and args==(counter,counter,1 if up else -1))
            changed = True
            write(i,prev,body)
            if up:
                body += [f"have inc : read q{i} {d} = j+1 := by",
                         f"  change mask (mask (addImm (read seed {d}) 1)) = _",
                         "  rw [mask_mask, idx, add_one, mask_mask]",
                         "  exact Nat.mod_eq_of_lt (by unfold modulus; omega)"]
            else:
                body += [f"have dec : read q{i} 13 = n := by",
                         "  change mask (mask (addImm (read seed 13) (-1))) = _",
                         "  rw [mask_mask, count, decrement (by unfold modulus; omega)]",
                         "  exact Nat.mod_eq_of_lt (by unfold modulus; omega)"]
        elif op in ("add","mul","sub","and","or","xor","sra"):
            need(d in VOLATILE-live and a in values)
            if op=="sra":
                need(values[a][0]=="mix" and b==17)
                target, role = "out", "out"
            else:
                need(expr is None and b in values and {values[a][0],values[b][0]}=={"a","b"})
                expr = expression(code[i],lambda r: values[r][0])
                target, role = f"mask ({expression(code[i],lambda r: '('+values[r][1]+')')})", "mix"
            term = expression(code[i], lambda r: f"(read {prev} {r})")
            write(i,prev,body)
            rhs = f"show read {prev} {b} = shift from hs" if b==17 else f"show read {prev} {b} = {values[b][1]} from {values[b][2]}"
            body += [f"have v{i} : read q{i} {d} = {target} := by",
                     f"  change mask (mask ({term})) = _",
                     f"  rw [mask_mask, show read {prev} {a} = {values[a][1]} from {values[a][2]}, {rhs}]"]
            if op=="sra":
                body += ["  rfl"]
            values[d] = (role,target,f"v{i}")
        else:
            raise Mismatch
        prev = f"q{i}"
    need(stored and changed and advances=={10,11,12})
    body += [line.replace("@LAST", prev) for line in pointer_facts]

    recurse = "hr px py pz hdx hdy hdz hs ram log tailSafe"
    if up:
        rank = f"(idx : read seed {counter} = j) (limit : read seed 13 = j+(n+1)) (small : j+(n+1) < 2^31)"
    else:
        rank = "(count : read seed 13 = n+1) (small : n+1 < 2^31)"
    if top_test:
        test = f"signed32 (read back {counter}) < signed32 (read back 13)"
        jump = f"C.jumpTo {prev} {L.widths[k]}" if L.c else f"jump {prev}"
        follow = [f"let back := {{{prev} with pc := @pc{h}}}",
                  f"@step {k} back change {jump} 0 (unsigned (Int.ofNat {prev}.pc + ({code[k].args[-1]}))) = _; rw [show {prev}.pc = @pc{k} from rfl]; rfl",
                  f"have nextIdx : read back {counter} = j+1 := inc",
                  "have lastBound : read back 13 = j+(n+1) := limit",
                  "cases n with",
                  "| zero =>",
                  f"  have done : ¬ {test} := by rw [nextIdx, lastBound]; exact Int.lt_irrefl _",
                  f"  let t := @next{h} back",
                  f"  @step {h} t branch back no done {test}",
                  "  have final := finish back hr",
                  "  rw [show back.memory = buf.ram from ram, show back.events = buf.log from log] at final",
                  "  exact final",
                  "| succ r =>",
                  "  exact ih r (by omega) (j+1) w.advance buf back",
                  f"    {recurse} nextIdx (by rw [lastBound, Nat.add_right_comm j 1 (r+1)]; rfl) (by rw [Nat.add_right_comm j 1 (r+1)]; exact small)"]
    elif up:
        # Rotated loop with a forward induction variable and a latch test.
        test = f"read {prev} 13 ≠ read {prev} {counter}"
        follow = [f"have nextIdx : read {prev} {counter} = j+1 := inc",
                  f"have lastBound : read {prev} 13 = j+(n+1) := limit",
                  "cases n with",
                  "| zero =>",
                  f"  have done : ¬ {test} := by rw [nextIdx, lastBound]; exact not_not_intro rfl",
                  f"  let t := @next{k} {prev}",
                  f"  @step {k} t branch {prev} no done {test}",
                  f"  have final := finish {prev} hr",
                  "  rw [ram, log] at final",
                  "  exact final",
                  "| succ r =>",
                  f"  have more : {test} := by rw [nextIdx, lastBound]; exact Nat.ne_of_gt (by omega)",
                  f"  let t := {{{prev} with pc := @pc{h}}}",
                  f"  @step {k} t branch {prev} yes more {test}",
                  f"  exact ih r (by omega) (j+1) w.advance buf {prev}",
                  f"    {recurse} nextIdx (by rw [lastBound, Nat.add_right_comm j 1 (r+1)]; rfl) (by rw [Nat.add_right_comm j 1 (r+1)]; exact small)"]
    else:
        test = f"read {prev} 13 ≠ 0"
        follow = ["cases n with",
                  "| zero =>",
                  f"  have done : ¬ {test} := fun f => f dec",
                  f"  let t := @next{k} {prev}",
                  f"  @step {k} t branch {prev} no done {test}",
                  f"  have final := finish {prev} hr",
                  "  rw [ram, log] at final",
                  "  exact final",
                  "| succ r =>",
                  f"  have more : {test} := fun e => Nat.succ_ne_zero _ (dec.symm.trans e)",
                  f"  let t := {{{prev} with pc := @pc{h}}}",
                  f"  @step {k} t branch {prev} yes more {test}",
                  f"  exact ih r (by omega) w.advance buf {prev}",
                  f"    {recurse} dec (by omega)"]
    src = L.template("stride")
    stride = ", ".join(f"mask (mask {d} * 2^1)" if width==2 else f"mask {d}" for d in ("dx","dy","dz"))
    for key,value in {"@STRIDES":stride, "@BITS":8*width, "@WIDTH":width, "@EXPR":expr,
                      "@INDEX":"(j : Nat)" if up else "", "@GEN":"j" if up else "",
                      "@HEAD":h, "@EXIT":exit_pc, "@DX":strides[0], "@DY":strides[1],
                      "@DZ":strides[2], "@RANK":rank, "@LAST":prev,
                      "@BODY":indent("\n".join(body),"    "), "@NEXT":indent("\n".join(follow),"    "),
                      "@INIT":indent("\n".join(init),"  "), "@FINISH":indent("\n".join(finish),"  ")}.items():
        src = src.replace(key,str(value))
    return L.expand(src)
