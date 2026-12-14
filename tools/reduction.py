"""Infer two input ranges, a loop-carried value and one final store.

Recognize indexed and pointer iteration from def-use facts, independently
of the arithmetic operation and the chosen temporary registers. Only the
generated Lean proof certifies a candidate.
"""
import re
from textwrap import indent

from cfg import RETURN
from slices import VOLATILE, Mismatch, need


def recover(layout, start, alu):
    if layout.graph.calls or len(layout.graph.loops) != 1:
        return ""
    try:
        return derive(layout, start, layout.graph.loops[0], alu)
    except (Mismatch, KeyError):
        return ""


def derive(L, start, loop, alu):
    code, graph = L.code, L.graph
    h, k = loop.head, loop.latch
    need(start < h < k and k-start < 36 and len(loop.exits) == 1)
    exit_pc, = loop.exits
    indexed = code[k].op == "jal"
    if indexed:
        need(code[h].op == "blt" and code[k].args[0] == 0 and exit_pc == h+1)
        index, bound, delta = code[h].args
        first = graph.index[L.pc[h]+delta]
        need(bound == 13 and index in VOLATILE-{10,11,12,13} and h+1 < first < k)
    else:
        need(code[k].op == "bne" and exit_pc == k+1)
        first, index = h, None
    need(loop.nodes == (set(range(first,k+1)) | {h}) and exit_pc+2 < len(code))
    store, zero, ret = code[exit_pc:exit_pc+3]
    need(store.op == "sw" and store.args[0] == 12 and store.args[2] == 0)
    acc = store.args[1]
    need(acc in VOLATILE-{10,11,12,13,index})
    need(zero.op == "addi" and zero.args == (10,0,0) and ret.op == "jalr" and ret.args == RETURN)
    pre = "C." if L.c else ""
    width = f" {L.widths[exit_pc+2]}" if L.c else ""
    store_op = f"storeResult a (addr a 12 0) 4 (read a {acc})"
    if L.c:
        store_op = f"C.data {L.widths[exit_pc]} a ({store_op})"
    finish = [
        f"let t := {{{L.fall(exit_pc)} a with memory := put ram z 4 v, events := a.events ++ [Event.store z 4 v]}}",
        f"@step {exit_pc} t memory change {store_op} = _; rw [addr_zero, show read a 12 = z from hz, show read a {acc} = v from hv]; unfold storeResult; rw [put_ok (next a) ram z 4 v hm ok]; rfl",
        f"let u := {L.fall(exit_pc+1)} (write t 10 (addImm 0 0))",
        f"@step {exit_pc+1} u volatile t 10 rfl",
        "let done := {u with pc := 0}",
        f"@step {exit_pc+2} done exact {pre}ret_zero u{width} hr",
        "rw [← hl]", "exact ⟨0,rfl⟩"]

    def write(i, prev, lines):
        inst = code[i]
        d = inst.args[0]
        need(d in VOLATILE)
        rhs = alu(inst, lambda r:f"(read {prev} {r})")
        lines.extend([f"let q{i} : State := ⟨{hex(L.pc[i]+L.widths[i])}, fun r => if r = {d} then mask ({rhs}) else {prev}.regs r, {prev}.memory, {prev}.events, false, none⟩",
                      f"@step {i} q{i} volatile {prev} {d} rfl"])
        return rhs

    # Header invariants are derived from the loop live-ins. A pointer
    # bound may reuse a3 once the original length is dead.
    init, prev, clear = [], "a", set()
    end, base, check = None, None, False
    for j in range(start,h):
        inst = code[j]
        need(len(inst.args) == 3)
        d,a,b = inst.args
        if inst.op == "bge":
            need(not indexed and (d,a) == (0,13) and end is None and not check)
            check = True
            cond = f"signed32 0 ≥ signed32 (read {prev} 13)"
            init += [f"have pos{j} : ¬ {cond} := by",
                     f"  rw [show read {prev} 13 = n+1 from hn, positive_signed ok.small, show signed32 0 = 0 from rfl]",
                     "  omega", f"let q{j} := @next{j} {prev}",
                     f"@step {j} q{j} branch {prev} no pos{j} {cond}"]
        elif inst.op == "addi":
            need((a,b)==(0,0) and d in (index,acc))
            clear.add(d)
            write(j,prev,init)
        elif inst.op == "add":
            need(not indexed and check and end is None and d in VOLATILE-{10,11,12,acc})
            need(13 in (a,b) and a+b-13 in (10,11))
            end, base = d, a+b-13
            key = "xy"[base-10]
            rhs = write(j,prev,init)
            init += [f"have ending : read q{j} {end} = mask {key}+(0+(n+1)) := by",
                     f"  change mask (mask ({rhs})) = _",
                     f"  rw [mask_mask, show read {prev} 13 = n+1 from hn, show read {prev} {base} = mask {key} from rfl, Nat.zero_add]",
                     f"  have small := ok.{key}lim",
                     "  rw [mask, Nat.mod_eq_of_lt (by omega)] <;> omega"]
        else:
            raise Mismatch
        prev = f"q{j}"
    need(acc in clear)
    if indexed:
        need(index in clear)
        inv = f"(hx : read seed 10 = x) (hy : read seed 11 = y) (hi : read seed {index} = i) (hn : read seed 13 = i+(n+1))"
        entry = "rfl rfl rfl (by rw [Nat.zero_add]; exact hn)"
    else:
        need(end is not None and {base,end} == set(code[k].args[:2]))
        inv = f"(hx : read seed 10 = x+i) (hy : read seed 11 = y+i) (hlmt : read seed {end} = {key}+(i+(n+1)))"
        entry = "rfl rfl ending"
    init += [f"exact scan n 0 {prev} s.memory s.events (mask x) (mask y) (mask z) 0",
             f"  rfl rfl rfl rfl rfl (by rw [Nat.zero_add]; exact ok) {entry}"]

    def subst(expr):
        # The loaded operands are local variables in the induction proof.
        return re.sub(r"\b[ab]\b",lambda m: "left" if m[0]=="a" else "right",expr)

    body, prev = [], "a"
    if indexed:
        cond = f"signed32 (read a {index}) < signed32 (read a 13)"
        body += [f"have take : {cond} := by",
                 f"  rw [show read a {index} = i from hi, show read a 13 = i+(n+1) from hn,",
                 "      positive_signed small, positive_signed (show i < 2^31 by omega)]",
                 "  omega",f"let startLoop := {{a with pc := @pc{first}}}",
                 f"@step {h} startLoop branch a yes take {cond}"]
        prev = "startLoop"

    live = {10,11,12,acc,index,end}
    if indexed:
        live.add(13)
    addresses = {} if indexed else {10:("x","hx"),11:("y","hy")}
    # Map register to (pretty expression, proof name, consumed operands).
    values = {acc:("v","hv",{"v"})}
    loaded, increments = [], {}
    for j in range(first,k):
        op = code[j].op
        need(len(code[j].args)==3)
        d,a,b = code[j].args
        if op == "add" and indexed and index in (a,b):
            r = a+b-index
            need(d in VOLATILE-live and r in (10,11) and not increments)
            name = "xy"[r-10]
            rhs = write(j,prev,body)
            body += [f"have p{j} : read q{j} {d} = {name}+i := by",
                     f"  change mask (mask ({rhs})) = _",
                     f"  rw [mask_mask, show read {prev} {r} = {name} from h{name}, show read {prev} {index} = i from hi]",
                     "  rw [mask,Nat.mod_eq_of_lt (by omega)] <;> omega"]
            addresses[d] = (name,f"p{j}")
            values.pop(d,None)
        elif op == "lb":
            need(d in VOLATILE-live and b == 0 and len(loaded)<2)
            name, fact = addresses[a]
            need(name == "xy"[len(loaded)])
            val, var = ("left","a") if not loaded else ("right","b")
            loaded.append(name)
            body += [f"let q{j} : State := ⟨{hex(L.pc[j]+L.widths[j])}, fun r => if r = {d} then {val} else {prev}.regs r, {prev}.memory, {prev}.events ++ [Event.load ({name}+i) 1], false, none⟩",
                     f"have ld{j} := fetch_ok {prev} ram ({name}+i) 1 hm (by unfold Fits; omega)",
                     f"@step {j} q{j} volatile {prev} {d} change loadResult {prev} (addr {prev} {a} 0) 1 (fun v => next (write {prev} {d} (unsigned (sext 8 v)))) = _; rw [addr_zero, show read {prev} {a} = {name}+i from {fact}]; unfold loadResult; rw [ld{j}]; rfl",
                     f"have val{j} : read q{j} {d} = {val} := by change mask {val} = _; unfold {val}; simp only [mask_mask]"]
            values[d] = (var,f"val{j}",{var})
            addresses.pop(d,None)
        elif op == "addi":
            need(d==a and b==1 and d not in increments)
            need(d == index if indexed else d in (10,11))
            name = "" if indexed else "xy"[d-10]
            if not indexed:
                need(name in loaded)
            new = "i+1" if indexed else f"{name}+(i+1)"
            write(j,prev,body)
            body += [f"have inc{j} : read q{j} {d} = {new} := by",
                     f"  change mask (mask (addImm (read seed {d}) 1)) = _",
                     f"  rw [mask_mask, h{name or 'i'}, add_one, mask_mask, mask, Nat.mod_eq_of_lt (by unfold modulus at *; omega)] <;> omega"]
            increments[d] = f"inc{j}"
            addresses.pop(d,None)
        elif op in ("add","mul","xor","or","and"):
            need(d in VOLATILE-live or d==acc)
            left, right = values[a], values[b]
            need(left[2].isdisjoint(right[2]))
            rhs = write(j,prev,body)
            term = alu(code[j],lambda r:f"({values[r][0]})")
            body += [f"have val{j} : read q{j} {d} = mask ({subst(term)}) := by",
                     f"  change mask (mask ({rhs})) = _",
                     f"  rw [mask_mask, show read {prev} {a} = {subst(left[0])} from {left[1]}, show read {prev} {b} = {subst(right[0])} from {right[1]}]"]
            values[d] = (f"mask ({term})", f"val{j}", left[2] | right[2])
            addresses.pop(d,None)
        else:
            raise Mismatch
        prev = f"q{j}"
    expr, fact, inputs = values[acc]
    need(inputs=={"v","a","b"} and set(increments)==({index} if indexed else {10,11}))
    body += [f"have value : read {prev} {acc} = nextValue := {fact}"]
    follow = []
    if indexed:
        jump = f"C.jumpTo {prev} {L.widths[k]}" if L.c else f"jump {prev}"
        cond = f"signed32 (read back {index}) < signed32 (read back 13)"
        follow += [f"let back := {{{prev} with pc := @pc{h}}}",
                   f"@step {k} back change {jump} 0 (unsigned (Int.ofNat {prev}.pc + ({code[k].args[1]}))) = _; rw [show {prev}.pc = @pc{k} from rfl]; rfl",
                   f"have idx : read back {index} = i+1 := {increments[index]}",
                   "have bound : read back 13 = i+(n+1) := hn"]
        end_test = "by rw [idx,bound]; exact Int.lt_irrefl _"
        branch, last = h, "back"
        recur = "hx hy idx (by rw [bound,Nat.add_right_comm i 1 (r+1)]; rfl)"
    else:
        key = "xy"[base-10]
        a,b,_ = code[k].args
        cond = f"read {prev} {a} ≠ read {prev} {b}"
        follow += [f"have cursor : read {prev} {base} = {key}+(i+1) := {increments[base]}",
                   f"have bound : read {prev} {end} = {key}+(i+(n+1)) := hlmt"]
        end_test = "by rw [cursor,bound]; exact not_not_intro rfl"
        branch, last = k, prev
        recur = f"{increments[10]} {increments[11]} (by rw [bound,Nat.add_right_comm i 1 (r+1)]; rfl)"
    follow += ["cases n with", "| zero =>",
               f"  have done : ¬ {cond} := {end_test}",
               f"  let t := @next{branch} {last}",
               f"  @step {branch} t branch {last} no done {cond}",
               f"  exact finish {last} ram events z nextValue hr hz value mem logs ok.out",
               "| succ r =>"]
    if not indexed:
        follow += [f"  have more : {cond} := by rw [cursor,bound]; exact {'Nat.ne_of_lt' if a==base else 'Nat.ne_of_gt'} (Nat.add_lt_add_left (Nat.add_lt_add_left (by omega) _) _)",
                   f"  let t := {{{prev} with pc := @pc{h}}}",
                   f"  @step {k} t branch {prev} yes more {cond}"]
    follow += [f"  exact ih r (by omega) (i+1) {last} events nextValue hr hz value mem logs",
               f"    (by rw [Nat.add_right_comm i 1 (r+1)]; exact ok) {recur}"]
    src = L.template("reduce")
    for field, lines in (("BODY",body), ("INIT",init), ("FOLLOW",follow), ("FINISH",finish)):
        src = src.replace("@"+field, indent("\n".join(lines),"    " if field in ("BODY","FOLLOW") else "  "))
    for name, value in dict(ACC=acc, EXPR=expr, HEAD=h, EXIT=exit_pc, LAST=prev, INV=inv).items():
        src = src.replace("@"+name,str(value))
    return L.expand(src)
