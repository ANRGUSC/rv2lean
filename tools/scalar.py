"""Optional expression extraction with proof by path splitting and step composition."""


def indent(s):
    return "  " + s.replace("\n", "\n  ")


def scalar_layer(program, start, base, alu, cond, lit, branches, offsets=None, widths=None):
    from structured import Layout
    from calls import compose
    from early import early
    from stride import recover as strided
    from reduction import recover as reduction
    layout = Layout(base, program, offsets, widths, start)
    if summary := reduction(layout,start,alu) or strided(layout,start,alu) or layout.array(start) or layout.nested(start) or early(layout,start,alu) or compose(layout, start, alu):
        return summary
    if layout.graph.calls:
        return ""
    from readonly import readonly
    if summary := readonly(layout, start, alu, lit, {"lb":1,"lbu":1,"lh":2,"lhu":2,"lw":4}):
        return summary
    mixed = offsets is not None
    if not mixed and start == 0 and len(program) == 5:
        shape = [(i.op, i.args) for i in program]
        if (shape[:2] == [("beq", (11, 0, 16)), ("addi", (11, 11, -1))]
                and shape[3:] == [("bne", (11, 0, -8)), ("jalr", (0, 1, 0))]
                and shape[2][0] in {"mul", "add", "xor", "sub", "or", "and"}
                and shape[2][1] == (10, 10, 10)):
            expr = alu(program[2], lambda _: "v")
            return f"""def update (v : Nat) : Nat := {expr}

def scalar (x y _z : Nat) := repeatWord update (mask x) (mask y)

theorem scalar_correct (x y z : Nat) (s : State) :
    Correct image (enter image.entry x y z s) (scalar x y z) :=
  counted_correct (f := update) checked (by decide +kernel) rfl x y z s

"""
    supported = {"div", "rem", "mulh", "mulhsu", "lui", "auipc", "add", "sub", "mul", "and", "or", "xor", "andi", "ori", "xori",
                 "addi", "slli", "srli", "srai", "sltu", "slt", "slti", "sltiu", "sll", "srl", "sra", "divu", "remu", "mulhu", "jal", "jalr"} | branches.keys()
    if summary := layout.countdown(start, alu, supported - branches.keys() - {"jal", "jalr","lui","auipc","div","rem"}):
        return summary
    if any(i.op not in supported for i in program):
        return ""
    if any(i.op == "jal" and i.args[0] != 0 for i in program):
        return ""
    budget = layout.graph.path_budget(branches)
    if budget is None:
        return ""
    args8 = "x y z u v w p q"
    initial = {0:"0", **{i:f"(mask {a})" for i,a in enumerate(args8.split(),10)}}
    fuel = max(len(program)-start, budget[0])

    def visit(pc, env, names, depth, clean):
        ins = program[pc]
        op, args = ins.op, ins.args
        s, t = f"s{depth}", f"s{depth+1}"
        addr = base + (offsets[pc] if mixed else pc*4)
        width = widths[pc] if mixed else 4
        fall = f"C.fall {width}" if mixed else "next"
        def target(d):
            return offsets.index(addr-base+d) if mixed else pc+d//4

        def step(value, evidence="rfl"):
            if mixed:
                return (f"let {t} : State := {value}\n"
                        f"rw [C.advance 0x{addr:x} {t} rfl rfl (by decide) (by {evidence}) (by decide)]")
            return (f"let {t} : State := {value}\n"
                    f"rw [advance 0x{addr:x} {pc} {t} rfl rfl (by decide) (by rfl) (by {evidence})]")

        if op == "jalr":
            ret = f"exact C.ret_zero {s} {width} rfl" if mixed else f"exact ret_zero {s} rfl"
            return names[10], step(f"{{{s} with pc := 0}}", ret) + "\nrfl"
        if op == "jal":
            out, proof = visit(target(args[-1]), env, names, depth+1, clean)
            jump = f"C.jumpTo {s} {width}" if mixed else f"jump {s}"
            evidence = (f"change {jump} 0 (unsigned (Int.ofNat {s}.pc + {lit(args[-1])})) = _; "
                        f"rw [show {s}.pc = {addr} from rfl]; rfl")
            return out, step(f"{{{s} with pc := 0x{addr+args[-1]:x}}}", evidence) + "\n" + proof
        if op in branches:
            c, test = cond(ins, names.__getitem__), cond(ins, env.__getitem__)
            dest = addr+args[2]
            left, lp = visit(target(args[2]), env, names, depth+1, clean)
            right, rp = visit(pc+1, env, names, depth+1, clean)
            hyp = f"h{depth}"
            pr = [f"by_cases {hyp} : {test}"]
            for branch, proof, lemma in [(f"{{{s} with pc := 0x{dest:x}}}", lp, "ite_eq_left"),
                                         (f"{fall} {s}", rp, "ite_eq_right")]:
                edge = f"if {test} then branchOrTrap {s} {lit(args[2])} else next {s}"
                take = f", taken {s} {addr} {lit(args[2])} {dest} rfl rfl rfl" if lemma == "ite_eq_left" else ""
                if mixed:
                    edge = f"if {test} then branch {s} {lit(args[2])} else {fall} {s}"
                    take = f", C.taken {s} {addr} {lit(args[2])} {dest} rfl rfl" if lemma == "ite_eq_left" else ""
                evidence = f"change some ({edge}) = _; rw [{lemma} {hyp}{take}]"
                pr += [f"· rw [{lemma} {hyp}]", indent(step(branch, evidence)), indent(proof)]
            return f"if {c} then\n{indent(left)}\nelse\n{indent(right)}", "\n".join(pr)
        rd = args[0]
        if rd not in (5, 6, 7, *range(10, 18), 28, 29, 30, 31):
            raise KeyError(rd)
        expr = alu(ins, env.__getitem__, addr)
        printed = alu(ins, names.__getitem__, addr)
        evidence = "rfl"
        if op in ("div","rem"):
            term = f"selectReg {s} {rd} ({env[args[2]]} = 0) _ _"
            evidence = f"exact congrArg (C.data {width} {s}) ({term})" if mixed else f"exact {term}"
        if (op == "mulhu" and not mixed and
                not any(f"(mask {arg})" in env[args[2]] for arg in args8.split())):
            # Nat.mul recurses on the right. Keep a large materialized
            # multiplier on the left of a symbolic input in the proof.
            a, b = args[1:]
            expr = f"({env[b]} * {env[a]}) / 2^32"
            printed = f"({names[b]} * {names[a]}) / 2^32"
            evidence = (f"exact congrArg (fun z => setReg {s} {rd} (z / 2^32)) "
                        f"(Nat.mul_comm {env[a]} {env[b]})")
        if op == "sub":
            a, b = args[1:]
            expr = f"modulus + {env[a]} - {env[b]}"
            printed = f"modulus + {names[a]} - {names[b]}"
            evidence = f"exact sub_step {s} {rd} {env[a]} {env[b]}"
            if mixed:
                evidence = f"exact congrArg (C.data {width} {s}) (sub_step {s} {rd} {env[a]} {env[b]})"
        alias = f"a{rd-10}" if 10 <= rd <= 17 else f"r{rd}"
        # A copy can retain the old value when its source is overwritten.
        if any(r != rd and n == alias for r, n in names.items()):
            alias += f"_{depth}"
        value = f"(mask (mask ({expr})))"
        if len(value) > 4096:
            raise KeyError("expression expansion limit")
        copy = clean and op == "addi" and args[2] == 0 and args[1] != 0
        name = names[args[1]] if copy else alias
        out, proof = visit(pc+1, {**env, rd: value}, {**names, rd: name}, depth+1, clean)
        transition = step(f"{fall} (write {s} {rd} ({expr}))", evidence)
        if copy:
            return out, ""
        rhs = f"mask ({printed})" if clean else f"mask (mask ({printed}))"
        return f"let {alias} := {rhs}\n{out}", transition+"\n"+proof

    try:
        definition, _ = visit(start, initial, initial, 0, True)
        raw, proof = visit(start, initial, initial, 0, False)
    except KeyError:
        return ""
    rules = "scalar" + (", mask_mask" if "mask (mask (" in raw else "") + (", move" if any(i.op=="addi" and i.args[2]==0 and i.args[1]!=0 for i in program) else "")
    arity8 = any(f"(mask {arg})" in raw for arg in args8.split()[3:])
    params, enter = (args8,"enter8") if arity8 else ("x y z","enter")
    contract = "C.Correct" if mixed else "Correct"
    begin = f"refine ⟨{fuel}, ?_⟩" if mixed else f"apply spec_of_observe (n := {fuel})"
    return f'''/- Pure expression recovered by symbolic substitution of register assignments. -/
set_option linter.unusedVariables false in
def scalar ({params} : Nat) : Nat :=
{indent(definition)}

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct ({params} : Nat) (s : State) :
    {contract} image ({enter} image.entry {params} s) (scalar {params}) := by
  have expansion : scalar {params} = (
{indent(indent(raw))}) := by
    simp only [{rules}]
  rw [expansion]
  {begin}
  rw [correspondence]
  unfold lifted
  let s0 := {enter} image.entry {params} s
{indent(proof)}

'''
