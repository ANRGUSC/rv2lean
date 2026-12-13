"""Optional expression extraction with proof by path splitting and step composition."""


def indent(s):
    return "  " + s.replace("\n", "\n  ")


def scalar_layer(program, start, base, alu, cond, lit, branches):
    if start == 0 and len(program) == 5:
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
    supported = {"add", "sub", "mul", "and", "or", "xor", "andi", "ori", "xori",
                 "addi", "slli", "srli", "srai", "sltu", "slt", "jalr"} | branches.keys()
    if any(i.op not in supported for i in program):
        return ""
    if any(i.op in branches and i.args[-1] <= 0 for i in program):
        return ""
    if sum(i.op in branches for i in program) > 4 or len(program) > 32:
        return ""
    initial = {0: "0", 10: "(mask x)", 11: "(mask y)", 12: "(mask z)"}
    fuel = len(program)-start

    def visit(pc, env, names, depth, clean):
        ins = program[pc]
        op, args = ins.op, ins.args
        s, t = f"s{depth}", f"s{depth+1}"
        addr = base + pc*4

        def step(value, evidence="rfl"):
            return (f"let {t} : State := {value}\n"
                    f"rw [advance 0x{addr:x} {pc} {t} rfl rfl (by decide) (by rfl) (by {evidence})]")

        if op == "jalr":
            return names[10], step(f"{{{s} with pc := 0}}", f"exact ret_zero {s} rfl") + "\nrfl"
        if op in branches:
            c, test = cond(ins, names.__getitem__), cond(ins, env.__getitem__)
            dest = addr+args[2]
            left, lp = visit(pc+args[2]//4, env, names, depth+1, clean)
            right, rp = visit(pc+1, env, names, depth+1, clean)
            hyp = f"h{depth}"
            pr = [f"by_cases {hyp} : {test}"]
            for branch, proof, lemma in [(f"{{{s} with pc := 0x{dest:x}}}", lp, "ite_eq_left"),
                                         (f"next {s}", rp, "ite_eq_right")]:
                edge = f"if {test} then branchOrTrap {s} {lit(args[2])} else next {s}"
                take = f", taken {s} {addr} {lit(args[2])} {dest} rfl rfl rfl" if lemma == "ite_eq_left" else ""
                evidence = f"change some ({edge}) = _; rw [{lemma} {hyp}{take}]"
                pr += [f"· rw [{lemma} {hyp}]", indent(step(branch, evidence)), indent(proof)]
            return f"if {c} then\n{indent(left)}\nelse\n{indent(right)}", "\n".join(pr)
        rd = args[0]
        if rd not in (5, 6, 7, *range(10, 18), 28, 29, 30, 31):
            raise KeyError(rd)
        expr = alu(ins, env.__getitem__)
        printed = alu(ins, names.__getitem__)
        evidence = "rfl"
        if op == "sub":
            a, b = args[1:]
            expr = f"modulus + {env[a]} - {env[b]}"
            printed = f"modulus + {names[a]} - {names[b]}"
            evidence = f"exact sub_step {s} {rd} {env[a]} {env[b]}"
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
        transition = step(f"next (write {s} {rd} ({expr}))", evidence)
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
    return f'''/- Pure expression recovered by symbolic substitution of register assignments. -/
set_option linter.unusedVariables false in
def scalar (x y z : Nat) : Nat :=
{indent(definition)}

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
{indent(indent(raw))}) := by
    simp only [{rules}]
  rw [expansion]
  apply spec_of_observe (n := {fuel})
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
{indent(proof)}

'''
