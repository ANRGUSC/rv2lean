"""Symbolically execute straight-line read-only code with explicit read premises."""
from textwrap import indent


def readonly(layout, start, alu, lit, loads):
    ops = layout.code
    if (not any(i.op in loads for i in ops) or len(ops)>32 or ops[-1].op != "jalr"):
        return ""
    params = "x y z u v w p q"
    env = {0:"0", **{i:f"(mask {n})" for i,n in enumerate(params.split(),10)}}
    names = dict(env)
    values, premises, proof, lets = [], [], [], []
    trace = "s.events"
    prefix = "C." if layout.c else ""
    for i in range(start,len(ops)-1):
        ins = ops[i]
        rd = ins.args[0]
        if rd not in (5,6,7,*range(10,18),28,29,30,31):
            return ""
        a,b = f"s{i}",f"s{i+1}"
        evidence = "rfl"
        if ins.op in loads:
            _,r,delta = ins.args
            if r not in env: return ""
            index = len(values)
            name = f"v{index}"
            values.append(name)
            size = loads[ins.op]
            disp = lit(delta)
            address = f"(addImm {env[r]} {disp})"
            premises.append(f"(h{index} : loadLE s {address} {size} = some {name})")
            signed = {"lb":8, "lh":16}.get(ins.op)
            val = lambda z: f"(unsigned (sext {signed} {z}))" if signed else z
            expr = printed = val(name)
            term = f"loadResult {a} (addr {a} {r} {disp}) {size} (fun v => next (write {a} {rd} {val('v')}))"
            if layout.c:
                term = f"C.data {layout.widths[i]} {a} ({term})"
            evidence = (f"change {term} = _; unfold loadResult; rw [show loadLE {a} "
                        f"(addr {a} {r} {disp}) {size} = some {name} from h{index}]; rfl")
            trace += f" ++ [Event.load {address} {size}]"
            state = f"{{{layout.fall(i)} (write {a} {rd} {expr}) with events := {trace}}}"
        else:
            if ins.op in ("jal","jalr","sub","div","rem") or ins.op.startswith("b"):
                return ""
            try:
                expr = alu(ins,env.__getitem__,layout.pc[i])
                printed = alu(ins,names.__getitem__,layout.pc[i])
            except (KeyError,ValueError):
                return ""
            state = f"{layout.fall(i)} (write {a} {rd} ({expr}))"
        if len(expr)>4096: return ""
        proof.extend([f"let {b} := {state}",layout.step(i,b,evidence)])
        env[rd] = f"(mask (mask ({expr})))"
        names[rd] = f"r{i}"
        lets.append(f"let r{i} := mask (mask ({printed}))")
    if not values: return ""
    last = len(ops)-1
    end = f"s{last}"
    width = f" {layout.widths[last]}" if layout.c else ""
    proof += [f"let done := {{{end} with pc := 0}}",
              layout.step(last,"done",f"exact {prefix}ret_zero {end}{width} rfl"),
              "exact ⟨0, rfl⟩"]
    result = indent("\n".join(lets+[names[10]]),"  ")
    proof = indent("\n".join(proof),"  ")
    args = " ".join([params]+values)
    conds = "\n    ".join(premises)
    return f"""set_option linter.unusedVariables false in
def readOnly ({args} : Nat) : Nat :=
{result}

/-- Every read is an explicit memory premise. The theorem fixes the entire load trace. -/
theorem read_correct ({args} : Nat) (s : State)
    {conds} :
    Total ({prefix}machine image) (enter8 image.entry {params} s) (readOnly {args})
      s.memory ({trace}) := by
  rw [{prefix}specialize checked]
  let s{start} := enter8 image.entry {params} s
{proof}

"""
