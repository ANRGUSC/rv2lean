"""Propose a public-input domain. Lean must also exhibit an inhabitant."""

def with_inputs(code, name):
    # A single, deterministic nonzero ABI probe for all programs. It only witnesses
    # nonemptiness. The exported theorem quantifies over the actual input registers.
    end = f"end {name}\n"
    code = code.replace("import RV2Lean.Layout", "import RV2Lean.Inputs")
    return code.removesuffix(end) + """
def entryConditions (r : Reg → Nat) (n : Nat) := layoutCheck.domain.needs r n

def witnessRegs (i : Reg) : Nat :=
  match i.val with
  | 2 => 1048576
  | 10 => 256 | 11 => 768 | 12 => 8 | 13 => 4
  | 14 => 2 | 15 => 1 | 16 => 3 | 17 => 5
  | _ => 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem witness_ok : accepts (Flow.Layout.inputs witnessRegs 1048576) = true := by
  decide +kernel

theorem domain_inhabited : ∃ v : Flow.Values, entryConditions v.regs v.ram.length :=
  Flow.Layout.inhabited layoutCheck witnessRegs 1048576 ⟨rfl, witness_ok⟩

def transform (v : Flow.Values) (h : entryConditions v.regs v.ram.length) :=
  layoutCheck.domain.result v h

theorem transform_correct (v : Flow.Values) (h : entryConditions v.regs v.ram.length) :
    Total (machine image) (v.atPC image.entry)
      ((transform v h).get 10) (transform v h).ram (transform v h).log :=
  Flow.Domain.total layoutCheck.domain structured_sound v h

""" + end
