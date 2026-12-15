"""Propose a public-input domain. Lean must also exhibit an inhabitant."""

def with_inputs(code, name):
    # A single, deterministic nonzero ABI probe for all programs. It only witnesses
    # nonemptiness. The exported theorem quantifies over the actual input registers.
    end = f"end {name}\n"
    return code.removesuffix(end) + """
def entryConditions (r : Reg → Nat) (n : Nat) := layoutCheck.domain.needs r n

""" + WITNESS + """set_option maxRecDepth 32768 in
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

theorem transform_frame (v : Flow.Values) (h : entryConditions v.regs v.ram.length)
    (i : Nat) (sep : Flow.Layout.Outside (layoutCheck.writes (Flow.Layout.inputs v.regs v.ram.length)) i) :
    (transform v h).ram[i]? = v.ram[i]? :=
  layoutCheck.result_frame h.2 v (Flow.Layout.entry_inputs v h.1) i sep

""" + end


def field_candidates(report):
    """Propose only direct word fields at statically inferred ABI offsets."""
    loads = report["analysis_hints"]["memory_accesses"]
    return sorted({(int(a["base"][1:])+10, a["offset"]) for a in loads
                   if a["mode"] == "read" and a["width"] == 4
                   and a["base"] in {f"a{i}" for i in range(8)}})


def with_fields(code, name, fields):
    """Use the same ABI witness, with zero-filled RAM, for finite public words."""
    prefix, _ = code.rsplit(f"end {name}\n", 1)
    regs = "\n" + WITNESS
    reads = ", ".join(f"addImm (mask (r {reg})) ({off})" for reg, off in fields)
    return prefix.replace("import RV2Lean.Inputs", "import RV2Lean.Fields") + regs + f"""
def fieldAddresses (r : Reg → Nat) : List Nat := [{reads}]

def publicLayout (v : Flow.Values) := Flow.Layout.observe (fieldAddresses v.regs) v

def entryConditions (v : Flow.Values) := v.get 1 = 0 ∧ accepts (publicLayout v) = true

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem witness_ok :
    accepts (Flow.Layout.zeroFields (fieldAddresses witnessRegs) witnessRegs 1048576) = true := by
  decide +kernel

theorem domain_inhabited : ∃ v, entryConditions v :=
  Flow.Layout.observed_inhabited layoutCheck fieldAddresses witnessRegs 1048576 rfl witness_ok

def transform (v : Flow.Values) (h : entryConditions v) :=
  summary (publicLayout v) h.2 v (Flow.Layout.entry_observe _ v h.1)

theorem transform_correct (v : Flow.Values) (h : entryConditions v) :
    Total (machine image) (v.atPC image.entry)
      ((transform v h).get 10) (transform v h).ram (transform v h).log :=
  summary_correct (publicLayout v) h.2 v (Flow.Layout.entry_observe _ v h.1)

theorem transform_frame (v : Flow.Values) (h : entryConditions v)
    (i : Nat) (sep : Flow.Layout.Outside (layoutCheck.writes (publicLayout v)) i) :
    (transform v h).ram[i]? = v.ram[i]? :=
  layoutCheck.result_frame h.2 v (Flow.Layout.entry_observe _ v h.1) i sep

""" + f"end {name}\n"


WITNESS = """def witnessRegs (i : Reg) : Nat :=
  match i.val with
  | 2 => 1048576
  | 10 => 256 | 11 => 768 | 12 => 8 | 13 => 4
  | 14 => 2 | 15 => 1 | 16 => 3 | 17 => 5
  | _ => 0

"""
