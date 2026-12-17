"""Propose a public-input domain. Lean must also exhibit an inhabitant."""

def with_inputs(code, name, *, shared_frame=False):
    # A single, deterministic nonzero ABI probe for all programs. It only witnesses
    # nonemptiness. The exported theorem quantifies over the actual input registers.
    frame = ("layoutCheck.domain_frame v h i sep" if shared_frame else
             "layoutCheck.result_frame h.2 v (Flow.Layout.entry_inputs v h.1) i sep")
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
  """ + frame + """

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

""" + FIELD_RESULT + f"end {name}\n"


FIELD_RESULT = """def transform (v : Flow.Values) (h : entryConditions v) :=
  summary (publicLayout v) h.2 v (Flow.Layout.entry_observe _ v h.1)

theorem transform_correct (v : Flow.Values) (h : entryConditions v) :
    Total (machine image) (v.atPC image.entry)
      ((transform v h).get 10) (transform v h).ram (transform v h).log :=
  summary_correct (publicLayout v) h.2 v (Flow.Layout.entry_observe _ v h.1)

theorem transform_frame (v : Flow.Values) (h : entryConditions v)
    (i : Nat) (sep : Flow.Layout.Outside (layoutCheck.writes (publicLayout v)) i) :
    (transform v h).ram[i]? = v.ram[i]? :=
  layoutCheck.result_frame h.2 v (Flow.Layout.entry_observe _ v h.1) i sep

"""


WITNESS = """def witnessRegs (i : Reg) : Nat :=
  match i.val with
  | 2 => 1048576
  | 10 => 256 | 11 => 768 | 12 => 8 | 13 => 4
  | 14 => 2 | 15 => 1 | 16 => 3 | 17 => 5
  | _ => 0

"""

def explored(code, name, plan, *, shared_frame=False):
    """Propose a nonempty domain over the actual registers and descriptor reads."""
    sp = plan.get("sp",1048576)
    regs = (f"def witnessRegs (i : Reg) : Nat :=\n  match i.val with\n  | 2 => {sp}\n" +
            "".join(f"  | {10+i} => {v}\n" for i,v in enumerate(plan["args"])) + "  | _ => 0\n\n")
    if not plan["fields"]:
        return with_inputs(code,name,shared_frame=shared_frame).replace(WITNESS,regs)
    fields = ", ".join(plan["fields"])
    r = "r" if "(r " in fields else "_r"
    word = "readWord" if "readWord " in fields else "_readWord"
    end = f"end {name}\n"
    return code.removesuffix(end) + regs + f"""
def fieldAddresses : Flow.Layout.Descriptors := fun {r} {word} => [{fields}]
def publicLayout (v : Flow.Values) := Flow.Layout.observed fieldAddresses v
def entryConditions (v : Flow.Values) := v.get 1 = 0 ∧ accepts (publicLayout v) = true
def witnessMemory : Flow.Layout.Pattern := ⟨{plan['fill']}, {plan['patches']}⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem witness_ok :
    accepts (witnessMemory.layout fieldAddresses witnessRegs 1048576) = true := by
  decide +kernel

theorem domain_inhabited : ∃ v, entryConditions v :=
  witnessMemory.inhabited layoutCheck fieldAddresses witnessRegs 1048576 rfl witness_ok

""" + FIELD_RESULT.replace("entry_observe _", "entry_observed fieldAddresses") + end


def windowed(code, name, plan):
    """Use address intervals and little-endian literal runs for dense data.

    Only a witness is packed. On real inputs the theorem observes precisely
    the listed public windows, including the gaps between adjacent samples.
    """
    addresses = sorted({int(x,0) for x in plan['fields']})
    spans = []
    for p in addresses:
        if spans and p <= sum(spans[-1])+32:
            start = spans[-1][0]
            spans[-1] = start,p-start+1
        else:
            spans.append((p,1))
    # Coalesce initialized bytes into bounded-size Nat literals. Every
    # omitted byte is zero, including the unobserved parts of this witness.
    literals = {}
    for p,b in plan['patches']:
        if b:
            start = p-p%256
            literals[start] = literals.get(start,0) | (b << (8*(p-start)))
    chunks = ''.join(f'  if {p} ≤ i ∧ i < {p+256} then ({x:#x} >>> ((i-{p})*8)) else\n'
                     for p,x in sorted(literals.items()))
    end = f'end {name}\n'
    regs = explored(end,name,plan).split('def fieldAddresses')[0]
    return 'import RV2Lean.Windows\n'+code.removesuffix(end)+regs+f"""
def windows : Flow.Layout.Windows := {spans}
def fieldAddresses : Flow.Layout.Descriptors := fun _ _ => windows.starts
def publicLayout (v : Flow.Values) := Flow.Layout.observed fieldAddresses v
def entryConditions (v : Flow.Values) := v.get 1 = 0 ∧ accepts (publicLayout v) = true
def seedByte ({'i' if chunks else '_i'} : Nat) : Nat :=
{chunks}  0
def witnessByte (i : Nat) : Byte := ⟨seedByte i % 256,Nat.mod_lt _ (by decide)⟩

theorem witness_ok : layoutCheck.windowCheck
    (windows.store witnessRegs 1048576 (Flow.Layout.sample witnessByte 1048576)) = true := by
  decide +kernel

theorem domain_inhabited : ∃ v, entryConditions v :=
  windows.inhabited layoutCheck witnessByte witnessRegs 1048576 rfl witness_ok

""" + FIELD_RESULT.replace("entry_observe _", "entry_observed fieldAddresses") + end
