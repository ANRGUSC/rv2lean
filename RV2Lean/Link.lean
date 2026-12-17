import RV2Lean.Indexed

/-! Compose a sparse caller and separately proved contiguous helpers inside
one ordinary RV32IM image. All component fetches, including failing steps,
must agree with the same binary. -/
open Machine.RiscV
namespace RV2Lean

def fetchAt (rom : Image) (pc : Nat) : Option Cell :=
  (index rom.base pc).bind fun i => rom.text[i]?

theorem machine_at (rom : Image) (s : State) :
    machine rom s = (fetchAt rom s.pc).bind (fun b => (decode (word b)).bind (fun op => exec op s)) := by
  unfold machine fetchAt
  cases index rom.base s.pc <;> rfl

namespace Flow

def checkComponent (part whole : Image) : Bool :=
  decide (part.base % 4 = 0) && (List.range part.text.length).all (fun i =>
    decide (fetchAt whole (part.base + 4*i) = part.text[i]?))

def Component.loaded (part whole : Image) (ok : checkComponent part whole = true) : Component part where
  tick := machine whole
  inside := by
    intro pc v found bound
    obtain ⟨align,matchAll⟩ := Bool.and_eq_true_iff.mp ok
    have aligned := of_decide_eq_true align
    have eq : part.base + 4*((pc-part.base)/4) = pc := by
      unfold index at found
      split at found <;> first | omega | contradiction
    have same := of_decide_eq_true (List.all_eq_true.mp matchAll _ (List.mem_range.mpr bound))
    rw [eq] at same
    rw [machine_at,machine_at]
    have both : fetchAt whole pc = fetchAt part pc := by
      unfold fetchAt at *
      rw [found]
      exact same
    simp only [Values.atPC,both]

def Callback.loaded (part whole : Image) (ok : checkComponent part whole = true)
    (aligned : part.entry % 4 = 0)
    (contract : ∀ env : Component part, Contract env.tick part.entry) : Callback (machine whole) :=
  ⟨part.entry,aligned,contract (.loaded part whole ok)⟩

end Flow

def Sparse.Linked.loaded (code : Sparse.Code) (whole : Image)
    (ok : Sparse.checkLoad code whole = true)
    (resolve : Nat → Flow.Callback (RV2Lean.machine whole)) : Sparse.Linked code where
  tick := RV2Lean.machine whole
  callback := resolve
  inside := by
    intro pc v mem
    have same : fetchAt whole pc = Sparse.fetch code pc :=
      of_decide_eq_true (List.all_eq_true.mp ok pc mem)
    rw [machine_at]
    simp only [Sparse.machine,Flow.Values.atPC,same]
    rfl

end RV2Lean

namespace RV2Lean.Sparse

/-- Install a separately compiled component without patching any caller bytes.
    The second argument may be a sparse selection or an entire ROM. -/
def overlay (part : Image) (rest : Action) (s : State) : Option State :=
  if part.base ≤ s.pc ∧ s.pc < part.base + 4*part.text.length then
    RV2Lean.machine part s
  else rest s

def disjoint (code : Code) (part : Image) : Bool :=
  code.locations.all fun pc => decide (pc < part.base ∨ part.base + 4*part.text.length ≤ pc)

def provider (part : Image) (rest : Action) : Flow.Component part where
  tick := overlay part rest
  inside := by
    intro pc v h lim
    have span : part.base ≤ pc ∧ pc < part.base + 4*part.text.length := by
      unfold index at h
      split at h <;> first | omega | contradiction
    exact ite_eq_left span

/-- Multiple sites can share this callback. A distinct callback per site
    can also be supplied via Linked.callback. Every transfer is still guarded
    by its effective target and every contract runs on the same machine. -/
def Linked.attach (code : Code) (part : Image)
    (sep : disjoint code part = true) (aligned : part.entry % 4 = 0)
    (contract : ∀ env : Flow.Component part, Flow.Contract env.tick part.entry) :
    Linked code where
  tick := overlay part (machine code)
  inside := by
    intro pc v mem
    have out := of_decide_eq_true (List.all_eq_true.mp sep pc mem)
    exact ite_eq_right (show ¬(part.base ≤ pc ∧ pc < part.base + 4*part.text.length) by omega)
  callback _ := ⟨part.entry,aligned,contract (provider part (machine code))⟩

/-- The caller can be replaced by any full image containing its selected
    bytes. This permits extra code, including code on rejected paths. -/
theorem Loaded.overlay_total {code : Code} {rom part : Image} (h : Loaded code rom)
    {s v m log} (run : Total (overlay part (machine code)) s v m log) :
    Total (overlay part (RV2Lean.machine rom)) s v m log := by
  refine total_of_steps ?_ run
  intro st t step
  unfold overlay at *
  split at step <;> rename_i guard
  · exact (ite_eq_left guard).trans step
  · exact (ite_eq_right guard).trans (h.step step)

end RV2Lean.Sparse

namespace RV2Lean.Sparse

/-- Resolve several independently verified functions inside one provider ELF.
    The caller sees one common overlay. Each function must lie entirely inside
    it and match its bytes at their original addresses. -/
def subprovider (part bank : Image) (rest : Action)
    (same : Flow.checkComponent part bank = true)
    (start : bank.base ≤ part.base)
    (stop : part.base + 4*part.text.length ≤ bank.base + 4*bank.text.length) :
    Flow.Component part where
  tick := overlay bank rest
  inside := by
    intro pc v found lim
    have bounds : bank.base ≤ pc ∧ pc < bank.base + 4*bank.text.length := by
      unfold index at found
      split at found <;> first | omega | contradiction
    exact (ite_eq_left bounds).trans ((Flow.Component.loaded part bank same).inside pc v found lim)

def Linked.attachMany (code : Code) (bank : Image) (sep : disjoint code bank = true)
    (resolve : Nat → Flow.Callback (overlay bank (machine code))) : Linked code where
  tick := overlay bank (machine code)
  inside := by
    intro pc v mem
    have out := of_decide_eq_true (List.all_eq_true.mp sep pc mem)
    exact ite_eq_right (show ¬(bank.base ≤ pc ∧ pc < bank.base + 4*bank.text.length) by omega)
  callback := resolve

end RV2Lean.Sparse
