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
