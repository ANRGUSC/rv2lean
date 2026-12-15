import RV2Lean.Flow

/-! Compositional register invariants for successful fragments. No entry
    layout, loop bound, or successful abstract evaluation is assumed. -/
open Machine.RiscV
namespace RV2Lean.Flow

structure Effect (f : Fn) where
  stable : Reg → Bool
  keep : ∀ {v w b}, f v = some (w,b) → ∀ r, stable r = true → w.get r = v.get r

namespace Effect
variable {f g : Fn}

def leave : Effect Flow.leave where
  stable _ := true
  keep := by intro _ _ _ h; cases h; simp

def again : Effect Flow.again where
  stable _ := true
  keep := by intro _ _ _ h; cases h; simp

def target {a : Values → Nat} {q : Nat} : Effect (guardTarget a q) where
  stable _ := true
  keep := by
    intro v w b h
    unfold guardTarget at h
    split at h
    · exact leave.keep h
    · contradiction

private theorem untouched (v : Values) (x : Nat) (d r : Reg)
    (h : decide (r ≠ d ∨ r = 0) = true) : (v.set d x).get r = v.get r := by
  rcases of_decide_eq_true h with hd|hr
  · unfold Values.set
    split
    · rfl
    · simp [Values.get,hd]
  · simp [Values.get,hr]

def assign {d : Reg} {rhs : Values → Nat} : Effect (Flow.assign d rhs) where
  stable r := decide (r ≠ d ∨ r = 0)
  keep := by
    intro v w b h r hr
    cases h
    exact untouched v _ d r hr

def load {d : Reg} {n : Nat} {a : Values → Nat} {ext : Nat → Nat} :
    Effect (Flow.load d n a ext) where
  stable r := decide (r ≠ d ∨ r = 0)
  keep := by
    intro v w b h r hr
    unfold Flow.load at h
    dsimp only at h
    split at h
    · cases h
      exact untouched v (ext (Stride.fetch v.ram (a v) n)) d r hr
    · contradiction

def store {n : Nat} {a x : Values → Nat} : Effect (Flow.store n a x) where
  stable _ := true
  keep := by
    intro v w b h r _
    unfold Flow.store at h
    dsimp only at h
    split at h
    · cases h
      rfl
    · contradiction

def fork {p : Values → Prop} [∀ v, Decidable (p v)]
    (x : Effect f) (y : Effect g) : Effect (Flow.fork p f g) where
  stable r := x.stable r && y.stable r
  keep := by
    intro v w b h r hr
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hr
    unfold Flow.fork at h
    split at h
    · exact x.keep h r hx
    · exact y.keep h r hy

def seq (x : Effect f) (y : Effect g) : Effect (Flow.seq f g) where
  stable r := x.stable r && y.stable r
  keep := by
    intro v w b h r hr
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hr
    unfold Flow.seq at h
    cases e : f v with
    | none => simp [e] at h
    | some u =>
      rcases u with ⟨u,_|_⟩
      · rw [e] at h
        exact (y.keep (v := u) (w := w) (b := b) h r hy).trans (x.keep e r hx)
      · simp [e] at h

def loop {rank : Values → Nat} (body : Effect f) : Effect (Flow.loop rank f) where
  stable := body.stable
  keep := by
    intro v w b
    induction v using (measure rank).wf.induction with
    | h v ih =>
      intro h r hr
      rw [Flow.loop] at h
      split at h
      · contradiction
      next u e =>
        cases h
        exact body.keep e r hr
      next u e =>
        split at h
        next lt => exact (ih u lt h r hr).trans (body.keep e r hr)
        · contradiction

end Effect
end RV2Lean.Flow
