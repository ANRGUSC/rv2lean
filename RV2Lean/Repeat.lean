import RV2Lean.Counted

/-! A ranked loop whose exits need no common continuation.

    `Flow.loop` ends at one place. Here the body receives the loop itself as a
    function to call at its head, so every exit can carry on in its own way,
    for example with a return or with the next pass of a surrounding loop.
    Each repeat still needs a smaller rank, with no bound from the client. -/

open Machine.RiscV
namespace RV2Lean.Flow

/-- Another pass, allowed only from a state with rank below `n`. -/
def below (rank : Values → Nat) (body : Fn → Fn) (n : Nat) : Fn := fun v =>
  if _ : rank v < n then body (below rank body (rank v)) v else none
termination_by n

def cycle (rank : Values → Nat) (body : Fn → Fn) : Fn := fun v =>
  body (below rank body (rank v)) v

theorem Sound.below {tick : Action} {p q back : Nat} {rank : Values → Nat} {body : Fn → Fn}
    (step : ∀ k, Sound tick p q back k → Sound tick p q back (body k)) (n : Nat) :
    Sound tick p q back (Flow.below rank body n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v w b h
    rw [Flow.below] at h
    split at h
    next lt => exact step _ (ih _ lt) v w b h
    · contradiction

theorem Sound.cycle {tick : Action} {p q back : Nat} {rank : Values → Nat} {body : Fn → Fn}
    (step : ∀ k, Sound tick p q back k → Sound tick p q back (body k)) :
    Sound tick p q back (Flow.cycle rank body) :=
  fun v w b h => step _ (Sound.below step _) v w b h

namespace Layout.Cert

def below (a b : Reg) (rank : Nat → Nat → Nat) {body : Fn → Fn}
    (step : ∀ k, Cert k → Cert (body k)) (n : Nat) :
    Cert (Flow.below (fun v => rank (v.get a) (v.get b)) body n) := {
  check := fun t => match measureAt a b rank t with
    | some m => if _ : m < n then (step _ (below a b rank step m)).check t else none
    | none => none
  safe := by
    intro base s v t flag h e
    split at e
    next m eq =>
      split at e
      next lt =>
        have known := measure_ok h a b rank m eq
        obtain ⟨w,run,hw⟩ := (step _ (below a b rank step m)).safe h e
        refine ⟨w,?_,hw⟩
        rw [Flow.below]
        simp only [known,dite_eq_left lt]
        exact run
      · contradiction
    · contradiction }
termination_by n

def cycle (a b : Reg) (rank : Nat → Nat → Nat) {body : Fn → Fn}
    (step : ∀ k, Cert k → Cert (body k)) :
    Cert (Flow.cycle (fun v => rank (v.get a) (v.get b)) body) where
  check s := match measureAt a b rank s with
    | some m => (step _ (below a b rank step m)).check s
    | none => none
  safe := by
    intro base s v t flag h e
    split at e
    next m eq =>
      have known := measure_ok h a b rank m eq
      obtain ⟨w,run,hw⟩ := (step _ (below a b rank step m)).safe h e
      refine ⟨w,?_,hw⟩
      simp only [Flow.cycle,known]
      exact run
    · contradiction

end Layout.Cert
end RV2Lean.Flow
