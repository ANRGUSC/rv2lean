import RV2Lean.Counted

/-! Two extensions of the ranked loop for the guided stage.

    `Flow.loop` ends at one place. In `Flow.cycle` the body receives the loop
    itself as a function to call at its head, so every exit can carry on in its
    own way, for example with a return or with the next pass of an outer loop.

    A measure can also read memory. `Flow.chain` counts the nodes left in a
    linked list, whatever the order of their addresses. Each repeat still needs
    a smaller measure, and an endless or longer list has none. -/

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

/-- Nodes from `p` to the null link, reading each link at offset `off`. -/
def chase (read : Nat → Option Nat) (off : Int) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, p => if p = 0 then some 0 else
      match read (addImm p off) with
      | some q => (chase read off n q).map (· + 1)
      | none => none

/-- The length of a list of at most 4,095 nodes, and zero without one. -/
def chain (r : Reg) (off : Int) (v : Values) : Nat :=
  (chase (fun p => some (mask (Stride.fetch v.ram p 4))) off 4096 (v.get r)).getD 0

theorem chase_mono {f g : Nat → Option Nat} (h : ∀ p x, f p = some x → g p = some x)
    {off : Int} {n p k : Nat} (run : chase f off n p = some k) : chase g off n p = some k := by
  induction n generalizing p k with
  | zero => contradiction
  | succ n ih =>
    unfold chase at run ⊢
    split at run
    next z => simpa [z] using run
    next z =>
      rw [ite_eq_right z]
      split at run
      next q eq =>
        rw [h _ _ eq]
        obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp run
        simp [ih hj]
      · contradiction

namespace Layout

/-- A measure of concrete states that the checker can evaluate on known data. -/
structure Measure where
  rank : Values → Nat
  value : Store → Option Nat
  sound : ∀ {base s v n}, Matches base s v → value s = some n → rank v = n

namespace Measure

def regs (a b : Reg) (rank : Nat → Nat → Nat) : Measure :=
  ⟨fun v => rank (v.get a) (v.get b), Cert.measureAt a b rank, fun h => Cert.measure_ok h a b rank _⟩

/-- Links must be known words below the end of the address space. -/
def link (s : Store) (p : Nat) : Option Nat :=
  if p+4 ≤ modulus then match s.cell p with
    | .known x => some x
    | _ => none
  else none

def chain (r : Reg) (off : Int) : Measure where
  rank := Flow.chain r off
  value s := match s.operand r with
    | .known p => chase (link s) off 4096 p
    | _ => none
  sound := by
    intro base s v n h eq
    split at eq
    next p hp =>
      have known := h.operand r
      rw [hp] at known
      change v.get r = p at known
      have run := chase_mono (g := fun p => some (mask (Stride.fetch v.ram p 4))) (by
        intro q x hx
        unfold link at hx
        split at hx
        next ok =>
          split at hx
          next y cell =>
            cases hx
            have fact := h.memory q ok
            rw [cell] at fact
            exact congrArg some fact
          all_goals contradiction
        · contradiction) eq
      simp [Flow.chain,known,run]
    all_goals contradiction

end Measure

namespace Cert
variable {f : Fn}

def below (m : Measure) {body : Fn → Fn} (step : ∀ k, Cert k → Cert (body k)) (n : Nat) :
    Cert (Flow.below m.rank body n) := {
  check := fun t => match m.value t with
    | some k => if _ : k < n then (step _ (below m step k)).check t else none
    | none => none
  safe := by
    intro base s v t flag h e
    split at e
    next k eq =>
      split at e
      next lt =>
        have known := m.sound h eq
        obtain ⟨w,run,hw⟩ := (step _ (below m step k)).safe h e
        refine ⟨w,?_,hw⟩
        rw [Flow.below]
        simp only [known,dite_eq_left lt]
        exact run
      · contradiction
    · contradiction }
termination_by n

def cycle (m : Measure) {body : Fn → Fn} (step : ∀ k, Cert k → Cert (body k)) :
    Cert (Flow.cycle m.rank body) where
  check s := match m.value s with
    | some k => (step _ (below m step k)).check s
    | none => none
  safe := by
    intro base s v t flag h e
    split at e
    next k eq =>
      have known := m.sound h eq
      obtain ⟨w,run,hw⟩ := (step _ (below m step k)).safe h e
      refine ⟨w,?_,hw⟩
      simp only [Flow.cycle,known]
      exact run
    · contradiction

def checkBy (m : Measure) (body : Cert f) (s : Store) : Option (Store × Bool) :=
  match body.check s with
  | some (t,false) => some (t,false)
  | some (t,true) =>
    if _ : (m.value t).getD 0 < (m.value s).getD 0 ∧ (m.value t).isSome ∧ (m.value s).isSome then
      checkBy m body t
    else none
  | none => none
termination_by (m.value s).getD 0
decreasing_by exact (by assumption : _ ∧ _ ∧ _).1

/-- The ordinary loop with any measure of the kind above. -/
def loopBy (m : Measure) (body : Cert f) : Cert (Flow.loop m.rank f) where
  effect := Effect.loop body.effect
  check := checkBy m body
  safe := by
    intro base s v t flag h e
    induction s using (measure (fun u => (m.value u).getD 0)).wf.induction generalizing v with
    | h s ih =>
      rw [checkBy] at e
      split at e
      next u run =>
        cases e
        obtain ⟨w,step,hw⟩ := body.safe h run
        exact ⟨w,by rw [Flow.loop,step]; rfl,hw⟩
      next u run =>
        split at e
        next ok =>
          obtain ⟨w,step,hw⟩ := body.safe h run
          have lt : m.rank w < m.rank v := by
            obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ok.2.1
            obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp ok.2.2
            rw [m.sound hw ha,m.sound h hb]
            simpa [ha,hb] using ok.1
          rw [Flow.loop,step]
          simp only [dite_eq_left lt]
          exact ih u ok.1 hw e
        · contradiction
      · contradiction

end Cert
end Layout
end RV2Lean.Flow
