import Std

namespace Logic

/-- A transition system. Nondeterminism is permitted; no choice of a successor is built in. -/
structure Model (Program State : Type) where
  step : Program → State → State → Prop
  halted : Program → State → Prop
  faulted : Program → State → Prop
  haltedTerminal : ∀ p s, halted p s → ∀ t, ¬ step p s t

variable {Program State : Type}

namespace Execution
inductive Reachable (m : Model Program State) (p : Program) : State → State → Prop where
  | refl (s : State) : Reachable m p s s
  | tail : Reachable m p s t → m.step p t u → Reachable m p s u

theorem transitivity (m : Model Program State) (p : Program)
    (ab : Reachable m p a b) (bc : Reachable m p b c) : Reachable m p a c := by
  induction bc with
  | refl => exact ab
  | tail _ h ih => exact .tail ih h

/-- Accessibility forbids every infinite chain of machine steps. -/
def Finite (m : Model Program State) (p : Program) (s : State) : Prop :=
  Acc (fun next current => m.step p current next) s

def Diverges (m : Model Program State) (p : Program) (s : State) : Prop :=
  ∃ trace : Nat → State, trace 0 = s ∧ ∀ n, m.step p (trace n) (trace (n+1))

theorem noDivergence (m : Model Program State) (p : Program) (h : Finite m p s) :
    ¬ Diverges m p s := by
  intro ⟨trace, start, steps⟩
  have aux : ∀ current, Finite m p current →
      ∀ trace : Nat → State, trace 0 = current → (∀ n, m.step p (trace n) (trace (n+1))) → False := by
    intro current acc
    induction acc with
    | intro current _ ih =>
      intro tr eq hs
      apply ih (tr 1) (by simpa [eq] using hs 0) (fun n => tr (n+1)) rfl
      intro n
      exact hs (n+1)
  exact aux s h trace start steps
end Execution

namespace Contract
/-- Properties of all reachable states from all permitted initial states. -/
def Always (m : Model Program State) (p : Program) (pre : State → Prop)
    (property : State → Prop) : Prop :=
  ∀ initial current, pre initial → Execution.Reachable m p initial current → property current

def Safe (m : Model Program State) (p : Program) (pre : State → Prop) : Prop :=
  Always m p pre (fun current => ¬ m.faulted p current)

/-- Initial-state indexing preserves the connection to the original input. -/
def Partial (m : Model Program State) (p : Program) (pre : State → Prop)
    (post : State → State → Prop) : Prop :=
  ∀ initial final, pre initial → Execution.Reachable m p initial final →
    m.halted p final → post initial final

/-- Both universal finiteness and absence of stuck nonfinal states are required. -/
def Terminates (m : Model Program State) (p : Program) (pre : State → Prop) : Prop :=
  (∀ initial, pre initial → Execution.Finite m p initial) ∧
  Always m p pre (fun current => m.halted p current ∨ ∃ next, m.step p current next)

/-- This is universal partial correctness AND universal normal termination, not merely a witness. -/
def Total (m : Model Program State) (p : Program) (pre : State → Prop)
    (post : State → State → Prop) : Prop :=
  Partial m p pre post ∧ Terminates m p pre
end Contract

namespace Obligation
/-- The invariant is allowed to remember the complete initial state. -/
def Initialized (pre : State → Prop) (inv : State → State → Prop) : Prop :=
  ∀ initial, pre initial → inv initial initial

def Preserved (m : Model Program State) (p : Program) (pre : State → Prop)
    (inv : State → State → Prop) : Prop :=
  ∀ initial current next, pre initial → inv initial current →
    m.step p current next → inv initial next

def Excludes (m : Model Program State) (p : Program) (pre : State → Prop)
    (inv : State → State → Prop) : Prop :=
  ∀ initial current, pre initial → inv initial current → ¬ m.faulted p current

def Progress (m : Model Program State) (p : Program) (pre : State → Prop)
    (inv : State → State → Prop) : Prop :=
  ∀ initial current, pre initial → inv initial current →
    m.halted p current ∨ ∃ next, m.step p current next

def Exit (m : Model Program State) (p : Program) (pre : State → Prop)
    (inv post : State → State → Prop) : Prop :=
  ∀ initial final, pre initial → inv initial final → m.halted p final → post initial final

/-- The order can be Nat, lexicographic tuples, or any well-founded measure.
    Decrease is required on EVERY permitted step, not only a selected path. -/
structure Ranking (m : Model Program State) (p : Program) (pre : State → Prop)
    (inv : State → State → Prop) where
  Measure : Type
  order : Measure → Measure → Prop
  wellFounded : WellFounded order
  rank : State → State → Measure
  decrease : ∀ initial current next, pre initial → inv initial current →
    m.step p current next → order (rank initial next) (rank initial current)

/-- Convenience constructor: the library supplies well-foundedness of Nat.<. -/
def Ranking.natural (m : Model Program State) (p : Program) (pre : State → Prop)
    (inv : State → State → Prop) (rank : State → State → Nat)
    (decrease : ∀ initial current next, pre initial → inv initial current →
      m.step p current next → rank initial next < rank initial current) : Ranking m p pre inv :=
  ⟨Nat, (· < ·), Nat.lt_wfRel.wf, rank, decrease⟩

/-- A programmer supplies these proof fields; no conclusion is assumed as an axiom. -/
structure Certificate (m : Model Program State) (p : Program) (pre : State → Prop)
    (inv post : State → State → Prop) where
  initialization : Initialized pre inv
  preservation : Preserved m p pre inv
  exclusion : Excludes m p pre inv
  progress : Progress m p pre inv
  ranking : Ranking m p pre inv
  exit : Exit m p pre inv post
end Obligation
end Logic
