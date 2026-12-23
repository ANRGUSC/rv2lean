import Std

/-!
Functional specification for the linearization points of the frozen gateway
contracts. This module does not establish that compiled queue routines refine
the events; the implementation and scheduler correspondence is still open.
-/
namespace GatewayLedger

inductive Rejection where
  | empty | full | producerMutexTimeout | consumerMutexTimeout | emptyDrain
  deriving DecidableEq, Repr

inductive Outcome where
  | parseFailed | attempted (successful : Bool)
  deriving DecidableEq, Repr

inductive Event (Record : Type) where
  | push (r : Record)
  | pop (observed : Record)
  | outcome (observed : Record) (result : Outcome)
  | reject (reason : Rejection)
  deriving DecidableEq, Repr

structure Ledger (Record : Type) where
  pushed : List Record := []
  pending : List Record := []
  removed : List Record := []
  inflight : List Record := []
  classified : List (Record × Outcome) := []
  rejections : List Rejection := []
  deriving DecidableEq, Repr

def step [DecidableEq R] (s : Ledger R) : Event R → Option (Ledger R)
  | .push r => some {s with pushed := s.pushed ++ [r], pending := s.pending ++ [r]}
  | .pop observed => match s.pending with
    | [] => none
    | r :: rs =>
      if observed = r then
        some {s with pending := rs, removed := s.removed ++ [r], inflight := s.inflight ++ [r]}
      else none
  | .outcome observed o => match s.inflight with
    | [] => none
    | r :: rs => if observed = r then some {s with inflight := rs, classified := s.classified ++ [(r, o)]} else none
  | .reject why => some {s with rejections := s.rejections ++ [why]}

def coherent (s : Ledger R) : Prop :=
  s.removed ++ s.pending = s.pushed ∧ s.classified.map Prod.fst ++ s.inflight = s.removed

theorem init_coherent : coherent ({} : Ledger R) := by
  exact ⟨rfl, rfl⟩

theorem step_coherent [DecidableEq R] (s t : Ledger R) (h : coherent s) (e : Event R)
    (he : step s e = some t) : coherent t := by
  rcases h with ⟨hp, hr⟩
  cases e with
  | push r =>
    simp [step] at he
    subst t
    exact ⟨by simpa only [List.append_assoc] using congrArg (· ++ [r]) hp, hr⟩
  | pop observed =>
    cases hpend : s.pending with
    | nil => simp [step, hpend] at he
    | cons r rs =>
      by_cases hEq : observed = r
      · simp [step, hpend, hEq] at he
        subst t
        refine ⟨?_, ?_⟩
        · simpa [hpend, List.append_assoc] using hp
        · simpa only [List.append_assoc] using congrArg (· ++ [r]) hr
      · simp [step, hpend, hEq] at he
  | outcome observed o =>
    cases hflight : s.inflight with
    | nil => simp [step, hflight] at he
    | cons r rs =>
      by_cases hEq : observed = r
      · simp [step, hflight, hEq] at he
        subst t
        exact ⟨hp, by simpa [hflight, List.append_assoc] using hr⟩
      · simp [step, hflight, hEq] at he
  | reject why =>
    simp [step] at he
    subst t
    exact ⟨hp, hr⟩

def run [DecidableEq R] (s : Ledger R) : List (Event R) → Option (Ledger R)
  | [] => some s
  | e :: es => (step s e).bind (fun t => run t es)

theorem every_valid_trace_preserves [DecidableEq R] (es : List (Event R)) (s t : Ledger R)
    (h : coherent s) (hs : run s es = some t) : coherent t := by
  induction es generalizing s with
  | nil => simp [run] at hs; simpa [← hs] using h
  | cons e es ih =>
    cases hstep : step s e with
    | none => simp [run, hstep] at hs
    | some s' => exact ih s' (step_coherent s s' h e hstep) (by simpa [run, hstep] using hs)

theorem order_and_accounting [DecidableEq R] (es : List (Event R)) (t : Ledger R)
    (h : run {} es = some t) : coherent t :=
  every_valid_trace_preserves es {} t init_coherent h

example : run ({} : Ledger Nat) [.push 1, .push 2, .pop 2] = none := by decide
example : run ({} : Ledger Nat) [.push 1, .push 2, .pop 1, .outcome 2 (.attempted true)] = none := by decide
example :
    (run ({} : Ledger Nat) [.reject .full, .push 1, .push 2, .pop 1,
                              .outcome 1 .parseFailed, .pop 2, .outcome 2 (.attempted false)]).map
      (·.classified) = some [(1, .parseFailed), (2, .attempted false)] := by decide

end GatewayLedger
