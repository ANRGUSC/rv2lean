import GatewayLedger

/-! Each row reports an independently observed event and post-state. This bridge
validates the projected queue, not the code or instrumentation producing it. -/
namespace GatewayTraceBridge
open GatewayLedger

structure Projection (R : Type) where
  queue : List R := []
  active : Option R := none
  deriving DecidableEq, Repr

def project (s : Ledger R) : List R × List R := (s.pending, s.inflight)
def Projection.lists (p : Projection R) : List R × List R := (p.queue, p.active.toList)

inductive Observed (R : Type) where
  | admitted (id : R)
  | removed (copied popped : R)
  | parserFailed (id : R)
  | dispatchReturned (id : R) (localSuccess : Bool)
  | rejected (why : Rejection)
  deriving DecidableEq, Repr

structure Row (R : Type) where
  observation : Observed R
  after : Projection R

/-- The pop guard separately checks copied bytes' source occurrence against the
popped occurrence, and excludes a second in-flight record. -/
def label [DecidableEq R] (p : Projection R) (s : Ledger R) : Observed R → Option (Event R)
  | .admitted r => if r ∉ s.pushed then some (.push r) else none
  | .removed copy pop =>
    if copy = pop ∧ p.active = none then some (.pop pop) else none
  | .parserFailed r => some (.outcome r .parseFailed)
  | .dispatchReturned r ok => some (.outcome r (.attempted ok))
  | .rejected .emptyDrain =>
    if p.queue.isEmpty then some (.reject .emptyDrain) else none
  | .rejected why => some (.reject why)

def next [DecidableEq R] (p : Projection R) (s : Ledger R) (row : Row R) :
    Option (Ledger R × Event R) := do
  let e ← label p s row.observation
  let t ← step s e
  if project t = row.after.lists then some (t, e) else none

def check [DecidableEq R] (p : Projection R) (s : Ledger R) :
    List (Row R) → Option (Ledger R × List (Event R))
  | [] => some (s, [])
  | row :: rows => do
    let (t, e) ← next p s row
    let (u, es) ← check row.after t rows
    some (u, e :: es)

theorem next_sound [DecidableEq R] (p : Projection R) (s : Ledger R) (row : Row R)
    (t : Ledger R) (e : Event R) (h : next p s row = some (t, e)) :
    step s e = some t ∧ project t = row.after.lists := by
  cases hlabel : label p s row.observation with
  | none => simp [next, hlabel] at h
  | some event =>
    cases hstep : step s event with
    | none => simp [next, hlabel, hstep] at h
    | some mid =>
      by_cases hp : project mid = row.after.lists
      · simp [next, hlabel, hstep, hp] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨hstep, hp⟩
      · simp [next, hlabel, hstep, hp] at h

theorem check_sound [DecidableEq R] (rows : List (Row R)) (p : Projection R)
    (s t : Ledger R) (es : List (Event R))
    (h : check p s rows = some (t, es)) : run s es = some t := by
  induction rows generalizing p s es with
  | nil =>
    simp [check] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | cons row rows ih =>
    cases hn : next p s row with
    | none => simp [check, hn] at h
    | some v =>
      rcases v with ⟨mid, event⟩
      cases hc : check row.after mid rows with
      | none => simp [check, hn, hc] at h
      | some w =>
        rcases w with ⟨last, rest⟩
        simp [check, hn, hc] at h
        rcases h with ⟨rfl, rfl⟩
        simp [run, (next_sound p s row mid event hn).1, ih row.after mid rest hc]

/-- Replay from the empty projection and ledger establishes the two
frozen specification equalities for the accepted observations. -/
theorem observed_order_and_accounting [DecidableEq R] (rows : List (Row R))
    (t : Ledger R) (es : List (Event R))
    (h : check {} {} rows = some (t, es)) : coherent t :=
  order_and_accounting es t (check_sound rows {} {} t es h)

private def pushes : List (Row Nat) :=
  [⟨.admitted 1, ⟨[1], none⟩⟩, ⟨.admitted 2, ⟨[1, 2], none⟩⟩]

-- Wrong observed order, including a consistent but incorrect copy/pop pair.
example : check {} {} (pushes ++ [⟨.removed 2 2, ⟨[1], some 2⟩⟩]) = none := by decide
-- An occurrence ID is never reused, even after crossing both boundaries.
example : check {} {} (pushes ++ [⟨.admitted 1, ⟨[1, 2, 1], none⟩⟩]) = none := by decide
-- Two copies of an identical payload still have distinct occurrence IDs.
example : check {} {} (pushes ++ [⟨.removed 2 1, ⟨[2], some 1⟩⟩]) = none := by decide
example : check {} {} (pushes ++ [⟨.removed 1 1, ⟨[], some 1⟩⟩]) = none := by decide
example :
    check {} {} (pushes ++ [⟨.removed 1 1, ⟨[2], some 1⟩⟩,
      ⟨.removed 2 2, ⟨[], some 2⟩⟩]) = none := by decide
example : check {} {} (pushes ++ [⟨.rejected .emptyDrain, ⟨[1, 2], none⟩⟩]) = none := by decide
example : check {} ({} : Ledger Nat) [⟨.rejected .emptyDrain, {}⟩] =
    some (Ledger.mk [] [] [] [] [] [.emptyDrain], [.reject .emptyDrain]) := by decide
example : check {} {} (pushes ++ [⟨.rejected .consumerMutexTimeout, ⟨[2], none⟩⟩]) = none := by decide
example :
    (check {} {} (pushes ++ [⟨.removed 1 1, ⟨[2], some 1⟩⟩,
      ⟨.admitted 3, ⟨[2, 3], some 1⟩⟩, ⟨.parserFailed 1, ⟨[2, 3], none⟩⟩,
      ⟨.removed 2 2, ⟨[3], some 2⟩⟩,
      ⟨.dispatchReturned 2 false, ⟨[3], none⟩⟩])).map
      (fun result => (result.1.classified, result.1.pending)) =
      some ([(1, .parseFailed), (2, .attempted false)], [3]) := by decide

end GatewayTraceBridge
