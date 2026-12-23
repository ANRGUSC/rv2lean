import GatewayTwoRecords

/-!
Gateway accounting across checkpoints.

A checkpoint keeps only the live queue and the unclassified removal.
A segment reports only its own admissions, removals, outcomes and rejections.
This allows independent chunks of a trace to be checked without replaying
or asserting any historical ledger. Failed checks compose as failures.

The checker is a FIFO monitor, not a recognizer for machine executions.
The link to the compiled gates below goes from Schedule to acceptance.
The converse would require evidence such as mutex and ABI behavior.
-/
namespace GatewayPrefixes
open GatewayLedger GatewayService GatewayAdmissionSchedule
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Carry live state into a fresh interval. -/
def checkpoint (s : Ledger Record) : Ledger Record :=
  { pending := s.pending, inflight := s.inflight }

/-- Add history without changing the live state. -/
def joinHistory (h s : Ledger Record) : Ledger Record :=
  { s with pushed := h.pushed ++ s.pushed, removed := h.removed ++ s.removed,
           classified := h.classified ++ s.classified, rejections := h.rejections ++ s.rejections }

def check (s : Ledger Record) (os : List Beat) : Option (Ledger Record) :=
  GatewayLedger.run (checkpoint s) (os.filterMap id)

private theorem stepHistory (h s : Ledger Record) (e : Event Record) :
    step (joinHistory h s) e = (step s e).map (joinHistory h) := by
  cases e with
  | push _ | reject _ => simp [step, joinHistory]
  | pop x =>
    cases hp : s.pending with
    | nil => simp [step, joinHistory, hp]
    | cons r rs =>
      by_cases eq : x = r <;> simp [step, joinHistory, hp, eq]
  | outcome x o =>
    cases hp : s.inflight with
    | nil => simp [step, joinHistory, hp]
    | cons r rs =>
      by_cases eq : x = r <;> simp [step, joinHistory, hp, eq]

theorem runHistory (h s : Ledger Record) (es : List (Event Record)) :
    GatewayLedger.run (joinHistory h s) es =
      (GatewayLedger.run s es).map (joinHistory h) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [GatewayLedger.run, stepHistory, GatewayLedger.run s]
    cases step s e with
    | none => rfl
    | some u => exact ih u

/-- Resetting past output never changes success or failure. -/
theorem recover (s : Ledger Record) (os : List Beat) :
    GatewayLedger.run s (os.filterMap id) = (check s os).map (joinHistory s) := by
  have h := runHistory s (checkpoint s) (os.filterMap id)
  have eq : joinHistory s (checkpoint s) = s := by simp [joinHistory, checkpoint]
  rw [eq] at h
  exact h

private theorem runAppend (s : Ledger Record) (xs ys : List (Event Record)) :
    GatewayLedger.run s (xs ++ ys) =
      (GatewayLedger.run s xs).bind (fun t => GatewayLedger.run t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    rw [List.cons_append, GatewayLedger.run, GatewayLedger.run s]
    cases step s e with
    | none => rfl
    | some u => exact ih u

/-- A split anywhere, including between a pop and its callback. -/
theorem compose (s : Ledger Record) (xs ys : List Beat) :
    check s (xs ++ ys) =
      (check s xs).bind (fun u => (check u ys).map (joinHistory u)) := by
  unfold check
  rw [List.filterMap_append, runAppend]
  cases GatewayLedger.run (checkpoint s) (xs.filterMap id) with
  | none => rfl
  | some u => exact recover u ys

/-- Interval balance requires no pre-existing history or coherence proof.
Synthetic history is used only for the coherence induction. -/
theorem balance {s d : Ledger Record} {os : List Beat} (ok : check s os = some d) :
    d.removed ++ d.pending = s.pending ++ d.pushed ∧
    d.classified.map Prod.fst ++ d.inflight = s.inflight ++ d.removed ∧
    d.rejections = (os.filterMap id).filterMap GatewayService.reason := by
  let seed : Ledger Record := {pushed := s.inflight ++ s.pending, removed := s.inflight}
  have first : coherent (joinHistory seed (checkpoint s)) := by
    simp [coherent, joinHistory, seed, checkpoint]
  have ran : GatewayLedger.run (joinHistory seed (checkpoint s)) (os.filterMap id) =
      some (joinHistory seed d) := by
    rw [runHistory, show GatewayLedger.run (checkpoint s) (os.filterMap id) = some d from ok]
    rfl
  obtain ⟨fifo,results⟩ := every_valid_trace_preserves _ _ _ first ran
  refine ⟨?_,?_,?_⟩
  · simpa [joinHistory, seed] using fifo
  · simpa [joinHistory, seed] using results
  · simpa [joinHistory, seed, checkpoint] using GatewayService.rejections ran

/-- Any valid machine checkpoint suffices, including a pending callback.
Both boundaries correspond to the same schedule and the same record IDs. -/
theorem fromSchedule {a z : State} {s : Ledger Record} {os : List Beat}
    (start : Valid a s) (path : Schedule a os z) :
    ∃ d, check s os = some d ∧ Valid z (joinHistory s d) ∧
      Certified a s os z (joinHistory s d) ∧
      d.removed ++ d.pending = s.pending ++ d.pushed ∧
      d.classified.map Prod.fst ++ z.counters.active.toList =
        a.counters.active.toList ++ d.removed ∧
      d.rejections = (os.filterMap id).filterMap GatewayService.reason := by
  obtain ⟨t,ran,post,cert⟩ := path.run start
  rw [recover] at ran
  cases ok : check s os with
  | none => simp [ok] at ran
  | some d =>
    rw [ok] at ran
    obtain rfl := Option.some.inj ran
    obtain ⟨fifo,results,why⟩ := balance ok
    refine ⟨d,rfl,post,cert,fifo,?_,why⟩
    rw [← post.core.active, ← start.core.active]
    exact results

/-- Every interval of a guarded machine execution, with the actual suffix
available for the next application of the same theorem. -/
theorem interval {a z : State} {s : Ledger Record} {os : List Beat}
    (start : Valid a s) (path : Schedule a os z) (offset size : Nat) :
    ∃ b c u d, Certified a s (os.take offset) b u ∧ Valid b u ∧
      check u ((os.drop offset).take size) = some d ∧
      Certified b u ((os.drop offset).take size) c (joinHistory u d) ∧
      Valid c (joinHistory u d) ∧ Schedule c ((os.drop offset).drop size) z ∧
      d.removed ++ d.pending = u.pending ++ d.pushed ∧
      d.classified.map Prod.fst ++ c.counters.active.toList =
        b.counters.active.toList ++ d.removed := by
  obtain ⟨b,left,right⟩ := path.cut offset
  obtain ⟨u,_,vb,cert⟩ := left.run start
  obtain ⟨c,middle,tail⟩ := right.cut size
  obtain ⟨d,ok,vc,cm,fifo,results,_⟩ := fromSchedule vb middle
  exact ⟨b,c,u,d,cert,vb,ok,cm,vc,tail,fifo,results⟩

section Witness
open GatewayTwoRecords

/-- Stop after the first pop. Resume with no admission history, finish
that callback and remove the second record. -/
theorem crossCallback :
    ∃ b u d, Valid b u ∧ u.pending = [recordB] ∧ b.counters.active = some recordA ∧
      check u (beats.drop 6) = some d ∧ d.pushed = [] ∧ d.removed = [recordB] ∧
      d.classified = [(recordA,.parseFailed),(recordB,.parseFailed)] ∧
      d.pending = [] ∧ d.inflight = [] := by
  obtain ⟨b,u,_,tail,v,ran,_⟩ := compiledPrefixes 6
  have eq : GatewayLedger.run {} ((beats.take 6).filterMap id) =
      some {pushed := [recordA,recordB], removed := [recordA],
            pending := [recordB], inflight := [recordA]} := by decide
  obtain rfl := Option.some.inj (ran.symm.trans eq)
  obtain ⟨d,ok,_⟩ := fromSchedule v tail
  have hit : check {pending := [recordB], inflight := [recordA]} (beats.drop 6) =
      some {removed := [recordB], classified := [(recordA,.parseFailed),(recordB,.parseFailed)]} :=
    by decide
  obtain rfl := Option.some.inj (ok.symm.trans hit)
  refine ⟨b,_,_,v,rfl,?_,ok,rfl,rfl,rfl,rfl,rfl⟩
  have h := v.core.active
  cases ha : b.counters.active with
  | none => simp [ha] at h
  | some r =>
    have v' : [recordA] = [r] := by rw [ha] at h; exact h
    exact congrArg some (List.cons.inj v').1.symm

theorem rejectSwapped :
    check {pending := [recordA,recordB]} [some (.pop recordB)] = none ∧
    check {pending := [recordB], inflight := [recordA]}
      [some (.outcome recordB .parseFailed)] = none := by decide
end Witness

#print axioms compose
#print axioms balance
#print axioms interval
#print axioms crossCallback
#print axioms rejectSwapped
end GatewayPrefixes
