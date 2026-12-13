import Lean
import RV2Lean.Schedule
import Vote
open RV2Lean RV2Lean.Protocol Machine.RiscV

namespace VoteContract
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def mk (a : Bool) (p q r d : Option Bool) : Coordinator :=
  ⟨a,fun i => match i with | .P => p | .Q => q | .R => r,d⟩

private theorem values (x : Option Bool) : x=none ∨ x=some false ∨ x=some true := by
  cases x with
  | none => exact Or.inl rfl
  | some x => cases x <;> simp

theorem projection (a : Bool) (p q r d : Option Bool) (v : Bool) :
    Vote.scalar a.toNat (tag p) (tag q) (tag r) (tag d) v.toNat 0 0 =
      pack (castVote (mk a p q r d) .P v) .P (announce (mk a p q r d) .P v) := by
  rcases values p with rfl|rfl|rfl <;> rcases values q with rfl|rfl|rfl <;>
    rcases values r with rfl|rfl|rfl <;> rcases values d with rfl|rfl|rfl <;>
    cases a <;> cases v <;> rfl

theorem any_state (s : Coordinator) (v : Bool) (cpu : State) :
    Correct Vote.image (enter8 Vote.image.entry s.started.toNat (tag (s.ballots .P))
      (tag (s.ballots .Q)) (tag (s.ballots .R)) (tag s.decision) v.toNat 0 0 cpu)
      (pack (castVote s .P v) .P (announce s .P v)) := by
  have h : mk s.started (s.ballots .P) (s.ballots .Q) (s.ballots .R) s.decision = s := by
    cases s with
    | mk a b d =>
      unfold VoteContract.mk
      congr
      funext i
      cases i <;> rfl
  have eq := projection s.started (s.ballots .P) (s.ballots .Q) (s.ballots .R) s.decision v
  rw [h] at eq
  rw [← eq]
  exact Vote.scalar_correct _ _ _ _ _ _ _ _ _

#print axioms any_state
end VoteContract

namespace VoteContract

def Input (s : Coordinator) (i : Peer) (v : Bool) (cpu : State) :=
  enter8 Vote.image.entry s.started.toNat (tag (s.ballots i))
      (tag (s.ballots (rotate i))) (tag (s.ballots (rotate (rotate i))))
      (tag s.decision) v.toNat 0 0 cpu

theorem any_peer (s : Coordinator) (i : Peer) (v : Bool) (cpu : State) :
    Correct Vote.image (Input s i v cpu)
      (pack (castVote s i v) i (announce s i v)) := by
  cases i with
  | P => exact any_state s v cpu
  | Q =>
    have h := any_state (shift s) v cpu
    rw [pack_shift] at h
    exact h
  | R =>
    have h := any_state (shift (shift s)) v cpu
    rw [pack_shift,pack_shift] at h
    exact h

/-- Every delivered vote in a trace has a checked ABI call, including
    duplicate, conflicting, early and late votes. Other events are abstract. -/
def Certified : Network → List Message → Prop
  | _, [] => True
  | s, e::es =>
    (match e with
     | .vote i v => ∀ cpu, Correct Vote.image (Input s.coord i v cpu)
         (pack (deliver s e).coord i (announce s.coord i v))
     | _ => True) ∧ Certified (deliver s e) es

theorem every_vote (s : Network) (es : List Message) : Certified s es := by
  induction es generalizing s with
  | nil => trivial
  | cons e es ih =>
    cases e with
    | vote i v => exact ⟨any_peer s.coord i v, ih _⟩
    | _ => exact ⟨True.intro,ih _⟩

theorem certified_safety (es : List Message) :
    Certified initial es ∧ Safe (run initial es) := ⟨every_vote _ _, safety _⟩

/-- Every finite prefix has a binary contract at each delivered vote.
    Eventual agreement relies on the stated delivery assumptions. -/
theorem certified_convergence (e : Schedule) (votes : VotesArrive e)
    (notifications : NotificationsRecur e) :
    (∀ k, Certified initial (.start :: history e k)) ∧
    ∃ n b, ∀ m ≥ n, (atTime e m).coord.decision = some b ∧
      ∀ i, (atTime e m).reported i = some b :=
  ⟨fun _ => every_vote _ _, convergence e votes notifications⟩

open Lean
run_meta do
  for n in [``certified_convergence, ``certified_safety, ``any_peer, ``Vote.correspondence, ``Vote.scalar_correct] do
    let axs ← collectAxioms n
    unless axs.all (fun ax => [``propext, ``Classical.choice, ``Quot.sound].contains ax) do
      throwError "Unexpected dependency for {n} in {axs}"
    logInfo m!"{n} uses {axs}"
end VoteContract
