import Std
/-! Three peers and one coordinator. A run interleaves arbitrary deliveries and
losses. A peer may resend its vote. Only the first accepted vote has effect. -/
namespace RV2Lean.Protocol

inductive Peer | P | Q | R deriving DecidableEq, Repr

structure Coordinator where
  started : Bool
  ballots : Peer → Option Bool
  decision : Option Bool

def empty : Coordinator := ⟨false, fun _ => none, none⟩

def rotate : Peer → Peer
  | .P => .Q
  | .Q => .R
  | .R => .P

def verdict (votes : Peer → Option Bool) : Option Bool := do
  let a ← votes .P
  let b ← votes .Q
  let c ← votes .R
  return a && b && c

def accepts (s : Coordinator) (i : Peer) :=
  s.started && s.decision.isNone && (s.ballots i).isNone

def castVote (s : Coordinator) (i : Peer) (v : Bool) : Coordinator :=
  if accepts s i then
    let votes := fun j => if j = i then some v else s.ballots j
    {s with ballots := votes, decision := verdict votes}
  else s

/-- The plan carries a decision only at a newly accepted vote that completes the round. -/
def announce (s : Coordinator) (i : Peer) (v : Bool) :=
  if accepts s i then (castVote s i v).decision else none

def tag : Option Bool → Nat
  | none => 2
  | some b => b.toNat

def pack (s : Coordinator) (i : Peer) (plan : Option Bool) : Nat :=
  tag (s.ballots i) + 4*tag (s.ballots (rotate i)) +
    16*tag (s.ballots (rotate (rotate i))) + 64*tag s.decision +
    256*tag plan + 1024*s.started.toNat

structure Network where
  coord : Coordinator
  reported : Peer → Option Bool

def initial : Network := ⟨empty,fun _ => none⟩

inductive Message
  | start
  | vote (fromPeer : Peer) (value : Bool)
  | notify (toPeer : Peer)
  | loss
  deriving Repr

def deliver (s : Network) : Message → Network
  | .start => {s with coord := {s.coord with started := true}}
  | .vote i v => {s with coord := castVote s.coord i v}
  | .notify i =>
    {s with reported := fun j => if i = j then s.coord.decision else s.reported j}
  | .loss => s

def run (s : Network) (trace : List Message) := trace.foldl deliver s

def Safe (s : Network) : Prop :=
  s.coord.decision = verdict s.coord.ballots ∧
  (∀ i b, s.reported i = some b → s.coord.decision = some b)

theorem stable (s : Network) (e : Message) (b : Bool) (h : s.coord.decision = some b) :
    (deliver s e).coord.decision = some b := by
  cases e <;> simp [deliver,castVote,accepts,h]

theorem stable_trace (s : Network) (trace : List Message) (b : Bool)
    (h : s.coord.decision = some b) : (run s trace).coord.decision = some b := by
  induction trace generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (deliver s e) (stable s e b h)

theorem preserved (s : Network) (e : Message) (h : Safe s) : Safe (deliver s e) := by
  constructor
  · cases e with
    | vote i v =>
      change (castVote s.coord i v).decision = verdict (castVote s.coord i v).ballots
      unfold castVote
      split
      · rfl
      · exact h.1
    | _ => exact h.1
  · intro j b hb
    cases e with
    | notify i =>
      simp only [deliver] at hb ⊢
      split at hb
      · exact hb
      · exact h.2 j b hb
    | vote i v => exact stable s (.vote i v) b (h.2 j b hb)
    | _ => exact h.2 j b hb

theorem safe_trace (s : Network) (trace : List Message) (h : Safe s) : Safe (run s trace) := by
  induction trace generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (deliver s e) (preserved s e h)

theorem safety (events : List Message) : Safe (run initial events) :=
  safe_trace _ _ ⟨rfl, by intro i b h; cases h⟩

theorem agreement (events : List Message) (i j : Peer) (v w : Bool)
    (hi : (run initial events).reported i = some v)
    (hj : (run initial events).reported j = some w) : v = w :=
  Option.some.inj (((safety events).2 i v hi).symm.trans ((safety events).2 j w hj))

theorem unanimous (events : List Message) :
    (run initial events).coord.decision = some true ↔
    ∀ i, (run initial events).coord.ballots i = some true := by
  rw [(safety events).1]
  generalize (run initial events).coord.ballots = votes
  have all : (∀ i, votes i = some true) ↔
      (votes .P = some true ∧ votes .Q = some true ∧ votes .R = some true) :=
    ⟨fun h => ⟨h _,h _,h _⟩, fun h i => by cases i; exact h.1; exact h.2.1; exact h.2.2⟩
  rw [all]
  unfold verdict
  cases votes .P <;> cases votes .Q <;> cases votes .R <;> simp [and_assoc]

/-- Progress needs delivery. Once every slot is occupied, a decision exists. -/
theorem complete (events : List Message)
    (all : ∀ i, ∃ b, (run initial events).coord.ballots i = some b) :
    ∃ b, (run initial events).coord.decision = some b := by
  obtain ⟨p,hp⟩ := all .P
  obtain ⟨q,hq⟩ := all .Q
  obtain ⟨r,hr⟩ := all .R
  rw [(safety events).1]
  exact ⟨p && q && r, by simp [verdict,hp,hq,hr]⟩

theorem no_progress_under_loss (n : Nat) :
    (run initial (.start :: List.replicate n .loss)).coord.decision = none := by
  induction n with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; exact ih

end RV2Lean.Protocol

namespace RV2Lean.Protocol

/-- Cyclic renaming makes whichever peer is sending the P argument of the compiled routine. -/
def shift (s : Coordinator) : Coordinator :=
  {s with ballots := fun i => s.ballots (rotate i)}

theorem cyclic (f : Peer → Option Bool) :
    verdict (fun i => f (rotate i)) = verdict f := by
  simp only [verdict,rotate]
  cases f .P <;> cases f .Q <;> cases f .R <;> simp [Bool.and_comm, Bool.and_left_comm]

theorem shift_cast (s : Coordinator) (i : Peer) (b : Bool) :
    castVote (shift s) i b = shift (castVote s (rotate i) b) := by
  have eq : (fun j => if j = i then some b else (shift s).ballots j) =
      (fun j => (fun k => if k = rotate i then some b else s.ballots k) (rotate j)) := by
    funext j
    cases i <;> cases j <;> rfl
  unfold castVote
  rw [eq]
  dsimp only
  rw [cyclic (fun k => if k = rotate i then some b else s.ballots k)]
  have a : accepts (shift s) i = accepts s (rotate i) := rfl
  rw [a]
  split <;> rfl

theorem pack_shift (s : Coordinator) (i : Peer) (b : Bool) :
    pack (castVote (shift s) i b) i (announce (shift s) i b) =
    pack (castVote s (rotate i) b) (rotate i) (announce s (rotate i) b) := by
  unfold announce
  rw [shift_cast]
  rfl

def Includes (i : Peer) (es : List Message) := ∃ b, Message.vote i b ∈ es

theorem kept (s : Network) (i : Peer) (e : Message) (b : Bool)
    (h : s.coord.ballots i = some b) : (deliver s e).coord.ballots i = some b := by
  cases e with
  | vote j v =>
    by_cases hj : i = j
    · subst j; simp [deliver,castVote,accepts,h]
    · simp only [deliver,castVote]
      split <;> simp [hj,h]
  | _ => exact h

theorem retained (s : Network) (i : Peer) (es : List Message) (b : Bool)
    (h : s.coord.ballots i = some b) : (run s es).coord.ballots i = some b := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (kept _ _ e _ h)

theorem progress_after_start (es : List Message)
    (all : ∀ i, Includes i es) :
    ∃ b, (run initial (.start :: es)).coord.decision = some b := by
  apply complete
  intro i
  obtain ⟨b,hb⟩ := all i
  obtain ⟨pre,post,heq⟩ := List.append_of_mem hb
  subst es
  let s := run initial (.start :: pre)
  have started : s.coord.started = true := by
    have aux (t : Network) (h : t.coord.started = true) :
        (run t pre).coord.started = true := by
      clear all hb
      induction pre generalizing t with
      | nil => exact h
      | cons e xs ih =>
        apply ih (deliver t e)
        cases e <;> simp [deliver,castVote,h] <;> split <;> simp [h]
    exact aux (deliver initial .start) rfl
  by_cases hd : s.coord.decision = none
  · have slot : ∃ v, (deliver s (.vote i b)).coord.ballots i = some v := by
      cases hx : s.coord.ballots i <;> simp [deliver,castVote,accepts,started,hd,hx]
    obtain ⟨v,hv⟩ := slot
    refine ⟨v,?_⟩
    simp only [run,List.foldl_cons,List.foldl_append]
    exact retained _ _ post _ hv
  · have ok := (safety (.start::pre)).1
    change s.coord.decision = verdict s.coord.ballots at ok
    have present : ∃ v, s.coord.ballots i = some v := by
      rw [ok] at hd
      unfold verdict at hd
      cases i <;> cases hp : s.coord.ballots .P <;> cases hq : s.coord.ballots .Q <;>
        cases hr : s.coord.ballots .R <;> simp_all
    obtain ⟨v,hv⟩ := present
    refine ⟨v,?_⟩
    simp only [run,List.foldl_cons,List.foldl_append]
    exact retained _ _ (.vote i b :: post) _ hv

end RV2Lean.Protocol
