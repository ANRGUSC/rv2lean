import RV2Lean.Schedule

/-! Two-phase commit over a duplicating, lossy, sender-authenticated network.
The transport may deliver any previously enabled frame in any order. Peer
willingness stays fixed. The three peers have the same participant code.
Every instance starts with the coordinator's first START timer. -/
namespace RV2Lean.Protocol.Wire
abbrev Will := Peer → Bool

inductive Packet where
  | prepare
  | vote (b : Bool)
  | decision (b : Bool)
  deriving Repr, DecidableEq

def encode : Packet → Nat × Nat
  | .prepare => (1,0)
  | .vote b => (2,b.toNat)
  | .decision b => (3,b.toNat)

def parse (x y : Nat) : Option Packet :=
  if y > 1 then none
  else if x = 3 then some (.decision (y == 1))
  else if x = 2 then some (.vote (y == 1))
  else if x = 1 ∧ y = 0 then some .prepare
  else none

theorem roundtrip (p : Packet) : parse (encode p).1 (encode p).2 = some p := by
  cases p with
  | prepare => rfl
  | vote b | decision b => cases b <;> rfl

def code : Option Packet → Nat
  | none => 0
  | some .prepare => 1
  | some (.vote b) => 2+b.toNat
  | some (.decision b) => 4+b.toNat

structure PeerState where
  ready : Bool
  decision : Option Bool
  deriving DecidableEq, Repr

inductive Action
  | idle
  | send (v : Bool)
  | report (b : Bool)
  deriving DecidableEq, Repr

def react (w : Bool) (s : PeerState) (p : Packet) : PeerState × Action :=
  if s.decision.isSome then (s,.idle)
  else match p with
  | .prepare => ({s with ready := true},.send w)
  | .decision b =>
    if s.ready && (!b || w) then ({s with decision := some b},.report b) else (s,.idle)
  | .vote _ => (s,.idle)

def packPeer (r : PeerState × Action) : Nat :=
  let plan := match r.2 with
    | .idle => 0
    | .send b => 2+b.toNat
    | .report b => 4+b.toNat
  r.1.ready.toNat + 2*tag r.1.decision + 8*plan

structure World where
  net : Network
  ready : Peer → Bool

def peer (s : World) (i : Peer) := PeerState.mk (s.ready i) (s.net.reported i)

def boot : World := ⟨deliver initial .start, fun _ => false⟩

/-- A delivery names the endpoint and payload. The transport can suppress
any delivery, replay a previous transmission or delay it indefinitely. -/
inductive Event
  | prepare (i : Peer)
  | vote (i : Peer) (b : Bool)
  | decision (i : Peer) (b : Bool)
  | loss
  deriving DecidableEq, Repr

/-- Enforce origin of the bytes. A peer votes after receiving Prepare.
The coordinator sends an immutable decision once all votes are in. -/
def available (w : Will) (s : World) : Event → Prop
  | .prepare _ | .loss => True
  | .vote i b => s.ready i = true ∧ w i = b
  | .decision _ b => s.net.coord.decision = some b

def applyPeer (w : Will) (s : World) (i : Peer) (p : Packet) : World :=
  let next := (react (w i) (peer s i) p).1
  ⟨{s.net with reported := fun j => if i = j then next.decision else s.net.reported j},
   fun j => if i = j then next.ready else s.ready j⟩

def step (w : Will) (s : World) : Event → World
  | .prepare i => applyPeer w s i .prepare
  | .vote i b => {s with net := deliver s.net (.vote i b)}
  | .decision i b => applyPeer w s i (.decision b)
  | .loss => s

def project (w : Will) (s : World) : Event → Message
  | .vote i b => .vote i b
  | .decision i b =>
    if s.ready i && (!b || w i) && (s.net.reported i).isNone then .notify i else .loss
  | _ => .loss

theorem report_effect (s : PeerState) (w b : Bool) :
    (react w s (.decision b)).1.decision =
      if s.ready && (!b || w) && s.decision.isNone then some b else s.decision := by
  obtain ⟨r,d⟩ := s
  cases r <;> cases w <;> cases b <;> cases d <;> rfl

private theorem same (n : Network) (i : Peer) :
    {n with reported := fun j => if i = j then n.reported i else n.reported j} = n := by
  have eq : (fun j => if i = j then n.reported i else n.reported j) = n.reported := by
    funext j
    by_cases h : i = j <;> simp [h]
  rw [eq]

theorem simulation (w : Will) (s : World) (x : Event) (ok : available w s x) :
    (step w s x).net = deliver s.net (project w s x) := by
  cases x with
  | loss | vote => rfl
  | prepare i =>
    have prep (p : PeerState) : (react (w i) p .prepare).1.decision = p.decision := by
      obtain ⟨r,d⟩ := p
      cases d <;> rfl
    simp only [step,applyPeer,prep,peer,project,deliver]
    exact same s.net i
  | decision i b =>
    change s.net.coord.decision = some b at ok
    simp only [step,project,applyPeer,report_effect,peer]
    by_cases h : (s.ready i && (!b || w i) && (s.net.reported i).isNone) = true
    · simp only [h,ite_true,deliver,ok]
    · simp only [h,deliver]
      exact same s.net i

abbrev Stream := Nat → Event
def world (w : Will) (e : Stream) : Nat → World
  | 0 => boot
  | n+1 => step w (world w e n) (e n)

def Authentic (w : Will) (e : Stream) := ∀ n, available w (world w e n) (e n)
def messages (w : Will) (e : Stream) : Schedule := fun n => project w (world w e n) (e n)

theorem refines (w : Will) (e : Stream) (auth : Authentic w e) (n : Nat) :
    (world w e n).net = atTime (messages w e) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [world, simulation w _ _ (auth n), successor, ← ih]; rfl

theorem agreement (w : Will) (e : Stream) (auth : Authentic w e)
    (n m : Nat) (i j : Peer) (a b : Bool)
    (p : (world w e n).net.reported i = some a)
    (q : (world w e m).net.reported j = some b) : a = b := by
  rw [refines w e auth] at p q
  exact across_time _ n m i j a b p q

theorem ready_stable (w : Will) (s : World) (ev : Event) (i : Peer) (h : s.ready i = true) :
    (step w s ev).ready i = true := by
  cases ev with
  | vote | loss => exact h
  | prepare j | decision j =>
    by_cases eq : j = i
    · subst j
      cases d : s.net.reported i <;> simp [step, applyPeer, react, peer, d, h] <;>
        split <;> rfl
    · simp [step, applyPeer, eq, h]

/-- Any vote retained in the coordinator state was sent by the right peer. -/
theorem provenance (w : Will) (e : Stream) (auth : Authentic w e) (n : Nat) (i : Peer) (v : Bool)
    (recorded : (world w e n).net.coord.ballots i = some v) : w i = v ∧ (world w e n).ready i = true := by
  induction n with
  | zero => cases recorded
  | succ n ih =>
    have h := auth n
    rw [world] at recorded
    cases he : e n with
    | vote j b =>
      rw [world]; rw [he] at h recorded ⊢
      simp only [step,deliver,castVote] at recorded
      split at recorded
      · by_cases hij : i = j
        · subst j
          simp only [ite_true,Option.some.injEq] at recorded
          exact ⟨h.2.trans recorded,h.1⟩
        · exact ih (by simpa [hij] using recorded)
      · exact ih recorded
    | loss | prepare | decision =>
      rw [he] at recorded
      obtain ⟨a,b⟩ := ih recorded
      exact ⟨a, ready_stable w _ _ i b⟩

theorem commits_iff (w : Will) (e : Stream) (auth : Authentic w e)
    (n : Nat) (b : Bool) (hd : (world w e n).net.coord.decision = some b) :
    b = true ↔ ∀ i, w i = true := by
  have hv := (safety (.start :: history (messages w e) n)).1
  change (atTime (messages w e) n).coord.decision = verdict (atTime (messages w e) n).coord.ballots at hv
  rw [← refines w e auth] at hv
  rw [hv] at hd
  unfold verdict at hd
  cases p : (world w e n).net.coord.ballots .P with
  | none => simp [p] at hd
  | some a =>
    cases q : (world w e n).net.coord.ballots .Q with
    | none => simp [p,q] at hd
    | some c =>
      cases r : (world w e n).net.coord.ballots .R with
      | none => simp [p,q,r] at hd
      | some d =>
        have hp := (provenance w e auth n _ _ p).1
        have hq := (provenance w e auth n _ _ q).1
        have hr := (provenance w e auth n _ _ r).1
        have eq : (a && c && d) = b := by simpa [p,q,r] using hd
        rw [← eq]
        simp only [Bool.and_eq_true]
        constructor
        · rintro ⟨⟨ha,hc⟩,hd'⟩ i; cases i <;> simp_all
        · exact fun h => ⟨⟨hp.symm.trans (h _),hq.symm.trans (h _)⟩,hr.symm.trans (h _)⟩

theorem ready_before_decision (w : Will) (e : Stream) (auth : Authentic w e)
    (n : Nat) (b : Bool) (hd : (world w e n).net.coord.decision = some b) (i : Peer) :
    (world w e n).ready i = true := by
  have hv := (safety (.start :: history (messages w e) n)).1
  change (atTime (messages w e) n).coord.decision = verdict (atTime (messages w e) n).coord.ballots at hv
  rw [← refines w e auth] at hv
  rw [hv] at hd
  cases h : (world w e n).net.coord.ballots i with
  | some v => exact (provenance w e auth n i v h).2
  | none =>
    cases i <;> cases p : (world w e n).net.coord.ballots .P <;>
      cases q : (world w e n).net.coord.ballots .Q <;>
      simp_all [verdict]

theorem notification (w : Will) (e : Stream) (auth : Authentic w e)
    (i : Peer) (t : Nat) (b : Bool) (arrived : e t = .decision i b) :
    (world w e (t+1)).net.reported i = some b := by
  have d := auth t
  rw [arrived] at d
  change (world w e t).net.coord.decision = some b at d
  have ok : (!b || w i) = true := by
    cases b with
    | false => rfl
    | true => exact (commits_iff w e auth t true d).mp rfl i
  have r := ready_before_decision w e auth t b d i
  rw [world,arrived]
  simp only [step,applyPeer,ite_true,report_effect,peer,r,ok]
  cases h : (world w e t).net.reported i with
  | none => rfl
  | some c =>
    rw [refines w e auth] at d h
    exact ((safety (.start :: history (messages w e) t)).2 i c h).symm.trans d

def Delivered (e : Stream) := ∀ i, ∃ t b, e t = .decision i b

/-- One authentic decision delivery to each peer suffices. Even if all
subsequent packets are dropped, everyone keeps the right decision. -/
theorem converges (w : Will) (e : Stream) (auth : Authentic w e) (delivery : Delivered e) :
    ∃ n b, (b = true ↔ ∀ i, w i = true) ∧ ∀ m ≥ n,
      (world w e m).net.coord.decision = some b ∧
      ∀ i, (world w e m).net.reported i = some b := by
  obtain ⟨p,b,pd⟩ := delivery .P
  obtain ⟨q,c,qd⟩ := delivery .Q
  obtain ⟨r,d,rd⟩ := delivery .R
  have hp := notification w e auth _ _ _ pd
  have hq := notification w e auth _ _ _ qd
  have hr := notification w e auth _ _ _ rd
  have h := auth p
  rw [pd] at h
  change (world w e p).net.coord.decision = some b at h
  have cq := agreement w e auth _ _ _ _ _ _ hq hp
  have dr := agreement w e auth _ _ _ _ _ _ hr hp
  subst c; subst d
  refine ⟨max p (max q r) + 1, b, commits_iff w e auth p b h, ?_⟩
  intro m hm
  rw [refines w e auth] at hp hq hr h ⊢
  refine ⟨decision_forever _ _ _ h m (by omega), ?_⟩
  intro i
  cases i with
  | P => exact report_forever _ _ _ _ hp m (by omega)
  | Q => exact report_forever _ _ _ _ hq m (by omega)
  | R => exact report_forever _ _ _ _ hr m (by omega)

/-- An external session key isolates concurrent instances. It is absent from
the two-byte format. Loss is also the local stutter step. -/
def demux (trace : Nat → Nat × Event) (id : Nat) : Stream :=
  fun t => if (trace t).1 = id then (trace t).2 else .loss

theorem sessions (w : Nat → Will) (trace : Nat → Nat × Event)
    (auth : ∀ id, Authentic (w id) (demux trace id)) (id : Nat) :
    let s := world (w id) (demux trace id)
    ∀ n m i j a b, (s n).net.reported i = some a → (s m).net.reported j = some b → a = b :=
  agreement _ _ (auth id)

end RV2Lean.Protocol.Wire
