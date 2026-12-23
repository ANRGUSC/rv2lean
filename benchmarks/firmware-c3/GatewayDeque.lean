import GatewayFIFO

/-!
FIFO over a stable deque map. A physical address can decrease or be reused
after free. The occurrence ID combines the map entry address and the ordinal
within that block. This theorem ends when the map itself moves. Slot order
is derived from local iterator movements, never an input ledger verdict.
-/
namespace GatewayDeque
open RV2Lean GatewayLedger GatewayQueueLocal

structure Pos where
  link : Nat
  index : Nat
  deriving DecidableEq, Repr

def Pos.rank (i : Pos) := 21*i.link + 4*i.index

def Pos.succ (i : Pos) : Pos :=
  if i.index = 20 then ⟨i.link+4,0⟩ else ⟨i.link,i.index+1⟩

theorem Pos.progress (i : Pos) : i.succ.rank = i.rank + 4 := by
  unfold succ rank
  split <;> simp only <;> omega

/-- One immutable assignment per map entry in the observed interval.
Entries need only exist in memory while the corresponding block is live. -/
abbrev Blocks := Nat → Nat

def Pos.slot (i : Pos) (blocks : Blocks) := blocks i.link + 24*i.index

structure At (blocks : Blocks) (b : C3.Board) (p : Nat) (i : Pos) : Prop where
  valid : i.index < 21
  cur : C3.load b p 4 = some (i.slot blocks)
  first : C3.load b (p+4) 4 = some (blocks i.link)
  last : C3.load b (p+8) 4 = some (blocks i.link+504)
  node : C3.load b (p+12) 4 = some i.link

theorem At.unique {blocks b p i j} (a : At blocks b p i) (d : At blocks b p j) : i = j := by
  have link := Option.some.inj (a.node.symm.trans d.node)
  have slot := Option.some.inj (a.cur.symm.trans d.cur)
  unfold Pos.slot at slot
  rw [link] at slot
  have hi : i.index = j.index := by omega
  cases i; cases j; simp_all

def Frame (b out : C3.Board) (p : Nat) :=
  ∀ a, p ≤ a → a+4 ≤ p+16 → (a-p)%4 = 0 → C3.load out a 4 = C3.load b a 4

theorem At.keep {blocks b p i out} (a : At blocks b p i) (f : Frame b out p) :
    At blocks out p i :=
  ⟨a.valid, (f p (by omega) (by omega) (by omega)).trans a.cur,
    (f (p+4) (by omega) (by omega) (by omega)).trans a.first,
    (f (p+8) (by omega) (by omega) (by omega)).trans a.last,
    (f (p+12) (by omega) (by omega) (by omega)).trans a.node⟩

/-- Primitive byte effects. Only the final slot takes the second arm. -/
inductive Moved (blocks : Blocks) (b out : C3.Board) (p : Nat) (i : Pos) : Prop
  | internal (notLast : i.index < 20)
      (stored : C3.load out p 4 = some (i.slot blocks + 24))
      (frame : ∀ a, p+4 ≤ a → a+4 ≤ p+16 → (a-p)%4 = 0 → C3.load out a 4 = C3.load b a 4)
  | boundary (edge : i.index = 20)
      (newCur : C3.load out p 4 = some (blocks (i.link+4)))
      (newFirst : C3.load out (p+4) 4 = some (blocks (i.link+4)))
      (newLast : C3.load out (p+8) 4 = some (blocks (i.link+4) + 504))
      (newNode : C3.load out (p+12) 4 = some (i.link+4))

theorem Moved.next {blocks b out p i} (m : Moved blocks b out p i) (a : At blocks b p i) :
    At blocks out p i.succ := by
  cases m with
  | internal h cur f =>
    rw [Pos.succ, ite_eq_right (by omega)]
    refine ⟨by dsimp; omega, ?_, (f (p+4) (by omega) (by omega) (by omega)).trans a.first,
      (f (p+8) (by omega) (by omega) (by omega)).trans a.last, (f (p+12) (by omega) (by omega) (by omega)).trans a.node⟩
    simpa [Pos.slot, Nat.mul_add, Nat.add_assoc] using cur
  | boundary h cur first last node =>
    rw [Pos.succ, ite_eq_left h]
    exact ⟨by simp, by simpa [Pos.slot] using cur, first, last, node⟩

inductive Segment : Pos → List Pos → Pos → Prop
  | nil (i) : Segment i [] i
  | cons {i xs j} : Segment i.succ xs j → Segment i (i::xs) j

theorem Segment.snoc {i xs j} (s : Segment i xs j) : Segment i (xs ++ [j]) j.succ := by
  induction s with
  | nil => exact .cons (.nil _)
  | cons _ ih => exact .cons ih

theorem Segment.lower {i xs j} (s : Segment i xs j) :
    ∀ k ∈ xs, i.rank ≤ k.rank := by
  induction s with
  | nil => simp
  | @cons i _ _ _ ih =>
    intro k h
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_refl _
    · have := ih k h
      rw [Pos.progress] at this
      omega

theorem Segment.fresh {i xs j} (s : Segment i xs j) : xs.Nodup := by
  induction s with
  | nil => exact .nil
  | cons s ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro h
    have bad := s.lower _ h
    rw [Pos.progress] at bad
    omega

inductive Effect (blocks : Blocks) (b out : C3.Board) : Event Pos → Prop
  | enqueue {i} (atEnd : At blocks b (q+24) i) (changed : Moved blocks b out (q+24) i)
      (other : Frame b out (q+8)) : Effect blocks b out (.push i)
  | dequeue {i j} (atFront : At blocks b (q+8) i) (atEnd : At blocks b (q+24) j)
      (nonempty : i ≠ j) (changed : Moved blocks b out (q+8) i)
      (other : Frame b out (q+24)) : Effect blocks b out (.pop i)
  | reject {why} (front : Frame b out (q+8)) (back : Frame b out (q+24)) :
      Effect blocks b out (.reject why)

def Layout (blocks : Blocks) (start : Pos) (b : C3.Board) (s : Ledger Pos) :=
  ∃ i j, At blocks b (q+8) i ∧ At blocks b (q+24) j ∧
    Segment start s.pushed j ∧ Segment start s.removed i ∧ Segment i s.pending j

theorem advance {blocks start b s out e} (h : Layout blocks start b s)
    (a : Effect blocks b out e) : ∃ t, step s e = some t ∧ Layout blocks start out t := by
  obtain ⟨i, j, lo, hi, pushes, pops, resident⟩ := h
  cases a with
  | enqueue atEnd moved frame =>
    obtain rfl := hi.unique atEnd
    exact ⟨_, rfl, _, _, lo.keep frame, moved.next hi, pushes.snoc, pops, resident.snoc⟩
  | dequeue atFront atEnd nonempty moved frame =>
    obtain rfl := lo.unique atFront
    obtain rfl := hi.unique atEnd
    cases hp : s.pending with
    | nil =>
      rw [hp] at resident
      cases resident
      exact False.elim (nonempty rfl)
    | cons x xs =>
      rw [hp] at resident
      cases resident with
      | cons rest =>
        refine ⟨{s with pending := xs, removed := s.removed ++ [i], inflight := s.inflight ++ [i]},
          ?_, _, _, moved.next lo, hi.keep frame, pushes, pops.snoc, rest⟩
        simp [step, hp]
  | reject f g =>
    exact ⟨_, rfl, _, _, lo.keep f, hi.keep g, pushes, pops, resident⟩

/-- Projection onto cursor actions. Dispatch is deliberately absent. -/
inductive History (blocks : Blocks) : C3.Board → List (Event Pos) → C3.Board → Prop
  | stop {b} : History blocks b [] b
  | handoff {b c es out} : Frame b c (q+8) → Frame b c (q+24) →
    History blocks c es out → History blocks b es out
  | more {b e c es out} : Effect blocks b c e → History blocks c es out → History blocks b (e::es) out

theorem simulate {blocks start b s out es} (initial : Layout blocks start b s)
    (path : History blocks b es out) :
    ∃ t, run s es = some t ∧ Layout blocks start out t := by
  induction path generalizing s with
  | stop => exact ⟨s,rfl,initial⟩
  | handoff f g _ ih =>
    obtain ⟨i, j, lo, hi, slots⟩ := initial
    exact ih ⟨i, j, lo.keep f, hi.keep g, slots⟩
  | more a _ ih =>
    obtain ⟨m,h,hm⟩ := advance initial a
    obtain ⟨t,hr,ht⟩ := ih hm
    exact ⟨t,by simp [run,h,hr],ht⟩

theorem across_blocks {blocks start b out es}
    (front : At blocks b (q+8) start) (back : At blocks b (q+24) start)
    (path : History blocks b es out) :
    ∃ t, run {} es = some t ∧ coherent t ∧ t.pushed.Nodup ∧ Layout blocks start out t := by
  have initial : Layout blocks start b {} := ⟨_, _, front, back, .nil _, .nil _, .nil _⟩
  obtain ⟨t,h,layout⟩ := simulate initial path
  have copy := layout
  obtain ⟨_,_,_,_,allSlots,_⟩ := copy
  exact ⟨t,h,order_and_accounting es t h, allSlots.fresh, layout⟩
end GatewayDeque
