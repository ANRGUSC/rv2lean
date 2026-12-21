import GatewayExecution
import GatewayPayload
import GatewayOrderedDispatch

/-!
A physical queue view that survives map growth and recentering. Map addresses
are local coordinates. All copied links are checked in RAM at both ends
of the external copy. The target can be below, above, or inside the source.
No old address is used as a permanent occurrence identifier.
-/
namespace GatewayRelocation
open RV2Lean Machine.RiscV GatewayQueueLocal GatewayDeque GatewayLedger
open GatewayEdgeCommit GatewayEdgeCommit.MapUpdate

def move (src dst : Nat) (i : Pos) : Pos :=
  ⟨dst + (i.link - src), i.index⟩

theorem nondecreasing {i xs j} (s : Segment i xs j) : i.link ≤ j.link := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons _ ih =>
    apply Nat.le_trans _ ih
    unfold Pos.succ
    split <;> simp

theorem shift {i xs j src dst} (s : Segment i xs j) (low : src ≤ i.link) :
    Segment (move src dst i) (xs.map (move src dst)) (move src dst j) := by
  induction s with
  | nil => exact .nil _
  | @cons i xs j rest ih =>
    have start : src ≤ i.succ.link := by unfold Pos.succ; split <;> simp <;> omega
    have next : (move src dst i).succ = move src dst i.succ := by
      simp only [Pos.succ, move]
      by_cases e : i.index = 20 <;> simp [e] <;> omega
    exact .cons (next.symm ▸ ih start)

theorem interval {i xs j} (s : Segment i xs j) {p : Pos} (mem : p ∈ xs) :
    i.link ≤ p.link ∧ p.link ≤ j.link ∧ i.rank ≤ p.rank ∧ p.rank < j.rank := by
  have rank : ∀ {a ys z}, Segment a ys z → a.rank ≤ z.rank := by
    intro a ys z h
    induction h with
    | nil => omega
    | cons _ ih => rw [Pos.progress] at ih; omega
  induction s with
  | nil => simp at mem
  | @cons a ys z tail ih =>
    have next : a.link ≤ a.succ.link := by unfold Pos.succ; split <;> simp
    have last := nondecreasing tail
    have lt := rank tail
    rw [Pos.progress] at lt
    rcases List.mem_cons.mp mem with rfl | other
    · exact ⟨by omega,by omega,by omega,by omega⟩
    · obtain ⟨l,r,u,v⟩ := ih other
      rw [Pos.progress] at u
      exact ⟨by omega,r,by omega,v⟩

/-- The copied region is a relation on addresses and memory loads.
In particular, the two maps need not agree on any non-live entry. -/
structure Copy (m n : Blocks) (b c : C3.Board) (i j : Pos) (dst : Nat) : Prop where
  front : Frame b c (q+8)
  back : Frame b c (q+24)
  oldWords : ∀ p, i.link ≤ p → p ≤ j.link → (p-i.link)%4 = 0 →
    C3.load b p 4 = some (m p)
  newWords : ∀ p, i.link ≤ p → p ≤ j.link → (p-i.link)%4 = 0 →
    C3.load c (dst+(p-i.link)) 4 = some (n (dst+(p-i.link)))
  copied : ∀ p, i.link ≤ p → p ≤ j.link → (p-i.link)%4 = 0 →
    C3.load c (dst+(p-i.link)) 4 = C3.load b p 4

theorem aligned {i xs j} (s : Segment i xs j) :
    (j.link-i.link)%4 = 0 ∧ ∀ p ∈ xs, (p.link-i.link)%4 = 0 := by
  induction s with
  | nil => simp
  | @cons a ys z tail ih =>
    have step : a.succ.link = a.link ∨ a.succ.link = a.link+4 := by
      unfold Pos.succ; split <;> simp
    have high := nondecreasing tail
    constructor
    · omega
    · intro p h
      rcases List.mem_cons.mp h with rfl|mem
      · simp
      · have := ih.2 _ mem
        have h' := (interval tail mem).1
        omega

theorem Copy.equal {m n b c i j dst} (cp : Copy m n b c i j dst)
    {p} (lo : i.link ≤ p) (hi : p ≤ j.link) (align : (p-i.link)%4 = 0) :
    n (dst+(p-i.link)) = m p :=
  Option.some.inj ((cp.newWords p lo hi align).symm.trans
    ((cp.copied p lo hi align).trans (cp.oldWords p lo hi align)))

/-- A finite physical queue, observed in live slot order. -/
def Resident (m : Blocks) (b : C3.Board) (slots : List Nat) : Prop :=
  ∃ i j xs, At m b (q+8) i ∧ At m b (q+24) j ∧ Segment i xs j ∧
    xs.map (fun p => p.slot m) = slots

structure Rebase (m n : Blocks) (b out : C3.Board) (i j : Pos) (dst : Nat)
    (c : C3.Board) : Prop where
  lo : At m b (q+8) i
  hi : At m b (q+24) j
  copy : Copy m n b c i j dst
  inputs : Inputs c dst (j.link-i.link) (m i.link) (m j.link)
  update : C3.run GatewayEdge.pushAux c (List.replicate 11 .run) = some out

private theorem transfer {m n b c p i src dst}
    (atOld : At m b p i)
    (same : n (dst+(i.link-src)) = m i.link)
    (hw : Relinked b c p (dst+(i.link-src)) (m i.link)) :
    At n c p (move src dst i) := by
  refine ⟨atOld.valid,hw.1.trans ?_,?_,?_,hw.2.2.2⟩
  · simpa [move, Pos.slot,same] using atOld.cur
  · simpa [move,same] using hw.2.1
  · simpa [move,same] using hw.2.2.1

/-- Derive equality of *every* live slot from the copied pointers and the
linked join, rather than treating slot preservation as an assumption. -/
theorem rebase {m n b out i j dst c slots}
    (a : Rebase m n b out i j dst c) (before : Resident m b slots) :
    Resident n out slots ∧ out.cpu.pc = 0x42052776 ∧
      ∀ p w, p+w ≤ q+8 ∨ q+40 ≤ p → C3.load out p w = C3.load c p w := by
  obtain ⟨lo,hi,xs,l,r,s,h⟩ := before
  obtain rfl := a.lo.unique l
  obtain rfl := a.hi.unique r
  obtain ⟨u,run,pc,front,back,away⟩ := compiled a.inputs
  obtain rfl := Option.some.inj (run.symm.trans a.update)
  have le := nondecreasing s
  have align := aligned s
  have copy := a.copy
  have first := copy.equal (Nat.le_refl _) le (by simp)
  have last := copy.equal le (Nat.le_refl _) align.1
  have f : At n u (q+8) (move i.link dst i) := by
    apply transfer (l.keep copy.front) first
    simpa using front
  have g : At n u (q+24) (move i.link dst j) := transfer (r.keep copy.back) last back
  refine ⟨⟨_,_,_,f,g,shift s (Nat.le_refl _),?_⟩,pc,away⟩
  rw [List.map_map,← h]
  apply List.map_congr_left
  intro p hp
  have bounds := interval s hp
  exact congrArg (fun v => v+24*p.index) (copy.equal bounds.1 bounds.2.1 (align.2 _ hp))

#print axioms rebase
end GatewayRelocation
