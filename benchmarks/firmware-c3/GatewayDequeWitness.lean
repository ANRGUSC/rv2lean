import GatewayDeque
import GatewayEdge

/-! Instantiate the stable-map theorem from independent snapshots of both
iterators after each compiled operation, including both block switches. -/
namespace GatewayDequeWitness
open GatewayDeque GatewayEdge GatewayQueueLocal RV2Lean
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def blocks (link : Nat) := if link = node then oldBlock else newBlock
def first : Pos := ⟨node,20⟩
def second := first.succ
def finish := second.succ

theorem descending : second.slot blocks < first.slot blocks := by decide

private theorem frame {b c p i} (l : At blocks b p i) (r : At blocks c p i) : Frame b c p := by
  intro a lower upper aligned
  have h : a = p ∨ a = p+4 ∨ a = p+8 ∨ a = p+12 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact r.cur.trans l.cur.symm
  · exact r.first.trans l.first.symm
  · exact r.last.trans l.last.symm
  · exact r.node.trans l.node.symm

private theorem cross {b c p} (a : At blocks c p second) : Moved blocks b c p first :=
  .boundary rfl a.cur a.first a.last a.node

private theorem withinBlock {b c p} (l : At blocks b p second) (r : At blocks c p finish) :
    Moved blocks b c p second := by
  refine .internal (by decide) r.cur ?_
  intro a lower upper aligned
  have h : a = p+4 ∨ a = p+8 ∨ a = p+12 := by omega
  rcases h with rfl | rfl | rfl
  · exact r.first.trans l.first.symm
  · exact r.last.trans l.last.symm
  · exact r.node.trans l.node.symm

def view (i : Pos) := [some (i.slot blocks), some (blocks i.link),
                        some (blocks i.link + 504), some i.link]

private theorem atPos {b p i} (idx : i.index < 21) (h : fields b p = view i) :
    At blocks b p i := by
  simp only [fields, view, List.cons.injEq, and_true] at h
  exact ⟨idx, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

private theorem extract {ob : Option C3.Board} {pc : Nat} {i j : Pos}
    (li : i.index < 21) (lj : j.index < 21)
    (h : ob.map snapshot = some (pc,view i,view j)) :
    ∃ b, ob = some b ∧ At blocks b (q+8) i ∧ At blocks b (q+24) j := by
  cases ob with
  | none => contradiction
  | some b =>
    simp only [Option.map_some, snapshot, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨b, rfl, atPos li h.2.1, atPos lj h.2.2⟩

theorem bothAdmissions : twice.map snapshot =
    some (0x42055562, oldFields, newFields 24) := by decide +kernel

def path : List (GatewayLedger.Event Pos) := [.push first,.push second,.pop first,.pop second]

theorem compiledCrossing :
    ∃ out, drained = some out ∧ History blocks edgeBoard path out ∧
      ∃ t, GatewayLedger.run {} path = some t ∧ GatewayLedger.coherent t ∧
        t.pushed.Nodup ∧ t.removed = [first,second] ∧ t.pending = [] ∧
        Layout blocks first out t := by
  have lo : At blocks edgeBoard (q+8) first := atPos (by decide) rfl
  have hi : At blocks edgeBoard (q+24) first := atPos (by decide) rfl
  obtain ⟨one, _, a, b⟩ := extract (i:=first) (j:=second) (by decide) (by decide) linkedPushCrossesBlock
  obtain ⟨two, _, c, d⟩ := extract (i:=first) (j:=finish) (by decide) (by decide) bothAdmissions
  obtain ⟨three, _, e, f⟩ := extract (i:=second) (j:=finish) (by decide) (by decide) linkedPopCrossesBlock
  obtain ⟨out, done, g, k⟩ := extract (i:=finish) (j:=finish) (by decide) (by decide) secondPopEmptiesLowerBlock
  have trace : History blocks edgeBoard path out :=
    .more (.enqueue hi (cross b) (frame lo a))
      (.more (.enqueue b (withinBlock b d) (frame a c))
        (.more (.dequeue c d (by decide) (cross e) (frame d f))
          (.more (.dequeue e f (by decide) (withinBlock e g) (frame f k)) .stop)))
  obtain ⟨t, ran, coherent, fresh, layout⟩ := across_blocks lo hi trace
  have ht : GatewayLedger.run {} path = some
      {pushed := [first,second], removed := [first,second], inflight := [first,second]} := by decide
  obtain rfl := Option.some.inj (ran.symm.trans ht)
  exact ⟨out, done, trace, _, ran, coherent, fresh, rfl, rfl, layout⟩
end GatewayDequeWitness
