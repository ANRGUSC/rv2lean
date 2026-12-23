import GatewayFIFO
import GatewayQueueScenario

/-! Lift physical slot order to the actual byte sequences at admission and
parser entry. Assumptions refer only to local memory observations. In
particular the caller need not provide a push/pop matching or a ledger. -/
namespace GatewayPayload
open RV2Lean GatewayQueueLocal GatewayFIFO GatewayLedger

abbrev Bytes := List Nat
abbrev Record := Nat × Bytes

def readBytes (b : C3.Board) (p n : Nat) : Option Bytes :=
  (List.range n).mapM fun i => C3.load b (p+i) 1

/-- Works for inline and allocated strings. No use of a null terminator. -/
def payload (b : C3.Board) (slot : Nat) : Option Bytes := do
  let ptr ← C3.load b slot 4
  let len ← C3.load b (slot+4) 4
  readBytes b ptr len

def reader (parser : C3.Board) (sp : Nat) : Option Bytes := do
  let ptr ← C3.load parser (sp+104) 4
  let limit ← C3.load parser (sp+108) 4
  guard (ptr < limit)
  readBytes parser ptr (limit-ptr)

/-- Contract on the reader window only. The parser must see the object
selected by the slot and its unmodified bytes. The result is derived from
the stack range, irrespective of any earlier admissions. -/
structure ReaderAt (b parser : C3.Board) (slot sp ptr len : Nat) : Prop where
  caller : C3Segments.run [GatewayQueueScenario.parserCaller]
    (GatewayQueueScenario.setRegs b 0x420540d6 fun r => if r = 2 then sp else 0)
    (List.replicate 24 .run) = some parser
  entry : parser.cpu.pc = GatewayQueueScenario.parserEntry
  dataPtr : C3.load b slot 4 = some ptr
  size : C3.load b (slot+4) 4 = some len
  nonempty : 0 < len
  first : C3.load parser (sp+104) 4 = some ptr
  limit : C3.load parser (sp+108) 4 = some (ptr+len)
  bytes : readBytes parser ptr len = readBytes b ptr len

theorem ReaderAt.exact {b parser slot sp ptr len} (h : ReaderAt b parser slot sp ptr len) :
    reader parser sp = payload b slot := by
  simp [reader, payload, h.dataPtr, h.size, h.first, h.limit, h.nonempty, guard, h.bytes]

def tag (b : C3.Board) (p : Nat) : Record := (p, (payload b p).getD [])

/-- Only still-live slots require protection across an action. The popped
slot can already have been destroyed by the time the cursor is stored. -/
def Protect (b out : C3.Board) (e : Event Nat) : Prop :=
  ∀ lo hi, cursors b lo hi → ∀ p, lo ≤ p → p < hi → p % 24 = lo % 24 → e ≠ .pop p →
    payload out p = payload b p

private theorem aligned {lo xs hi} (qslots : Span lo xs hi) (p : Nat) (hp : p ∈ xs) :
    p % 24 = lo % 24 := by
  induction qslots with
  | nil => simp at hp
  | cons _ ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · have := ih hp
      omega

inductive Sample (b out : C3.Board) :
    Event Nat → List Record → List Record → Prop
  | push {slot bytes} (actual : payload out slot = some bytes) (nonempty : bytes ≠ []) :
    Sample b out (.push slot) [(slot,bytes)] []
  | pop {slot parser sp ptr len bytes} (atReader : ReaderAt b parser slot sp ptr len)
      (actual : reader parser sp = some bytes) :
    Sample b out (.pop slot) [] [(slot,bytes)]
  | reject {why} : Sample b out (.reject why) [] []
  | classify {slot result} : Sample b out (.outcome slot result) [] []

private theorem preserve {origin b active s e out ins outs t}
    (rel : Represents origin b active s)
    (frame : Protect b out e) (obs : Sample b out e ins outs)
    (hs : step s e = some t) :
    outs ++ t.pending.map (tag out) = s.pending.map (tag b) ++ ins := by
  obtain ⟨lo, hi, cursor, _, _, queue⟩ := rel.layout
  have keep (p : Nat) (hp : p ∈ s.pending) (ne : e ≠ .pop p) : tag out p = tag b p := by
    have bounds := queue.bounds.2 p hp
    unfold tag
    rw [frame lo hi cursor p bounds.1 bounds.2 (aligned queue p hp) ne]
  cases obs with
  | push actual _ =>
    simp only [step, Option.some.injEq] at hs
    subst t
    have same := List.map_congr_left (l := s.pending) (fun p hp => keep p hp (by simp))
    simp only [List.nil_append, List.map_append, same, List.map_cons, List.map_nil]
    simp [tag, actual]
  | pop h actual =>
    cases hx : s.pending with
    | nil => simp [step, hx] at hs
    | cons x xs =>
      simp [step, hx] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have same : xs.map (tag out) = xs.map (tag b) := by
        apply List.map_congr_left
        intro p hp
        apply keep p (by simp [hx, hp])
        have distinct := queue.fresh
        rw [hx, List.nodup_cons] at distinct
        intro he
        cases he
        exact distinct.1 hp
      have seen := h.exact.symm.trans actual
      simp only [List.map_cons, List.append_nil, List.cons_append, List.nil_append, same]
      simp [tag, seen]
  | reject =>
    simp [step] at hs
    subst t
    exact List.map_congr_left (fun p hp => keep p hp (by simp)) |>.trans (List.append_nil _).symm
  | classify =>
    cases hx : s.inflight with
    | nil => simp [step, hx] at hs
    | cons x xs =>
      simp [step, hx] at hs
      obtain ⟨_, rfl⟩ := hs
      exact List.map_congr_left (fun p hp => keep p hp (by simp)) |>.trans (List.append_nil _).symm

inductive Observations : C3.Board → Option Nat → List (Event Nat) → C3.Board →
    Option Nat → List Record → List Record → Prop
  | stop {b active} : Observations b active [] b active [] []
  | more {b active e mid nextActive es out last i o ins outs} :
    Action b active e mid nextActive → Protect b mid e → Sample b mid e i o →
    Observations mid nextActive es out last ins outs →
    Observations b active (e :: es) out last (i ++ ins) (o ++ outs)

theorem transfer {origin b active s es out last ins outs}
    (rel : Represents origin b active s)
    (path : Observations b active es out last ins outs) :
    ∃ t, run s es = some t ∧ Represents origin out last t ∧
      outs ++ t.pending.map (tag out) = s.pending.map (tag b) ++ ins := by
  induction path generalizing s with
  | stop => exact ⟨s, rfl, rel, by simp⟩
  | more a frame obs _ ih =>
    obtain ⟨m, he, rep⟩ := advance rel a
    obtain ⟨t, hr, final, tail⟩ := ih rep
    refine ⟨t, by simp [run, he, hr], final, ?_⟩
    rw [List.append_assoc, tail, ← List.append_assoc, preserve rel frame obs he, List.append_assoc]

/-- The left list is read at the parser ABI, the right list from actual
post-construction memory. Their elements contain both occurrence and bytes. -/
theorem bytes_fifo {origin b es out last ins outs} (init : cursors b origin origin)
    (path : Observations b none es out last ins outs) :
    ∃ t, run {} es = some t ∧ coherent t ∧ t.pushed.Nodup ∧
      outs ++ t.pending.map (tag out) = ins := by
  have start : Represents origin b none {} :=
    ⟨⟨origin, origin, init, .nil _, .nil _, .nil _⟩, rfl⟩
  obtain ⟨t, executed, rel, eq⟩ := transfer start path
  obtain ⟨_, _, _, allSlots, _⟩ := rel.layout
  exact ⟨t, executed, order_and_accounting es t executed, allSlots.fresh, eq⟩

end GatewayPayload
