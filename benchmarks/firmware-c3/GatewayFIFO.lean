import GatewayLedger
import GatewayPopCommit

/-!
Same-block FIFO refinement. A history contains machine runs of both cursor commits.
No successful ledger evaluation or post-commit cursor value is a premise.
Slot addresses are occurrence identifiers only while advancing without reuse.
-/
namespace GatewayFIFO
open RV2Lean Machine.RiscV GatewayQueueLocal GatewayPopCommit GatewayLedger

/-- Consecutive physical slots in [lo, hi). -/
inductive Span : Nat → List Nat → Nat → Prop
  | nil (p) : Span p [] p
  | cons {p xs endp} : Span (p+24) xs endp → Span p (p :: xs) endp

theorem Span.snoc {p xs endp} (h : Span p xs endp) :
    Span p (xs ++ [endp]) (endp+24) := by
  induction h with
  | nil => exact .cons (.nil _)
  | cons _ ih => exact .cons ih

theorem Span.bounds {p xs endp} (h : Span p xs endp) :
    endp = p + 24 * xs.length ∧ ∀ x ∈ xs, p ≤ x ∧ x < endp := by
  induction h with
  | nil => simp
  | cons _ ih =>
    constructor
    · rw [List.length_cons, Nat.mul_add]
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := ih.2 x hx
        omega

theorem Span.fresh {p xs endp} (h : Span p xs endp) : xs.Nodup := by
  induction h with
  | nil => exact .nil
  | cons h ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hx
    have := h.bounds.2 _ hx
    omega

def cursors (b : C3.Board) (lo hi : Nat) :=
  C3.load b (q+8) 4 = some lo ∧ C3.load b (q+24) 4 = some hi

/-- Between linearization points the caller, parser and scheduler may change
registers and memory, but must leave both cursor words alone. -/
def stable (b c : C3.Board) :=
  C3.load c (q+8) 4 = C3.load b (q+8) 4 ∧ C3.load c (q+24) 4 = C3.load b (q+24) 4

def ready (b : C3.Board) := (!b.cpu.halted && b.cpu.trap.isNone) = true

/-- The input is a set of physical observations. The one eligible drainer
retains its active slot until classification. Producers need no arrival order.
The guards are independently checkable machine preconditions. In particular
the copy and dispose calls must return on this arm. -/
inductive Action : C3.Board → Option Nat → Event Nat → C3.Board → Option Nat → Prop
  | push {b c out active slot}
      (frame : stable b c) (site : c.cpu.pc = 0x4205555c) (live : ready c)
      (base : addr c.cpu 8 24 = q+24)
      (dest : C3.load c (q+24) 4 = some slot)
      (writeable : C3.mapped c (q+24) 4 true = true)
      (room : slot + 24 < modulus)
      (exec : C3.run pushPostCopy c [.run,.run,.run] = some out) :
      Action b active (.push slot) out active
  | pop {b c out slot finish ra}
      (frame : stable b c) (site : c.cpu.pc = 0x42051e6c) (live : ready c)
      (base : addr c.cpu 8 8 = q+8)
      (source : C3.load c (q+8) 4 = some slot)
      (last : C3.load c (q+24) 4 = some finish)
      (nonempty : slot < finish)
      (writeable : C3.mapped c (q+8) 4 true = true)
      (room : slot + 24 < modulus)
      (saved : C3.load c (addr c.cpu 2 12) 4 = some ra)
      (exec : C3.run GatewayQueueLocal.pop c [.run,.run,.run,.run] = some out) :
      Action b none (.pop slot) out (some slot)
  | reject {b out active why} (frame : stable b out)
      (empty : why = .emptyDrain → C3.load b (q+8) 4 = C3.load b (q+24) 4) :
      Action b active (.reject why) out active
  | classify {b out slot result} (frame : stable b out) :
      Action b (some slot) (.outcome slot result) out none

structure Represents (origin : Nat) (b : C3.Board) (active : Option Nat)
    (s : Ledger Nat) : Prop where
  layout : ∃ lo hi, cursors b lo hi ∧ Span origin s.pushed hi ∧
    Span origin s.removed lo ∧ Span lo s.pending hi
  busy : s.inflight = active.toList

theorem advance {origin b active s e out nextActive}
    (h : Represents origin b active s) (a : Action b active e out nextActive) :
    ∃ t, GatewayLedger.step s e = some t ∧ Represents origin out nextActive t := by
  obtain ⟨⟨lo, hi, ⟨hl, hh⟩, pushes, pops, resident⟩, busy⟩ := h
  cases a with
  | push frame site live base dest writable room exec =>
    rename_i c slot
    have eq : hi = slot := Option.some.inj ((frame.2.trans hh).symm.trans dest)
    subst slot
    obtain ⟨v, run, _, newHi, sameLo, _⟩ :=
      postCopyCommitLoads c site live base hi dest writable (by omega)
    have ev := Option.some.inj (run.symm.trans exec)
    subst out
    rw [incValue_eq hi (by omega), mask, Nat.mod_eq_of_lt room] at newHi
    exact ⟨_, rfl, ⟨⟨lo, hi+24, ⟨sameLo.trans (frame.1.trans hl), newHi⟩,
      pushes.snoc, pops, resident.snoc⟩, busy⟩⟩
  | pop frame site live base source last nonempty writable room saved exec =>
    rename_i c slot finish ra
    have eq : lo = slot := Option.some.inj ((frame.1.trans hl).symm.trans source)
    have eq' : hi = finish := Option.some.inj ((frame.2.trans hh).symm.trans last)
    subst slot
    subst finish
    obtain ⟨v, run, _, newLo, sameHi, _⟩ :=
      postDisposeCommit c site live base lo source writable (by omega) ra saved
    have ev := Option.some.inj (run.symm.trans exec)
    subst out
    rw [incValue_eq lo (by omega), mask, Nat.mod_eq_of_lt room] at newLo
    cases hp : s.pending with
    | nil =>
      rw [hp] at resident
      cases resident
      omega
    | cons x xs =>
      rw [hp] at resident
      cases resident with
      | cons rest =>
        refine ⟨{s with pending := xs, removed := s.removed ++ [lo], inflight := s.inflight ++ [lo]},
          by simp [GatewayLedger.step, hp], ⟨⟨lo+24, hi, ⟨newLo, sameHi.trans last⟩,
          pushes, pops.snoc, rest⟩, ?_⟩⟩
        simp [busy]
  | reject frame _ =>
    exact ⟨_, rfl, ⟨⟨lo, hi, ⟨frame.1.trans hl, frame.2.trans hh⟩, pushes, pops, resident⟩,
      busy⟩⟩
  | classify frame =>
    rename_i slot result
    exact ⟨{s with inflight := [], classified := s.classified ++ [(slot,result)]},
      by simp [GatewayLedger.step, busy],
      ⟨⟨lo, hi, ⟨frame.1.trans hl, frame.2.trans hh⟩, pushes, pops, resident⟩, rfl⟩⟩

inductive History : C3.Board → Option Nat → List (Event Nat) → C3.Board → Option Nat → Prop
  | stop {b active} : History b active [] b active
  | more {b active e mid nextActive es out last} :
    Action b active e mid nextActive → History mid nextActive es out last →
    History b active (e :: es) out last

theorem simulate {origin b active s es out last} (h : Represents origin b active s)
    (path : History b active es out last) :
    ∃ t, GatewayLedger.run s es = some t ∧ Represents origin out last t := by
  induction path generalizing s with
  | stop => exact ⟨s, rfl, h⟩
  | more a _ ih =>
    obtain ⟨mid, stepEq, rel⟩ := advance h a
    obtain ⟨t, he, final⟩ := ih rel
    exact ⟨t, by simp [GatewayLedger.run, stepEq, he], final⟩

/-- A physical prefix need never be drained. Its resident order and unique
occurrence IDs are consequences of the actual stores, even for equal strings. -/
theorem compiled_fifo {origin b es out last} (init : cursors b origin origin)
    (path : History b none es out last) :
    ∃ t, GatewayLedger.run {} es = some t ∧ coherent t ∧ t.pushed.Nodup ∧
      Represents origin out last t := by
  have start : Represents origin b none {} :=
    ⟨⟨origin, origin, init, .nil _, .nil _, .nil _⟩, rfl⟩
  obtain ⟨t, executed, rel⟩ := simulate start path
  obtain ⟨_, _, _, allSlots, _⟩ := rel.layout
  exact ⟨t, executed, order_and_accounting es t executed, allSlots.fresh, rel⟩

end GatewayFIFO
