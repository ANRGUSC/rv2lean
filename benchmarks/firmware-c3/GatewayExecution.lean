import GatewayDequeMachine
import GatewayEdgeGuard

/-!
From compiled branch and store windows to FIFO for arbitrary finite cursor
histories. At a call gap, the environment supplies the corresponding return
site, readable stack, map entry and a frame for both iterators. These are
local obligations, with no assumptions about the abstract order of records.
-/
namespace GatewayExecution
open RV2Lean Machine.RiscV GatewayQueueLocal GatewayQueueScenario GatewayEdge
open GatewayDeque GatewayEdgeCommit GatewayLedger

/-- The possible continuations are indexed by the actual branch target.
The selected block number is read from the map, never from a ledger. -/
inductive PushReturn (m : Blocks) (i : Pos) (c out : C3.Board) : Nat → Prop
  | ordinary (pc : c.cpu.pc = 0x4205555c) (base : addr c.cpu 8 24 = q+24)
      (w : C3.mapped c (q+24) 4 true = true)
      (exec : C3.run pushPostCopy c [.run,.run,.run] = some out) :
      PushReturn m i c out 0x42055558
  | boundary {ra s1 s2} (pc : c.cpu.pc = 0x4205278a) (base : read c.cpu 8 = q)
      (link : C3.load c (i.link+4) 4 = some (m (i.link+4))) (w : Mutable c (q+24))
      (nodeBound : i.link+4 < modulus) (blockBound : m (i.link+4)+504 < modulus)
      (saved : C3.load c (addr c.cpu 2 28) 4 = some ra)
      (one : C3.load c (addr c.cpu 2 20) 4 = some s1)
      (two : C3.load c (addr c.cpu 2 16) 4 = some s2)
      (frame : addr c.cpu 2 16 + 4 ≤ q+24 ∨ q+40 ≤ addr c.cpu 2 16)
      (exec : C3.run pushAux c (List.replicate 11 .run) = some out) :
      PushReturn m i c out 0x42055578

inductive PopReturn (m : Blocks) (i : Pos) (c out : C3.Board) : Nat → Prop
  | ordinary {ra} (pc : c.cpu.pc = 0x42051e6c) (base : addr c.cpu 8 8 = q+8)
      (w : C3.mapped c (q+8) 4 true = true)
      (saved : C3.load c (addr c.cpu 2 12) 4 = some ra)
      (exec : C3.run GatewayQueueLocal.pop c [.run,.run,.run,.run] = some out) :
      PopReturn m i c out 0x42051e68
  | boundary {ra} (pc : c.cpu.pc = 0x42051e88) (base : read c.cpu 8 = q)
      (link : C3.load c (i.link+4) 4 = some (m (i.link+4))) (w : Mutable c (q+8))
      (nodeBound : i.link+4 < modulus) (blockBound : m (i.link+4)+504 < modulus)
      (saved : C3.load c (addr c.cpu 2 12) 4 = some ra)
      (frame : addr c.cpu 2 12 + 4 ≤ q+8 ∨ q+24 ≤ addr c.cpu 2 12)
      (exec : C3.run popFull c (List.replicate 10 .run) = some out) :
      PopReturn m i c out 0x42051e7a

theorem push {m b selected c out i} (hi : At m b (q+24) i)
    (site : b.cpu.pc = 0x4205554c) (live : GatewayFIFO.ready b) (base : read b.cpu 8 = q)
    (room : m i.link + 504 < modulus)
    (test : C3.run pushCaller b (List.replicate 5 .run) = some selected)
    (same : Frame b c (q+24)) (resume : GatewayFIFO.ready c)
    (ret : PushReturn m i c out selected.cpu.pc) :
    read selected.cpu 10 = i.slot m ∧ Effect m c out (.push i) := by
  obtain ⟨v,run,branch,slot,_⟩ := GatewayEdgeGuard.producer hi site live base room
  obtain rfl := Option.some.inj (run.symm.trans test)
  refine ⟨slot, ?_⟩
  by_cases last : i.index = 20
  · rw [ite_eq_left last] at branch
    rw [branch] at ret
    cases ret with
    | boundary pc r link w mapBound blockBound saved s1 s2 frame exec =>
      obtain ⟨u,hr,e⟩ := pushEdge (hi.keep same) last pc resume r link w mapBound blockBound
        _ _ _ saved s1 s2 frame
      exact (Option.some.inj (hr.symm.trans exec)) ▸ e
  · rw [ite_eq_right last] at branch
    rw [branch] at ret
    cases ret with
    | ordinary pc r w exec =>
      have valid := hi.valid
      obtain ⟨u,hr,e⟩ := pushInternal (hi.keep same) (by omega) pc resume r w
        (by unfold Pos.slot; omega)
      exact (Option.some.inj (hr.symm.trans exec)) ▸ e

theorem pop {m b selected c out i j} (lo : At m b (q+8) i) (hi : At m b (q+24) j)
    (ne : i ≠ j) (site : b.cpu.pc = 0x42051e5c) (live : GatewayFIFO.ready b)
    (base : read b.cpu 8 = q) (queue : read b.cpu 10 = q)
    (room : m i.link + 504 < modulus) (ram : addr b.cpu 2 12 ≠ 0x60000000)
    (stackW : C3.mapped b (addr b.cpu 2 12) 4 true = true)
    (test : C3.run popFull b (List.replicate 5 .run) = some selected)
    (front : Frame b c (q+8)) (back : Frame b c (q+24)) (resume : GatewayFIFO.ready c)
    (ret : PopReturn m i c out selected.cpu.pc) :
    read selected.cpu 10 = i.slot m ∧ Effect m c out (.pop i) := by
  obtain ⟨v,run,branch,slot,_⟩ := GatewayEdgeGuard.consumer lo site live base queue room ram stackW
  obtain rfl := Option.some.inj (run.symm.trans test)
  refine ⟨slot, ?_⟩
  by_cases last : i.index = 20
  · rw [ite_eq_left last] at branch
    rw [branch] at ret
    cases ret with
    | boundary pc r link w mapBound blockBound saved frame exec =>
      obtain ⟨u,hr,e⟩ := popEdge (lo.keep front) (hi.keep back) ne last pc resume r link w
        mapBound blockBound _ saved frame
      exact (Option.some.inj (hr.symm.trans exec)) ▸ e
  · rw [ite_eq_right last] at branch
    rw [branch] at ret
    cases ret with
    | ordinary pc r w saved exec =>
      have valid := lo.valid
      obtain ⟨u,hr,e⟩ := popInternal (lo.keep front) (hi.keep back) ne (by omega) pc resume r w
        (by unfold Pos.slot; omega) _ saved
      exact (Option.some.inj (hr.symm.trans exec)) ▸ e

/-- A prefix can stop with residents, and omitted instructions may change any
state outside the iterator words. `take` and `put` must execute the exact
branch windows followed by their corresponding compiled commit windows. -/
inductive Prefix (m : Blocks) : C3.Board → List (Event Pos) → C3.Board → Prop
  | stop {b} : Prefix m b [] b
  | gap {b c es final} : Frame b c (q+8) → Frame b c (q+24) →
      Prefix m c es final → Prefix m b es final
  | reject {b c es final why} : Frame b c (q+8) → Frame b c (q+24) →
      Prefix m c es final → Prefix m b (.reject why :: es) final
  | put {b selected c out i es final} :
      At m b (q+24) i → b.cpu.pc = 0x4205554c → GatewayFIFO.ready b →
      read b.cpu 8 = q → m i.link+504 < modulus →
      C3.run pushCaller b (List.replicate 5 .run) = some selected →
      Frame b c (q+8) → Frame b c (q+24) → GatewayFIFO.ready c →
      PushReturn m i c out selected.cpu.pc → Prefix m out es final →
      Prefix m b (.push i :: es) final
  | take {b selected c out i j es final} :
      At m b (q+8) i → At m b (q+24) j → i ≠ j →
      b.cpu.pc = 0x42051e5c → GatewayFIFO.ready b → read b.cpu 8 = q →
      read b.cpu 10 = q → m i.link+504 < modulus →
      addr b.cpu 2 12 ≠ 0x60000000 → C3.mapped b (addr b.cpu 2 12) 4 true = true →
      C3.run popFull b (List.replicate 5 .run) = some selected →
      Frame b c (q+8) → Frame b c (q+24) → GatewayFIFO.ready c →
      PopReturn m i c out selected.cpu.pc → Prefix m out es final →
      Prefix m b (.pop i :: es) final

theorem refinePrefix {m b es out} (path : Prefix m b es out) : History m b es out := by
  induction path with
  | stop => exact .stop
  | gap f g _ ih => exact .handoff f g ih
  | reject f g _ ih => exact .more (.reject f g) ih
  | put hi site live base room test f g resume ret _ ih =>
    have h := push hi site live base room test g resume ret
    exact .handoff f g (.more h.2 ih)
  | take lo hi ne site live base queue room ram w test f g resume ret _ ih =>
    have h := pop lo hi ne site live base queue room ram w test f g resume ret
    exact .handoff f g (.more h.2 ih)

/-- Accounting and FIFO on a fixed map, with no monotone-address assumption. -/
theorem compiledQueue {m start b es out} (front : At m b (q+8) start)
    (back : At m b (q+24) start) (path : Prefix m b es out) :
    ∃ t, GatewayLedger.run {} es = some t ∧ coherent t ∧ t.pushed.Nodup ∧ Layout m start out t :=
  across_blocks front back (refinePrefix path)
end GatewayExecution
