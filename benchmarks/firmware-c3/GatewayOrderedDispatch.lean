import GatewayExecution
import GatewayPublishFIFO
import GatewayPublishImage

/-!
One serialized consumer, any interleaved producers, and a stable deque map.
The consumer owns a removal until the compiled caller classifies it. The
parser result is an ABI observation. On the dispatch arm this relation uses
only instruction steps in the linked body. The handoff across
omitted code must preserve the two iterators relative to the *most recent*
queue event, which need not be the removal. No assumption is made about
the final counter store. This establishes order, not progress or payload
correspondence, and does not cover calls outside the supplied image.
-/
namespace GatewayOrderedDispatch
open RV2Lean Machine.RiscV GatewayQueueLocal GatewayLedger GatewayDeque
open GatewayPublish GatewayDispatchReturn

private theorem counterFrame {r out : C3.Board} {v p : Nat}
    (site : r.cpu.pc = 0x42054188) (live : GatewayPublish.ready r)
    (hw : counterReady r v) (away : p+16 ≤ counterAddr)
    (eff : counterEffect r out v (decide (read r.cpu 10 ≠ 0))) : Frame r out p := by
  by_cases hz : read r.cpu 10 = 0
  · have h : C3.step block r .run = some out := by
      simp [counterEffect, hz] at eff
      exact eff.2.1
    rw [GatewayDispatchReturn.branch r site live] at h
    cases Option.some.inj h
    exact fun _ _ _ _ => rfl
  · obtain ⟨hl,hm,hv⟩ := hw hz
    obtain ⟨actual,run,_,regions,_,_,writes⟩ :=
      successCounterWithRegions r site live hz v hl hm hv
    have h : C3.run block r [.run,.run,.run,.run,.run] = some out := by
      simp only [counterEffect, decide_eq_true hz, ite_true] at eff
      exact eff.2.1
    cases Option.some.inj (run.symm.trans h)
    intro a _ upper _
    exact GatewayPopCommit.loadAway regions writes a 4 (.inl (Nat.le_trans upper away))

structure Completion (last b r out : C3.Board) (inputs : List C3.Input) (v : Nat) : Prop where
  site : b.cpu.pc = 0x42054156
  live : GatewayPublish.ready b
  dispatch : read b.cpu 10 = 0 →
    Returned b r GatewayPublishImage.body inputs ∧ counterReady r v
  front : Frame last (if read b.cpu 10 = 0 then r else b) (q+8)
  back : Frame last (if read b.cpu 10 = 0 then r else b) (q+24)
  exit : GatewayPublishFIFO.endAt b r out v

/-- No external control transfer can contribute to a classified dispatch
attempt, even if it happens to land at the caller's return PC. This
restriction applies throughout the body, including its first step. -/
theorem Completion.noExternalInputs {last b r out inputs v}
    (h : Completion last b r out inputs v) (ok : read b.cpu 10 = 0) :
    .iret ∉ inputs ∧ (∀ pc, .irq pc ∉ inputs) ∧ (∀ val, .uartResult val ∉ inputs) := by
  have ret := (h.dispatch ok).1
  rw [ret.instructions]
  simp

theorem Completion.preserve {last b r out inputs v p}
    (h : Completion last b r out inputs v) (away : p+16 ≤ counterAddr)
    (f : Frame last (if read b.cpu 10 = 0 then r else b) p) : Frame last out p := by
  have he := h.exit
  by_cases hz : read b.cpu 10 = 0
  · rw [ite_eq_left hz] at f
    rw [GatewayPublishFIFO.endAt, ite_eq_left hz] at he
    obtain ⟨ret,hw⟩ := h.dispatch hz
    have fr := counterFrame ret.site ret.live hw away he
    exact fun a l u d => (fr a l u d).trans (f a l u d)
  · rw [ite_eq_right hz] at f
    rw [GatewayPublishFIFO.endAt, ite_eq_right hz,
      GatewayParseDispatch.parser_error_gates_away_from_dispatch b h.site h.live hz] at he
    cases Option.some.inj he
    exact f

inductive Action (m : Blocks) : C3.Board → Option Pos → Event Pos → C3.Board → Option Pos → Prop
  | push {b out i active} : GatewayExecution.Prefix m b [.push i] out →
      Action m b active (.push i) out active
  | pop {b out i} : GatewayExecution.Prefix m b [.pop i] out →
      Action m b none (.pop i) out (some i)
  | reject {b out why active} : GatewayExecution.Prefix m b [.reject why] out →
      Action m b active (.reject why) out active
  | complete {last b r out inputs v i} : Completion last b r out inputs v →
      Action m last (some i) (.outcome i (result b r)) out none

inductive Trace (m : Blocks) : C3.Board → Option Pos → List (Event Pos) → C3.Board → Option Pos → Prop
  | stop {b active} : Trace m b active [] b active
  | more {b active e mid next es out final} : Action m b active e mid next →
      Trace m mid next es out final → Trace m b active (e::es) out final

private theorem single {m start b out s e} (layout : Layout m start b s)
    (path : GatewayExecution.Prefix m b [e] out) :
    ∃ t, GatewayLedger.step s e = some t ∧ Layout m start out t := by
  obtain ⟨t,hr,hl⟩ := GatewayDeque.simulate layout (GatewayExecution.refinePrefix path)
  exact ⟨t, by simpa [GatewayLedger.run] using hr, hl⟩

private theorem advance {m start b active s e out next}
    (layout : Layout m start b s) (busy : s.inflight = Option.toList active)
    (a : Action m b active e out next) :
    ∃ t, GatewayLedger.step s e = some t ∧ Layout m start out t ∧ t.inflight = next.toList := by
  cases a with
  | push h =>
    obtain ⟨t,he,hl⟩ := single layout h
    exact ⟨t,he,hl,by cases Option.some.inj he; exact busy⟩
  | reject h =>
    obtain ⟨t,he,hl⟩ := single layout h
    exact ⟨t,he,hl,by cases Option.some.inj he; exact busy⟩
  | pop h =>
    obtain ⟨t,he,hl⟩ := single layout h
    refine ⟨t,he,hl,?_⟩
    cases hp : s.pending with
    | nil => simp [GatewayLedger.step, hp] at he
    | cons x xs =>
      simp [GatewayLedger.step, hp] at he
      obtain ⟨rfl, rfl⟩ := he
      simp [busy]
  | complete h =>
    rename_i gate ret inputs v i
    obtain ⟨lo,hi,front,back,segments⟩ := layout
    refine ⟨finish s i (result gate ret), by simp [GatewayLedger.step, busy, finish],
      ⟨lo, hi, front.keep (h.preserve (by decide) h.front),
        back.keep (h.preserve (by decide) h.back), segments⟩, rfl⟩

private theorem simulate {m start b active s es out final}
    (layout : Layout m start b s) (busy : s.inflight = Option.toList active)
    (path : Trace m b active es out final) :
    ∃ t, GatewayLedger.run s es = some t ∧ Layout m start out t ∧ t.inflight = final.toList := by
  induction path generalizing s with
  | stop => exact ⟨s,rfl,layout,busy⟩
  | more a _ ih =>
    obtain ⟨mid,step,hl,hb⟩ := advance layout busy a
    obtain ⟨t,hr,rest⟩ := ih hl hb
    exact ⟨t, by simp [GatewayLedger.run,step,hr],rest⟩

/-- A dispatch completion cannot skip a removal. At most one removal is
unclassified, and it is precisely the one still owned by the consumer. -/
theorem ordered {m start b es out final}
    (front : At m b (q+8) start) (back : At m b (q+24) start)
    (path : Trace m b none es out final) :
    ∃ t, GatewayLedger.run {} es = some t ∧ Layout m start out t ∧
      t.pushed.Nodup ∧ t.removed ++ t.pending = t.pushed ∧
      t.classified.map Prod.fst ++ final.toList = t.removed ∧ t.inflight = final.toList := by
  have init : Layout m start b {} := ⟨_,_,front,back,.nil _,.nil _,.nil _⟩
  obtain ⟨t,hr,hl,hb⟩ := simulate init rfl path
  obtain ⟨hp,hc⟩ := order_and_accounting _ _ hr
  have ⟨_,_,_,_,admissions,_⟩ := hl
  exact ⟨t,hr,hl,admissions.fresh,hp,by rwa [← hb],hb⟩

#print axioms Completion.noExternalInputs
#print axioms ordered
end GatewayOrderedDispatch
