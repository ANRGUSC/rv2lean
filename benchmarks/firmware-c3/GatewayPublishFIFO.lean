import GatewayFIFO
import GatewayPublish

/-!
Derive the classification step of a same-block history from compiled caller
behavior. We require cursor agreement from the *last* queue event to the
final caller gate, so producers can commit between removal and classification.
The counter store itself is proved disjoint from both cursor words.
-/
namespace GatewayPublishFIFO
open Machine.RiscV RV2Lean GatewayFIFO GatewayPublish GatewayLedger
open GatewayDispatchReturn

theorem counter_stable (r out : C3.Board) (site : r.cpu.pc = 0x42054188)
    (live : GatewayPublish.ready r) (v : Nat) (hw : counterReady r v)
    (effect : counterEffect r out v (decide (read r.cpu 10 ≠ 0))) :
    stable r out := by
  by_cases hz : read r.cpu 10 = 0
  · have executed : C3.step block r .run = some out := by
      simp [counterEffect, hz] at effect
      exact effect.2.1
    rw [GatewayDispatchReturn.branch r site live] at executed
    cases Option.some.inj executed
    exact ⟨rfl, rfl⟩
  · obtain ⟨hl, hm, hv⟩ := hw hz
    obtain ⟨actual, run, _, regions, _, _, writes⟩ :=
      successCounterWithRegions r site live hz v hl hm hv
    have executed : C3.run block r [.run,.run,.run,.run,.run] = some out := by
      simp only [counterEffect, decide_eq_true hz, ite_true] at effect
      exact effect.2.1
    cases Option.some.inj (run.symm.trans executed)
    exact ⟨GatewayPopCommit.loadAway regions writes _ _ (by decide),
      GatewayPopCommit.loadAway regions writes _ _ (by decide)⟩

/-- The error gate sees the parser ABI value. On successful parse the
callee must run to the actual caller, where the return register is read. -/
structure Handoff (last b r : C3.Board) (body : List C.Image)
    (inputs : List C3.Input) (v : Nat) : Prop where
  site : b.cpu.pc = 0x42054156
  live : GatewayPublish.ready b
  dispatch : read b.cpu 10 = 0 → Returned b r body inputs ∧ counterReady r v
  frame : stable last (if read b.cpu 10 = 0 then r else b)

def endAt (b r out : C3.Board) (v : Nat) :=
  if read b.cpu 10 = 0 then
    counterEffect r out v (decide (read r.cpu 10 ≠ 0))
  else
    C3Segments.step GatewayParseDispatch.image b .run = some out

theorem action {last b r body inputs v} (slot : Nat)
    (h : Handoff last b r body inputs v) :
    ∃ out, endAt b r out v ∧ Action last (some slot) (.outcome slot (result b r)) out none := by
  have frame := h.frame
  by_cases hz : read b.cpu 10 = 0
  · rw [ite_eq_left hz] at frame
    obtain ⟨ret, hw⟩ := h.dispatch hz
    obtain ⟨out, eff⟩ := counter r ret.site ret.live v hw
    have st := counter_stable r out ret.site ret.live v hw eff
    exact ⟨out, by rwa [endAt, ite_eq_left hz],
      .classify ⟨st.1.trans frame.1, st.2.trans frame.2⟩⟩
  · rw [ite_eq_right hz] at frame
    refine ⟨GatewayParseDispatch.setPC b 0x42054158, ?_, .classify frame⟩
    rw [endAt, ite_eq_right hz]
    exact GatewayParseDispatch.parser_error_gates_away_from_dispatch b h.site h.live hz

private theorem snoc {start active es last busy out e nextActive}
    (history : History start active es last busy) (a : Action last busy e out nextActive) :
    History start active (es ++ [e]) out nextActive := by
  induction history with
  | stop => exact .more a .stop
  | more head _ ih => exact .more head (ih a)

private theorem run_snoc {s t : Ledger Nat} {es e}
    (h : GatewayLedger.run s es = some t) :
    GatewayLedger.run s (es ++ [e]) = GatewayLedger.step t e := by
  induction es generalizing s with
  | nil =>
    simp [GatewayLedger.run] at h
    subst t
    cases hs : GatewayLedger.step s e <;> simp [GatewayLedger.run, hs]
  | cons x xs ih =>
    cases hx : GatewayLedger.step s x with
    | none => simp [GatewayLedger.run, hx] at h
    | some m => simpa [GatewayLedger.run, hx] using ih (s := m) (by
        simpa [GatewayLedger.run, hx] using h)

/-- Append the result read from machine registers to any matching history.
No successful checker run, ledger state, post-store frame, outcome label or
FIFO conclusion is supplied as a hypothesis. -/
theorem compiled_classification {origin start es last slot b r body inputs v}
    (init : cursors start origin origin) (history : History start none es last (some slot))
    (h : Handoff last b r body inputs v) :
    ∃ s out, GatewayLedger.run {} es = some s ∧
      execution b r body inputs v (result b r) ∧ endAt b r out v ∧
      History start none (es ++ [.outcome slot (result b r)]) out none ∧
      GatewayLedger.run {} (es ++ [.outcome slot (result b r)]) =
        some (finish s slot (result b r)) ∧
      coherent (finish s slot (result b r)) ∧ s.pushed.Nodup ∧
      Represents origin out none (finish s slot (result b r)) := by
  obtain ⟨s, oldRun, coh, distinct, rel⟩ := compiled_fifo init history
  obtain ⟨out, atEnd, act⟩ := action slot h
  obtain ⟨exec, checked, newCoh⟩ := classify ⟨s.pending, some slot⟩ s slot s.pending
    coh rel.busy rfl b r body inputs v h.site h.live h.dispatch
  have he := (GatewayTraceBridge.next_sound _ _ _ _ _ checked).1
  obtain ⟨t, derived, final⟩ := advance rel act
  have same := Option.some.inj (derived.symm.trans he)
  subst t
  exact ⟨s, out, oldRun, exec, atEnd, snoc history act, (run_snoc oldRun).trans he,
    newCoh, distinct, final⟩

#print axioms counter_stable
#print axioms compiled_classification
end GatewayPublishFIFO
