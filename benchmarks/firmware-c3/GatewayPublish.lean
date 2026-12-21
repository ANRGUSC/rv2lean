import GatewayTraceBridge
import GatewayParseDispatch
import GatewayDispatchReturn

/-!
Classify the outstanding removal from the two compiled caller boundaries.
No dispatch result is inferred from a queue count. On a successful parse, the
body supplied by the caller must run uninterrupted from the actual call
target to the actual return site. It remains the caller's obligation to bind that body to the ELF,
connect the parser's ABI result and the active occurrence, account for changes
during that interval, and prove every admitted run reaches these boundaries.
-/
namespace GatewayPublish
open Machine.RiscV RV2Lean GatewayLedger GatewayTraceBridge
open GatewayDispatchReturn

def ready (b : C3.Board) := (!b.cpu.halted && b.cpu.trap.isNone) = true

/-- Run the reviewed branch, call and callee stack adjustment. -/
def enter (b : C3.Board) :=
  C3Segments.run GatewayParseDispatch.image b [.run, .run, .run, .run]

/-- A continuation is required on the dispatch arm only. A matching
return PC alone cannot distinguish a callee return from an interrupt
redirect or a restored CPU. Require instruction steps throughout. -/
structure Returned (b r : C3.Board) (body : List C.Image) (inputs : List C3.Input) : Prop where
  reaches : (enter b >>= fun entry => C3Segments.run body entry inputs) = some r
  site : r.cpu.pc = 0x42054188
  live : ready r
  instructions : inputs = List.replicate inputs.length .run

theorem Returned.onlyRun {b r body inputs} (h : Returned b r body inputs)
    {i : C3.Input} (member : i ∈ inputs) : i = .run := by
  rw [h.instructions] at member
  exact List.eq_of_mem_replicate member

def result (b r : C3.Board) : GatewayLedger.Outcome :=
  if read b.cpu 10 = 0 then .attempted (decide (read r.cpu 10 ≠ 0)) else .parseFailed

def outcomeRow (id : R) (resident : List R) (o : GatewayLedger.Outcome) : Row R :=
  ⟨match o with
    | .parseFailed => .parserFailed id
    | .attempted ok => .dispatchReturned id ok,
    ⟨resident, none⟩⟩

def finish (s : Ledger R) (id : R) (o : GatewayLedger.Outcome) :=
  {s with inflight := [], classified := s.classified ++ [(id,o)]}

/-- The two physical observations are explicit inputs. Both must agree with the
ledger: the active occurrence and the independently sampled resident queue. -/
theorem label_iff [DecidableEq R] (p : Projection R) (s : Ledger R)
    (id : R) (resident : List R) (o : GatewayLedger.Outcome) :
    GatewayTraceBridge.next p s (outcomeRow id resident o) =
      some (finish s id o, .outcome id o) ↔ s.inflight = [id] ∧ s.pending = resident := by
  cases hh : s.inflight with
  | nil => cases o <;> simp [GatewayTraceBridge.next, outcomeRow, label, step, hh]
  | cons r rs =>
    by_cases e : id = r
    · subst r
      cases rs with
      | nil =>
        by_cases h : s.pending = resident <;> cases o <;>
          simp [GatewayTraceBridge.next, outcomeRow, label, step, hh, project, Projection.lists, finish, h]
      | cons x xs =>
        cases o <;> simp [GatewayTraceBridge.next, outcomeRow, label, step, hh, project, Projection.lists]
    · have ne := Ne.symm e
      cases o <;> simp [GatewayTraceBridge.next, outcomeRow, label, step, hh, e, ne]

/-- Observation at the first cleanup PC for a failed return and immediately
after the real store for a successful return. The increment wraps at 2^32. -/
def counterEffect (r out : C3.Board) (v : Nat) (ok : Bool) : Prop :=
  out.io = r.io ∧
  if ok then
    C3.run block r [.run,.run,.run,.run,.run] = some out ∧
    out.cpu.pc = 0x42054198 ∧ out.cpu.memory = r.cpu.memory ∧
    out.writes = ((List.range 4).map fun i =>
      (counterAddr+i, C3.tx (mask (v+1) / 256^i))) ++ r.writes
  else
    C3.step block r .run = some out ∧ out.cpu.pc = 0x420540bc ∧ out.writes = r.writes

/-- No writable-counter hypothesis is used on the failure arm. -/
def counterReady (r : C3.Board) (v : Nat) : Prop :=
  read r.cpu 10 ≠ 0 → C3.load r counterAddr 4 = some v ∧
    C3.mapped r counterAddr 4 true = true ∧ v < modulus

theorem counter (r : C3.Board) (site : r.cpu.pc = 0x42054188) (live : ready r)
    (v : Nat) (hw : counterReady r v) :
    ∃ out, counterEffect r out v (decide (read r.cpu 10 ≠ 0)) := by
  by_cases hz : read r.cpu 10 = 0
  · obtain ⟨out, hr, hp, hwr, hi⟩ := failed_dispatch_no_write r site live hz
    exact ⟨out, hi, by simpa only [hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      ite_false] using And.intro hr (And.intro hp hwr)⟩
  · obtain ⟨hl, hm, hv⟩ := hw hz
    obtain ⟨out, hr, hp, hi, hmem, hwr⟩ := successCounter r site live hz v hl hm hv
    rw [incValue_eq v hv] at hwr
    exact ⟨out, hi, by simpa only [decide_eq_true hz, ite_true] using And.intro hr (And.intro hp (And.intro hmem hwr))⟩

def execution (b r : C3.Board) (body : List C.Image) (inputs : List C3.Input)
    (v : Nat) : GatewayLedger.Outcome → Prop
  | .parseFailed =>
    C3Segments.step GatewayParseDispatch.image b .run =
      some (GatewayParseDispatch.setPC b 0x42054158)
  | .attempted ok =>
    ∃ entry out, enter b = some entry ∧ entry.cpu.pc = 0x42053f7c ∧
      read entry.cpu 1 = 0x42054188 ∧ read entry.cpu 10 = mask (GatewayParseDispatch.arg b) ∧
      read entry.cpu 2 = mask (GatewayParseDispatch.newSP b) ∧
      inputs = List.replicate inputs.length .run ∧
      C3Segments.run body entry inputs = some r ∧ r.cpu.pc = read entry.cpu 1 ∧
      counterEffect r out v ok

/-- On any coherent prefix (including producer activity since removal),
one observed completion advances classification exactly once, preserving
the resident queue, rejection log, admissions and removals. -/
theorem classify [DecidableEq R] (p : Projection R) (s : Ledger R)
    (id : R) (resident : List R) (consistent : coherent s)
    (active : s.inflight = [id]) (snapshot : s.pending = resident)
    (b r : C3.Board) (body : List C.Image) (inputs : List C3.Input) (v : Nat)
    (site : b.cpu.pc = 0x42054156) (live : ready b)
    (dispatch : read b.cpu 10 = 0 → Returned b r body inputs ∧ counterReady r v) :
    execution b r body inputs v (result b r) ∧
    GatewayTraceBridge.next p s (outcomeRow id resident (result b r)) =
      some (finish s id (result b r), .outcome id (result b r)) ∧
    coherent (finish s id (result b r)) := by
  have hn := (label_iff p s id resident (result b r)).mpr ⟨active, snapshot⟩
  refine ⟨?_, hn, step_coherent _ _ consistent _ (next_sound _ _ _ _ _ hn).1⟩
  by_cases hz : read b.cpu 10 = 0
  · obtain ⟨returned, hw⟩ := dispatch hz
    obtain ⟨entry, hrun, hp, hl, ha, hs, _⟩ :=
      GatewayParseDispatch.parser_success_enters_real_dispatch b site live hz
    obtain ⟨out, hc⟩ := counter r returned.site returned.live v hw
    have edge : enter b = some entry := hrun
    have path := returned.reaches
    rw [edge] at path
    rw [result, ite_eq_left hz]
    exact ⟨entry, out, edge, hp, hl, ha, hs, returned.instructions, path,
      returned.site.trans hl.symm, hc⟩
  · rw [result, ite_eq_right hz]
    exact GatewayParseDispatch.parser_error_gates_away_from_dispatch b site live hz

#print axioms label_iff
#print axioms counter
#print axioms classify
end GatewayPublish
