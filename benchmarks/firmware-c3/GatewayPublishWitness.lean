import GatewayPublish
import GatewayPublishImage

/-!
Non-vacuity of the completed dispatch arm. The object, stack, prior gateway
state and configuration are fixture data. Key literals and code windows are
bound to the GW-D app. There is no register or memory handoff from the parser
result gate through the return branch. This is not a parser correctness proof.
-/
namespace GatewayPublishWitness
open Machine.RiscV RV2Lean GatewayPublish GatewayPublishImage
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def sp : Nat := 0x3fcac080
def stateAddr : Nat := 0x3fca1c88

/-- A collection at sp+64 contains one slot at 0x3fcac200. Its key
pointer refers to a separate "topic" buffer, so both comparisons actually
execute the linked strcmp. The disabled path never inspects the value. -/
def start (flags : String) : C3.Board :=
  { cpu := { pc := 0x42054156, regs := fun r => if r = 2 then sp else 0, memory := [] },
    regions := [
      ⟨⟨sp-48, 48, true⟩, ""⟩,
      ⟨⟨sp+8, 8, true⟩, "c0c0ca3f00000000"⟩,
      ⟨⟨sp+64, 8, true⟩, "00c2ca3f00c2ca3f"⟩,
      ⟨⟨0x3fcac200, 16, true⟩, "00000000000000000000000000c3ca3f"⟩,
      ⟨⟨0x3fcac300, 8, true⟩, "746f706963000000"⟩,
      originKey, topicKey, ⟨⟨0x3fc9acc8, 4, false⟩, flags⟩,
      ⟨⟨stateAddr, 4, true⟩, "03000000"⟩] }

def resume (flags : String) (n : Nat) : Option C3.Board :=
  enter (start flags) >>= fun entry => C3Segments.run body entry (List.replicate n .run)

def report (r : C3.Board) :=
  (r.cpu.pc, !r.cpu.halted && r.cpu.trap.isNone, read r.cpu 2, read r.cpu 10,
   C3.load r stateAddr 4, r.io)

def expected := (0x42054188, true, sp, 0, some 3, ([] : List C3.Effect))

theorem disabled_returns : (resume "00000000" 201).map report = some expected := by
  rfl

theorem offline_returns : (resume "01000001" 204).map report = some expected := by
  rfl

-- A configuration change routes to the real publish path. This window set
-- intentionally ends there and cannot fabricate a returned failure.
theorem online_enters_publish :
    (resume "01000000" 195).map (fun r => r.cpu.pc) = some 0x42053fcc := by rfl

theorem online_cannot_reuse_return :
    resume "01000000" 201 = none := by rfl

/-- Transfer the kernel reduction into the arbitrary-prefix theorem. This
only assumes an already matched active removal and resident snapshot, never
the dispatch result, a synthetic callee return or a writable counter. -/
theorem failed_attempt_classified [DecidableEq R] (p : GatewayTraceBridge.Projection R)
    (s : GatewayLedger.Ledger R) (id : R) (resident : List R)
    (consistent : GatewayLedger.coherent s) (active : s.inflight = [id])
    (snapshot : s.pending = resident) (flags : String) (n : Nat)
    (ran : (resume flags n).map report = some expected) :
    ∃ r, execution (start flags) r body (List.replicate n .run) 0 (.attempted false) ∧
      GatewayTraceBridge.next p s (outcomeRow id resident (.attempted false)) =
        some (finish s id (.attempted false), .outcome id (.attempted false)) ∧
      GatewayLedger.coherent (finish s id (.attempted false)) := by
  cases path : resume flags n with
  | none => simp [path] at ran
  | some r =>
    rw [path, Option.map_some] at ran
    have h := Option.some.inj ran
    simp only [report, expected, Prod.mk.injEq] at h
    obtain ⟨pc, live, _, zero, _, _⟩ := h
    have ret : Returned (start flags) r body (List.replicate n .run) :=
      ⟨path, pc, live, by rw [List.length_replicate]⟩
    have hw : counterReady r 0 := fun ne => False.elim (ne zero)
    have proof := classify p s id resident consistent active snapshot (start flags) r body
      (List.replicate n .run) 0 rfl rfl (fun _ => ⟨ret, hw⟩)
    have outcome : result (start flags) r = .attempted false := by
      unfold result
      rw [zero]
      rfl
    rw [outcome] at proof
    exact ⟨r, proof⟩

/-- No dispatch assumption is needed in either configuration. -/
theorem topic_only [DecidableEq R] (p : GatewayTraceBridge.Projection R)
    (s : GatewayLedger.Ledger R) (id : R) (resident : List R)
    (consistent : GatewayLedger.coherent s) (active : s.inflight = [id])
    (snapshot : s.pending = resident) (offline : Bool) :
    ∃ r, execution (start (if offline then "01000001" else "00000000")) r body
        (List.replicate (if offline then 204 else 201) .run) 0 (.attempted false) ∧
      GatewayTraceBridge.next p s (outcomeRow id resident (.attempted false)) =
        some (finish s id (.attempted false), .outcome id (.attempted false)) ∧
      GatewayLedger.coherent (finish s id (.attempted false)) := by
  apply failed_attempt_classified p s id resident consistent active snapshot
  cases offline
  · exact disabled_returns
  · exact offline_returns

#print axioms topic_only
#print axioms disabled_returns
#print axioms offline_returns
#print axioms online_enters_publish
#print axioms online_cannot_reuse_return
#print axioms failed_attempt_classified
end GatewayPublishWitness
