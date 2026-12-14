import Images
import Generated.IMCCBump

/-! Decode the byte accesses of c_bump and follow both successful and
    faulting Sail bus replies. The platform must establish those replies. -/
open Sail LeanRV32D.Functions Machine.RiscV
namespace Bridge.Memory
open Bridge.Decoder Bridge.Mixed
noncomputable section
set_option maxRecDepth 65000
set_option maxHeartbeats 4000000

variable (s : State) (c after : CPU) (cfg : Config c)

theorem fetch_load : fetch IMC_c_bump 0x42010006#32 = some (4,0x00054683) := rfl
theorem fetch_store : fetch IMC_c_bump 0x4201000c#32 = some (4,0x00d50023) := rfl

theorem local_load (pc : s.pc = 0x42010006) :
    RV2Lean.C.machine IMC_c_bump s = exec (.lbu 13 10 0) s := by
  rw [show IMC_c_bump = IMCCBump.image from rfl,RV2Lean.C.specialize IMCCBump.checked]
  unfold RV2Lean.C.dispatch
  rw [pc,if_pos (by decide)]
  rfl

theorem local_store (pc : s.pc = 0x4201000c) :
    RV2Lean.C.machine IMC_c_bump s = exec (.sb 10 13 0) s := by
  rw [show IMC_c_bump = IMCCBump.image from rfl,RV2Lean.C.specialize IMCCBump.checked]
  unfold RV2Lean.C.dispatch
  rw [pc,if_pos (by decide)]
  rfl

include cfg in
theorem load_ok (pc : s.pc = 0x42010006) (v : BitVec 8)
    (mem : loadLE s (addr s 10 0) 1 = some v.toNat)
    (bus : vmem_read (idx 10) 0#32 1 (.Load ()) false false false c = .ok (.Ok v) after) :
    ∃ t, RV2Lean.C.machine IMC_c_bump s = some t ∧
      retireWord 0x00054683 c = commit 13 (bits t 13) after := by
  rw [local_load s pc,Decoder.dispatch packet_00054683 cfg]
  exact agree_lbu s c 13 10 (by decide) 0#12 v after mem bus

include cfg in
theorem load_fault (pc : s.pc = 0x42010006)
    (mem : loadLE s (addr s 10 0) 1 = none)
    (bus : vmem_read (idx 10) 0#32 1 (.Load ()) false false false c =
      .ok (.Err (.Memory_Exception (.Virtaddr (bits s 10),.E_Load_Access_Fault ()))) after) :
    RV2Lean.C.machine IMC_c_bump s = some (trapState s 1) ∧
    retireWord 0x00054683 c =
      .ok (.Memory_Exception (.Virtaddr (bits s 10),.E_Load_Access_Fault ())) after := by
  rw [local_load s pc,Decoder.dispatch packet_00054683 cfg]
  constructor
  · simp [exec,loadResult,mem]
  · change execute_LOAD 0#12 (idx 10) (idx 13) true 1 c = _
    simp only [execute_LOAD,Sail.assert,PreSail.assert,
      show (1 ≤b LeanRV32D.Functions.xlen_bytes) = true by rfl,if_true,bind,
      EStateM.bind,pure,EStateM.pure,show sign_extend (m:=32) 0#12 = 0#32 by rfl,bus]

variable (data : rX_bits (idx 13) c = .ok (bits s 13) c)
include cfg data in
theorem store_ok (pc : s.pc = 0x4201000c) (t : State) (result : Bool)
    (mem : storeLE (next s) (addr s 10 0) 1 (Machine.RiscV.read s 13) = some t)
    (bus : vmem_write (idx 10) 0#32 1 (BitVec.ofNat 8 (Machine.RiscV.read s 13)) (.Store ())
      false false false c = .ok (.Ok result) after) :
    RV2Lean.C.machine IMC_c_bump s =
      some {t with events := t.events ++ [.store (addr s 10 0) 1 (Machine.RiscV.read s 13)]} ∧
    retireWord 0x00d50023 c = .ok RETIRE_SUCCESS after := by
  rw [local_store s pc,Decoder.dispatch packet_00d50023 cfg]
  exact agree_sb s c 10 13 data 0#12 t after result mem bus

include cfg data in
theorem store_fault (pc : s.pc = 0x4201000c)
    (mem : storeLE (next s) (addr s 10 0) 1 (Machine.RiscV.read s 13) = none)
    (bus : vmem_write (idx 10) 0#32 1 (BitVec.ofNat 8 (Machine.RiscV.read s 13)) (.Store ())
      false false false c =
      .ok (.Err (.Memory_Exception (.Virtaddr (bits s 10),.E_SAMO_Access_Fault ()))) after) :
    RV2Lean.C.machine IMC_c_bump s = some (trapState s 1) ∧
    retireWord 0x00d50023 c =
      .ok (.Memory_Exception (.Virtaddr (bits s 10),.E_SAMO_Access_Fault ())) after := by
  rw [local_store s pc,Decoder.dispatch packet_00d50023 cfg]
  constructor
  · simp [exec,storeResult,mem]
  · change execute_STORE 0#12 (idx 13) (idx 10) 1 c = _
    simp only [execute_STORE,Sail.assert,PreSail.assert,
      show (1 ≤b LeanRV32D.Functions.xlen_bytes) = true by rfl,if_true,bind,
      EStateM.bind,pure,EStateM.pure,show sign_extend (m:=32) 0#12 = 0#32 by rfl,data]
    have e : BitVec.setWidth (8 * 1)
        (Sail.BitVec.extractLsb (bits s 13) ((↑(1:Nat):Int) * 8 - 1).toNat 0) =
        BitVec.ofNat 8 (Machine.RiscV.read s 13) := by
      change BitVec.setWidth 8 (BitVec.extractLsb 7 0 (bits s 13)) = _
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.extractLsb,view]
    simp only [e,bus]
    rfl

end

open Lean in
run_meta do
  let pinned ← collectAxioms ``Bridge.add_word
  for name in [``load_ok,``store_ok,``load_fault,``store_fault] do
    let actual ← collectAxioms name
    unless actual.all pinned.contains do
      throwError "Unexpected dependencies for {name} in {actual}"
    logInfo m!"{name} checked with {actual.size} transitive axioms"
end Bridge.Memory
