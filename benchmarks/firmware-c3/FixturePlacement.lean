import FirmwareHeap
import EmonRefresh
import EmonStreamRoute
import EmonStreamLoop
import GatewayContentHeap
import GatewayGuard
import GatewayPublishJoined
import GatewayPublishWitness
import TasmotaOffCommand

/-!
Finite placement checks for the development witnesses. The host rebinds
FirmwareHeap to the end of the allocated ELF sections, including the
reserved IRAM alias. Addresses in different examples need not be live at
the same time. These checks do not imply that an allocator succeeds or
that a given task has exclusive use of a runtime stack.
-/
namespace FixturePlacement

def room (start addr size : Nat) : Prop :=
  start ≤ addr ∧ addr + size ≤ 0x3fce0000

instance (start addr size : Nat) : Decidable (room start addr size) := by
  unfold room
  infer_instance

open GatewayQueueLocal in
theorem gateway :
    let ok := room FirmwareHeap.gateway
    ok (stack - 512) 576 ∧ stack % 16 = 0 ∧ ok front 504 ∧
    ok src 8 ∧ ok srcBytes 41 ∧ ok GatewayContentHeap.heap 42 ∧
    ok GatewayEdge.oldBlock 504 ∧ ok GatewayEdge.newBlock 504 ∧
    ok (GatewayEdge.node - 8) 32 ∧ ok GatewayGuard.doc 80 ∧
    ok (GatewayPublishWitness.sp - 48) 120 ∧ GatewayPublishWitness.sp % 16 = 0 ∧
    ok GatewayPublishJoined.pool 1024 := by decide +kernel

open EmonBinary EmonTimer.Checked in
theorem emonwifi :
    let ok := room FirmwareHeap.emonwifi
    uart + 72 ≤ FirmwareHeap.emonwifi ∧ ok (sp - 320) 464 ∧ sp % 16 = 0 ∧
    ok callbackBase 96 ∧ ok capture 8 ∧ ok EmonChannel.parser 48 ∧
    ok EmonStreamRoute.key 16 ∧ ok EmonStreamRoute.pool 160 := by decide +kernel

/-- The two addresses and targets are checked in the ELF and app
by firmware_emon.check_uart, separately from any driver return. -/
theorem uartMethods :
    RV2Lean.C3.load (EmonStream.batchFixture 1) 0x3c0c3418 4 = some 0x420181ba ∧
    RV2Lean.C3.load EmonTimer.Checked.later 0x3c0c3410 4 = some 0x42018044 := by
  decide +kernel

open Tasmota in
theorem tasmota :
    let ok := room FirmwareHeap.tasmota
    ok (sp - 1024) 1024 ∧ sp % 16 = 0 ∧ ok settings 4096 ∧
    ok TasmotaOff.request 12 ∧ ok TasmotaOff.heap 64 := by decide +kernel

end FixturePlacement
