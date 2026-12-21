import GatewayQueueScenario

/-! A seven-byte JSON object takes the linked IRAM memcpy arm of _S_copy.
The aligned loop transfers one word, then the tail transfers three bytes.
The upstream serializer and parser are outside the replay boundaries.
Both drains use the same ABI inputs as GatewayQueueScenario. -/
namespace GatewayJSON
open Machine.RiscV RV2Lean GatewayQueueLocal GatewayQueueScenario GatewayTraceBridge
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def copyWords : C.Image := ⟨0x40391e78, 0x40391e78,
  [.half 0x8d 0x47, .full (0xb3, 0x06, 0xc5, 0x00),
   .full (0x63, 0xfa, 0xc7, 0x0a), .full (0x13, 0x77, 0x35, 0x00),
   .half 0xaa 0x87, .half 0x51 0xe3,
   .full (0x13, 0xf7, 0xc6, 0xff), .full (0x33, 0x08, 0xf7, 0x40),
   .full (0x13, 0x06, 0x00, 0x02), .full (0x63, 0x4e, 0x06, 0x01),
   .full (0x63, 0xf9, 0xe7, 0x00), .half 0x90 0x41,
   .half 0x91 0x05, .half 0x91 0x07,
   .full (0x23, 0xae, 0xc7, 0xfe), .full (0xe3, 0xeb, 0xe7, 0xfe),
   .full (0x63, 0xe6, 0xd7, 0x08), .half 0x82 0x80]⟩

def copyTail : C.Image := ⟨0x40391f32, 0x40391f32,
  [.half 0xaa 0x87, .full (0xe3, 0x7e, 0xd5, 0xf6),
   .full (0x03, 0xc7, 0x05, 0x00), .half 0x85 0x07,
   .half 0x85 0x05, .full (0xa3, 0x8f, 0xe7, 0xfe),
   .full (0xe3, 0x9a, 0xf6, 0xfe), .half 0x82 0x80]⟩

-- {"v":1}. The header contains the little-endian data pointer and length.
def json : Fixture :=
  ⟨queueWith "0032c83f07000000" "7b2276223a317d" 7,
   [123,34,118,34,58,49,125], [copyWords, copyTail], 67⟩

/-- Each admission and each reader range is checked against all seven
payload bytes. The two reader pointers resolve to distinct physical slots. -/
theorem twoObjectsProduceExactRows : drainWith json = some expectedRows := by rfl

theorem twoObjectsFIFOAndAccounting :
    (drainWith json >>= check {} {}) = some (finalLedger, events) ∧
    GatewayLedger.coherent finalLedger ∧
    finalLedger.pending = [] ∧ finalLedger.inflight = [] := by
  rw [twoObjectsProduceExactRows, ← twoDrainsProduceExactRows]
  exact twoDrainsFIFOAndAccounting

-- The sixth byte changes from '1' to '2', after the aligned word copy.
def changedInput := queueWith "0032c83f07000000" "7b2276223a327d" 7

theorem alteredTailCannotReuseWitness : admitWith json changedInput = none := by rfl

theorem alteredTailIsCopied :
    let altered := { json with payload := [123,34,118,34,58,50,125] }
    (admitWith altered changedInput >>= fun out => C3.load out.1 (out.2+8+5) 1) =
      some 50 := by rfl

theorem missingTailCodeRejected :
    admitWith { json with extraCode := [copyWords] } json.initial = none := by rfl

#print axioms twoObjectsProduceExactRows
#print axioms twoObjectsFIFOAndAccounting
#print axioms alteredTailCannotReuseWitness
#print axioms alteredTailIsCopied
#print axioms missingTailCodeRejected
end GatewayJSON
