import GatewayQueueLocal
import GatewayTraceBridge

/-! Composes exact local byte replays with an abstract trace checker under
explicit scenario controls. The parser is not executed; the two boundaries
are joined only by an externally imposed memory-preserving handoff. Occurrence
IDs are assigned by admission at observed addresses, not payload equality. -/
namespace GatewayQueueScenario
open Machine.RiscV RV2Lean GatewayQueueLocal GatewayTraceBridge
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def parserCaller : C.Image := ⟨0x420540d6, 0x420540d6,
  [.full (0x37, 0xba, 0xc9, 0x3f), .full (0x93, 0x07, 0x8a, 0x63), .half 0x9c 0x47, .half 0x22 0x56, .half 0x80 0x00, .half 0x94 0x43, .half 0xd8 0x43, .half 0x32 0xd6, .half 0x52 0x56, .half 0x36 0x97, .half 0xa2 0x85, .half 0x32 0xd8, .half 0xc8 0x08, .half 0x29 0x46, .half 0xb6 0xd4, .half 0xba 0xd6, .full (0x23, 0x0c, 0x01, 0x02), .full (0x23, 0x04, 0x01, 0x04), .half 0xca 0xca, .full (0x23, 0x02, 0x01, 0x06), .full (0xa3, 0x08, 0x01, 0x06), .half 0xca 0xda, .half 0x02 0xdd, .full (0xef, 0xf0, 0x2f, 0xc4)]⟩
def parserEntry : Nat := 0x42053552

def zeroBytes (n : Nat) := String.ofList (List.replicate (2*n) '0')

def initialQueue : C3.Board :=
  { cpu := { pc := 0, regs := fun _ => 0, memory := [] },
    regions := [
      ⟨⟨q+8, 4, true⟩, "0030c83f"⟩, ⟨⟨q+16, 4, false⟩, "6030c83f"⟩,
      ⟨⟨q+24, 4, true⟩, "0030c83f"⟩,
      ⟨⟨front, 48, true⟩, zeroBytes 48⟩, ⟨⟨stack-48, 256, true⟩, zeroBytes 256⟩,
      ⟨⟨src, 8, false⟩, "0032c83f01000000"⟩, ⟨⟨srcBytes, 1, false⟩, "31"⟩] }

def setRegs (b : C3.Board) (pc : Nat) (regs : Reg → Nat) : C3.Board :=
  {b with cpu := {b.cpu with pc, regs}}

def admit (b : C3.Board) : Option (C3.Board × Nat) := do
  let slot ← C3.load b (q+24) 4
  let setup := setRegs b 0x420371cc fun r =>
    if r = 1 then 0x4205555c else if r = 2 then stack else
    if r = 8 then q else if r = 10 then slot else if r = 11 then src else 0
  let after ← C3Segments.run [copyCtor, copyOne, pushPostCopy] setup (List.replicate 34 .run)
  guard (after.cpu.pc == 0x42055562)
  guard (C3.load after (q+24) 4 == some (slot+24))
  return (after, slot)

def atParser (b : C3.Board) : Option C3.Board := do
  let after ← C3Segments.run [parserCaller]
    (setRegs b 0x420540d6 fun r => if r = 2 then stack else 0)
    (List.replicate 24 .run)
  guard (after.cpu.pc == parserEntry)
  return after

def popBoundary (b : C3.Board) : Option (C3.Board × Nat) := do
  let slot ← C3.load b (q+8) 4
  let setup := setRegs b 0x42051e56 fun r =>
    if r = 1 then 0x4205413a else if r = 2 then stack else if r = 10 then q else 0
  let after ← C3Segments.run [pop, dispose] setup (List.replicate 21 .run)
  guard (after.cpu.pc == 0x4205413a && C3.load after (q+8) 4 == some (slot+24))
  return (after, slot)

-- No model-ledger state is used to recover a physical queue snapshot.
def projection (b : C3.Board) (physicalIDs : List (Nat × Nat)) : Option (List Nat) := do
  let lo ← C3.load b (q+8) 4
  let hi ← C3.load b (q+24) 4
  return (physicalIDs.filter fun x => lo ≤ x.1 && x.1 < hi).map Prod.snd

def scenario (tamperCopy : Bool) : Option (List (Row Nat)) := do
  let (one, s1) ← admit initialQueue
  let (two, s2) ← admit one
  guard (s1 != s2)
  let ids := [(s1,1),(s2,2)]
  let first ← projection one [(s1,1)]
  let second ← projection two ids
  let parser ← atParser two
  let argStart ← C3.load parser (stack+104) 4
  let argEnd ← C3.load parser (stack+108) 4
  guard (argEnd == argStart+1 && C3.load parser argStart 1 == some 49 &&
    C3.load parser (s2+8) 1 == some 49)
  let (after, slot) ← popBoundary parser
  let copied ← ids.lookup (if tamperCopy then s2 else argStart-8)
  let popped ← ids.lookup slot
  let final ← projection after ids
  return [⟨.admitted 1, ⟨first, none⟩⟩, ⟨.admitted 2, ⟨second, none⟩⟩,
          ⟨.removed copied popped, ⟨final, some popped⟩⟩]

def replay (tamper : Bool) :=
  (scenario tamper >>= check {} {}).map (fun x => (x.1.pending, x.1.removed))

theorem identicalPayloadsRemainDistinctOccurrences :
    replay false = some ([2], [1]) := by decide +kernel

theorem wrongOccurrenceForSamePayloadRejected :
    replay true = none := by decide +kernel

#print axioms identicalPayloadsRemainDistinctOccurrences
#print axioms wrongOccurrenceForSamePayloadRejected
end GatewayQueueScenario
