import GatewayQueueLocal
import GatewayTraceBridge
import GatewayParseDispatch
import GatewayDispatchReturn

/-! Exact local byte replays joined by explicit scenario controls. Each call to
`admit` starts at the producer's same-block test with a serialized source. Each
drain starts at the front reader with an externally supplied stack. The parser,
mutex, dispatch body and scheduler are not executed. At the gaps we preserve
memory, restore the caller stack and inject ABI results. The compiled branches
choose the observation. IDs come from admission at distinct observed slots. -/
namespace GatewayQueueScenario
open Machine.RiscV RV2Lean GatewayQueueLocal GatewayTraceBridge
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def pushCaller : C.Image := ⟨0x42055544, 0x42055544,
  [.full (0x37, 0xb7, 0xc9, 0x3f), .full (0x13, 0x04, 0x87, 0x63),
   .half 0x1c 0x50, .half 0x08 0x4c, .half 0xca 0x85, .half 0xa1 0x17,
   .full (0x63, 0x02, 0xf5, 0x02), .full (0xef, 0x10, 0x5e, 0xc7)]⟩

def popCaller : C.Image := ⟨0x42054132, 0x42054132,
  [.full (0x13, 0x05, 0x8a, 0x63), .full (0xef, 0xd0, 0x1f, 0xd2)]⟩

def parserCaller : C.Image := ⟨0x420540d6, 0x420540d6,
  [.full (0x37, 0xba, 0xc9, 0x3f), .full (0x93, 0x07, 0x8a, 0x63), .half 0x9c 0x47, .half 0x22 0x56, .half 0x80 0x00, .half 0x94 0x43, .half 0xd8 0x43, .half 0x32 0xd6, .half 0x52 0x56, .half 0x36 0x97, .half 0xa2 0x85, .half 0x32 0xd8, .half 0xc8 0x08, .half 0x29 0x46, .half 0xb6 0xd4, .half 0xba 0xd6, .full (0x23, 0x0c, 0x01, 0x02), .full (0x23, 0x04, 0x01, 0x04), .half 0xca 0xca, .full (0x23, 0x02, 0x01, 0x06), .full (0xa3, 0x08, 0x01, 0x06), .half 0xca 0xda, .half 0x02 0xdd, .full (0xef, 0xf0, 0x2f, 0xc4)]⟩
def parserEntry : Nat := 0x42053552

-- An empty region initializer uses DataSegment.atAddress zero-fill.

def queueWith (header payload : String) (size : Nat) : C3.Board :=
  { cpu := { pc := 0, regs := fun _ => 0, memory := [] },
    regions := [
      ⟨⟨q+8, 4, true⟩, "0060ca3f"⟩, ⟨⟨q+16, 4, false⟩, "6060ca3f"⟩,
      ⟨⟨q+24, 4, true⟩, "0060ca3f"⟩, ⟨⟨q+32, 4, false⟩, "6060ca3f"⟩,
      ⟨⟨front, 48, true⟩, ""⟩, ⟨⟨stack-48, 256, true⟩, ""⟩,
      ⟨⟨src, 8, false⟩, header⟩, ⟨⟨srcBytes, size, false⟩, payload⟩] }

structure Fixture where
  initial : C3.Board
  payload : List Nat
  extraCode : List C.Image
  copySteps : Nat

def initialQueue := queueWith "0066ca3f01000000" "31" 1

def single : Fixture := ⟨initialQueue, [49], [], 34⟩

def readBytes (b : C3.Board) (p n : Nat) : Option (List Nat) :=
  (List.range n).mapM fun i => C3.load b (p+i) 1

def setRegs (b : C3.Board) (pc : Nat) (regs : Reg → Nat) : C3.Board :=
  {b with cpu := {b.cpu with pc, regs}}

def admitWith (f : Fixture) (b : C3.Board) : Option (C3.Board × Nat) := do
  let setup := setRegs b pushCaller.entry fun r =>
    if r = 2 then stack else if r = 18 then src else 0
  let ctor ← C3.run pushCaller setup (List.replicate 8 .run)
  guard (ctor.cpu.pc == copyCtor.entry && read ctor.cpu 11 == src)
  let slot := read ctor.cpu 10
  let after ← C3Segments.run ([copyCtor, copyOne, pushPostCopy] ++ f.extraCode) ctor
    (List.replicate f.copySteps .run)
  guard (after.cpu.pc == 0x42055562 && C3.load after (q+24) 4 == some (slot+24))
  guard (C3.load after slot 4 == some (slot+8) && C3.load after (slot+4) 4 == some f.payload.length &&
    readBytes after (slot+8) f.payload.length == some f.payload &&
    C3.load after (slot+8+f.payload.length) 1 == some 0)
  return (after, slot)

def admit := admitWith single

def atParser (b : C3.Board) : Option C3.Board := do
  let after ← C3Segments.run [parserCaller]
    (setRegs b 0x420540d6 fun r => if r = 2 then stack else 0)
    (List.replicate 24 .run)
  guard (after.cpu.pc == parserEntry)
  return after

def popBoundary (b : C3.Board) : Option (C3.Board × Nat) := do
  -- Preserve s4 (queue base high bits) and sp across the parser gap.
  let setup := { b with cpu := { b.cpu with pc := popCaller.entry } }
  let disposing ← C3Segments.run [popCaller, pop] setup (List.replicate 11 .run)
  guard (disposing.cpu.pc == dispose.entry)
  let slot := read disposing.cpu 10
  let after ← C3Segments.run [pop, dispose] disposing (List.replicate 12 .run)
  guard (after.cpu.pc == 0x4205413a && C3.load after (q+8) 4 == some (slot+24))
  return (after, slot)

-- No model-ledger state is used to recover a physical queue snapshot.
def projection (b : C3.Board) (physicalIDs : List (Nat × Nat)) : Option (List Nat) := do
  let lo ← C3.load b (q+8) 4
  let hi ← C3.load b (q+24) 4
  return (physicalIDs.filter fun x => lo ≤ x.1 && x.1 < hi).map Prod.snd

structure Removal where
  board : C3.Board
  copied : Nat
  popped : Nat
  resident : List Nat

def removeWith (f : Fixture) (b : C3.Board) (ids : List (Nat × Nat)) : Option Removal := do
  let parser ← atParser b
  let argStart ← C3.load parser (stack+104) 4
  let argEnd ← C3.load parser (stack+108) 4
  guard (argEnd == argStart+f.payload.length &&
    readBytes parser argStart f.payload.length == some f.payload)
  let (after, slot) ← popBoundary parser
  let copied ← ids.lookup (argStart-8)
  let popped ← ids.lookup slot
  let resident ← projection after ids
  return ⟨after, copied, popped, resident⟩

def removeOne := removeWith single

def Removal.row (r : Removal) (copyOverride : Option Nat := none) : Row Nat :=
  ⟨.removed (copyOverride.getD r.copied) r.popped, ⟨r.resident, some r.popped⟩⟩

structure PartialDrain where
  ids : List (Nat × Nat)
  admissions : List (Row Nat)
  first : Removal

def firstDrainWith (f : Fixture) : Option PartialDrain := do
  let (one, s1) ← admitWith f f.initial
  let (two, s2) ← admitWith f one
  guard (s1 != s2)
  let ids := [(s1,1),(s2,2)]
  let first ← projection one [(s1,1)]
  let second ← projection two ids
  let removal ← removeWith f two ids
  return ⟨ids, [⟨.admitted 1, ⟨first, none⟩⟩, ⟨.admitted 2, ⟨second, none⟩⟩], removal⟩

def firstDrain := firstDrainWith single

def scenario (tamperCopy : Bool) : Option (List (Row Nat)) := do
  let d ← firstDrain
  return d.admissions ++ [d.first.row (if tamperCopy then some 2 else none)]

def replay (tamper : Bool) :=
  (scenario tamper >>= check {} {}).map (fun x => (x.1.pending, x.1.removed))

/-- The supplied error and return codes are inputs at ABI gaps. The two
branches and the call into the dispatch function execute the linked code.
On the nonzero dispatch return arm, stop *before* the counter increment. -/
def classify (r : Removal) (parseCode dispatchCode : Nat) :
    Option (C3.Board × Observed Nat) := do
  let gate := { r.board with cpu := { write r.board.cpu 10 parseCode with pc := 0x42054156 } }
  let decision ← C3Segments.step GatewayParseDispatch.image gate .run
  if decision.cpu.pc == 0x42054158 then
    return (decision, .parserFailed r.popped)
  guard (decision.cpu.pc == 0x42054182)
  let entry ← C3Segments.run GatewayParseDispatch.image decision (List.replicate 3 .run)
  guard (entry.cpu.pc == 0x42053f7c && read entry.cpu 10 == stack+8 &&
    read entry.cpu 2 == stack-32)
  let resume := { entry with cpu := { write (write entry.cpu 2 stack) 10 dispatchCode with
    pc := read entry.cpu 1 } }
  let branch ← C3.step GatewayDispatchReturn.block resume .run
  guard (branch.cpu.pc == 0x420540bc || branch.cpu.pc == 0x4205418a)
  return (branch, .dispatchReturned r.popped (branch.cpu.pc == 0x4205418a))

def finish (r : Removal) (ids : List (Nat × Nat)) (parseCode dispatchCode : Nat) :
    Option (C3.Board × Row Nat) := do
  let (b, obs) ← classify r parseCode dispatchCode
  let resident ← projection b ids
  return (b, ⟨obs, ⟨resident, none⟩⟩)

/-- Exercise both gates. The first parser ABI result is OK with a failed
dispatch. The second is an error. The same memory (including the first pop)
is passed into the second compiled reader and destructor. -/
def drainWith (f : Fixture) : Option (List (Row Nat)) := do
  let d ← firstDrainWith f
  let (beforeSecond, outcome1) ← finish d.first d.ids 0 0
  let second ← removeWith f beforeSecond d.ids
  let (done, outcome2) ← finish second d.ids 1 0
  guard (C3.load done (q+8) 4 == some (front+48) && C3.load done (q+24) 4 == some (front+48))
  return d.admissions ++ [d.first.row, outcome1, second.row, outcome2]

def drain := drainWith single

def expectedRows : List (Row Nat) :=
  [⟨.admitted 1, ⟨[1], none⟩⟩, ⟨.admitted 2, ⟨[1,2], none⟩⟩,
   ⟨.removed 1 1, ⟨[2], some 1⟩⟩, ⟨.dispatchReturned 1 false, ⟨[2], none⟩⟩,
   ⟨.removed 2 2, ⟨[], some 2⟩⟩, ⟨.parserFailed 2, ⟨[], none⟩⟩]

theorem identicalPayloadsRemainDistinctOccurrences :
    replay false = some ([2], [1]) := by rfl

theorem wrongOccurrenceForSamePayloadRejected :
    replay true = none := by rfl

-- Establish the observations before invoking any ledger code.
theorem twoDrainsProduceExactRows : drain = some expectedRows := by rfl

def finalLedger : GatewayLedger.Ledger Nat :=
  { pushed := [1,2], removed := [1,2], classified := [(1, .attempted false), (2, .parseFailed)] }

def events : List (GatewayLedger.Event Nat) :=
  [.push 1, .push 2, .pop 1, .outcome 1 (.attempted false), .pop 2, .outcome 2 .parseFailed]

/-- For the concrete execution windows and supplied ABI outcomes, all admitted
occurrences are removed in order and both are accounted for. -/
theorem twoDrainsFIFOAndAccounting :
    (drain >>= check {} {}) = some (finalLedger, events) ∧
    GatewayLedger.coherent finalLedger ∧
    finalLedger.pending = [] ∧ finalLedger.inflight = [] := by
  rw [twoDrainsProduceExactRows]
  have accepted : check {} {} expectedRows = some (finalLedger, events) := by decide
  exact ⟨accepted, observed_order_and_accounting expectedRows finalLedger events accepted, rfl, rfl⟩

-- Mutate only the second reader identity. The identical payload must not let
-- a stale pointer to the first slot stand in for the second occurrence.
theorem staleSecondCopyRejected :
    (drain >>= fun rows => check {} {}
      (rows.set 4 ⟨.removed 1 2, ⟨[], some 2⟩⟩)) = none := by
  rw [twoDrainsProduceExactRows]
  decide

theorem secondPopBeforeFirstOutcomeRejected :
    (drain >>= fun rows => check {} {} (rows.eraseIdx 3)) = none := by
  rw [twoDrainsProduceExactRows]
  decide

#print axioms identicalPayloadsRemainDistinctOccurrences
#print axioms wrongOccurrenceForSamePayloadRejected
#print axioms twoDrainsProduceExactRows
#print axioms twoDrainsFIFOAndAccounting
#print axioms staleSecondCopyRejected
#print axioms secondPopBeforeFirstOutcomeRejected
end GatewayQueueScenario
