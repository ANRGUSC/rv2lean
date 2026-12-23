import GatewayJSON
import GatewayPublish
import GatewayPublishImage

/-!
One shared board from a serialized {"topic":1} through its admission, reader,
pop, give call, error conversion and failed dispatch. Two handoffs are explicit:
a restricted parser model and a successful mutex give. No dispatch return is
injected. This is a concrete run, not a scheduler or parser correctness claim.
-/
namespace GatewayPublishJoined
open Machine.RiscV RV2Lean GatewayQueueLocal GatewayQueueScenario GatewayTraceBridge
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def afterParser : C.Image := ⟨0x42054114, 0x42054114,
  [.half 0x20 0x5c, .half 0x22 0x85, .full (0xef, 0xd0, 0x6f, 0x87),
   .half 0x2a 0xcc, .half 0x2e 0xce, .half 0x09 0xe9,
   .full (0x83, 0x47, 0x01, 0x07), .half 0x91 0xc7, .full (0x83, 0x47, 0x81, 0x04),
   .half 0xa1 0x8b, .half 0x91 0xc3, .half 0x0d 0x44]⟩

def give : C.Image := ⟨0x4205413a, 0x4205413a,
  [.full (0x03, 0xa5, 0x49, 0xc6), .half 0x81 0x46, .half 0x01 0x46,
   .half 0x81 0x45, .full (0x97, 0x70, 0x33, 0xfe), .full (0xe7, 0x80, 0x80, 0x33)]⟩

def afterGive : C.Image := ⟨0x4205414c, 0x4205414c,
  [.half 0x22 0x85, .full (0xef, 0xd0, 0x0f, 0x84), .half 0x2a 0xc8,
   .half 0x2e 0xca]⟩

def errorConversion : C.Image := ⟨0x4205118e, 0x4205118e,
  [.half 0x41 0x11, .half 0x01 0xc9, .full (0x37, 0x65, 0x03, 0x42),
   .full (0x13, 0x05, 0x65, 0x78), .half 0x81 0x45, .half 0x41 0x01,
   .half 0x82 0x80, .half 0x01 0x45, .half 0xe5 0xbf]⟩

def pool : Nat := 0x3fcad000
def slot : Nat := pool + 1024 - 16
def stateAddr : Nat := 0x3fca1c88
def mutex : Nat := 0x3fca9000

def fixture : Fixture :=
  let b := queueWith "0066ca3f0b000000" "7b22746f706963223a317d" 11
  ⟨{ b with regions := b.regions ++ [
      ⟨⟨pool, 1024, true⟩, ""⟩,
      GatewayPublishImage.originKey, GatewayPublishImage.topicKey,
      ⟨⟨0x3fc9acc8, 4, false⟩, "00000000"⟩,
      ⟨⟨0x3fca1c64, 4, true⟩, "0090ca3f"⟩,
      ⟨⟨stateAddr, 4, true⟩, "03000000"⟩,
      ⟨⟨GatewayDispatchReturn.counterAddr, 4, true⟩, "07000000"⟩] },
   [123,34,116,111,112,105,99,34,58,49,125], [GatewayJSON.copyWords, GatewayJSON.copyTail], 72⟩

/-- The document and mutex are already initialized when entering the reader. -/
def reader (b : C3.Board) : Option C3.Board := do
  let b ← C3.store b (stack+8) 4 (stack+64)
  let b ← C3.store b (stack+12) 4 (stack+40)
  let b ← C3.store b (stack+40) 4 pool
  let b ← C3.store b (stack+44) 4 pool
  let b ← C3.store b (stack+48) 4 (pool+1024)
  let b ← C3.store b (stack+52) 4 (pool+1024)
  let setup := setRegs b parserCaller.entry fun r =>
    if r = 2 then stack else if r = 18 then stack+40 else if r = 19 then 0x3fca2000 else 0
  C3.run parserCaller setup (List.replicate 24 .run)

/-- One-key one-digit contract. Read the actual byte range handed to parseVariant.
Populate head, tail, object tag, owned key, numeric tag + value and pool bounds.
All writes use board memory permissions and retain the existing overlay. -/
def modelParser (b : C3.Board) : Option (C3.Board × Nat) := do
  guard (b.cpu.pc == parserEntry && read b.cpu 1 == afterParser.entry &&
    read b.cpu 10 == stack+84 && read b.cpu 11 == stack+64)
  let lo ← C3.load b (stack+104) 4
  let hi ← C3.load b (stack+108) 4
  guard (hi == lo+11)
  let [123,34,k0,k1,k2,k3,k4,34,58,d,125] ← readBytes b lo 11 | none
  guard ([k0,k1,k2,k3,k4] == [116,111,112,105,99] && d >= 48 && d <= 57)
  let b ← C3.store b pool 4 (k0+256*k1+65536*k2+16777216*k3)
  let b ← C3.store b (pool+4) 4 k4
  let b ← C3.store b slot 4 (d-48)
  let b ← C3.store b (slot+4) 4 0
  let b ← C3.store b (slot+8) 4 0x88
  let b ← C3.store b (slot+12) 4 pool
  let b ← C3.store b (stack+44) 4 (pool+6)
  let b ← C3.store b (stack+48) 4 slot
  let b ← C3.store b (stack+64) 4 slot
  let b ← C3.store b (stack+68) 4 slot
  let b ← C3.store b (stack+72) 1 0x20
  let b ← C3.store b (stack+184) 4 0
  return ({b with cpu := {write b.cpu 10 1 with pc := read b.cpu 1}}, lo-8)

/-- The opaque give returns success via the call's own link, with no additional
modeled effects. Its mutex handle, arguments and callee address are checked. -/
def modelGive (b : C3.Board) : Option C3.Board := do
  guard (b.cpu.pc == 0x4038b47c && read b.cpu 1 == afterGive.entry &&
    read b.cpu 10 == mutex && read b.cpu 11 == 0 && read b.cpu 12 == 0 && read b.cpu 13 == 0)
  return {b with cpu := {write b.cpu 10 1 with pc := read b.cpu 1}}

def replay : Option (List (Row Nat)) := do
  let (added, destination) ← admitWith fixture fixture.initial
  let ids := [(destination, 1)]
  let initial ← projection added ids
  let atEntry ← reader added
  let (parsed, source) ← modelParser atEntry
  let called ← C3Segments.run [afterParser, errorConversion] parsed (List.replicate 15 .run)
  guard (called.cpu.pc == popCaller.entry)
  let (removed, actual) ← popBoundary called
  let queue ← projection removed ids
  let copied ← ids.lookup source
  let popped ← ids.lookup actual
  let release ← C3.run give removed (List.replicate 6 .run)
  let resumed ← modelGive release
  let gated ← C3Segments.run [afterGive, errorConversion] resumed (List.replicate 11 .run)
  guard (gated.cpu.pc == 0x42054156)
  let entry ← GatewayPublish.enter gated
  let returned ← C3Segments.run GatewayPublishImage.body entry (List.replicate 201 .run)
  guard (returned.cpu.pc == 0x42054188 && read returned.cpu 2 == stack)
  let done ← C3.step GatewayDispatchReturn.block returned .run
  guard (done.cpu.pc == 0x420540bc && C3.load done stateAddr 4 == some 3 &&
    C3.load done GatewayDispatchReturn.counterAddr 4 == some 7 && done.io.isEmpty &&
    C3.load done slot 4 == some 1 && C3.load done (slot+8) 1 == some 0x88 &&
    C3.load done (q+8) 4 == some (front+24) && C3.load done (q+24) 4 == some (front+24))
  let final ← projection done ids
  return [⟨.admitted 1, ⟨initial, none⟩⟩, ⟨.removed copied popped, ⟨queue, some popped⟩⟩,
    GatewayPublish.outcomeRow popped final (GatewayPublish.result gated returned)]

def observed : List (Row Nat) :=
  [⟨.admitted 1, ⟨[1], none⟩⟩, ⟨.removed 1 1, ⟨[], some 1⟩⟩,
   ⟨.dispatchReturned 1 false, ⟨[], none⟩⟩]

deriving instance DecidableEq for GatewayTraceBridge.Row
theorem compiled_rows : replay = some observed := by decide +kernel

def ledger : GatewayLedger.Ledger Nat :=
  { pushed := [1], removed := [1], classified := [(1, .attempted false)] }

def events : List (GatewayLedger.Event Nat) :=
  [.push 1, .pop 1, .outcome 1 (.attempted false)]

theorem admitted_removed_and_failed :
    (replay >>= check {} {}) = some (ledger, events) ∧
    GatewayLedger.coherent ledger ∧ ledger.pending = [] ∧ ledger.inflight = [] := by
  rw [compiled_rows]
  have accepted : check {} {} observed = some (ledger, events) := by decide
  exact ⟨accepted, observed_order_and_accounting observed ledger events accepted, rfl, rfl⟩

#print axioms compiled_rows
#print axioms admitted_removed_and_failed
end GatewayPublishJoined
