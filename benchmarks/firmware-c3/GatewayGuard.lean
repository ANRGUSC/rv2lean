import GatewayEdge
import GatewayPublishImage
import GatewayLedger

/-! GW-D control-flow witnesses. Start at the timed enqueue or ordinary
emptyQueue entry. The semaphore, logger, serializer and JSON allocator
are explicit ABI handoffs. Only the compiled queue caller, slot traversal,
deque distance, inline destructor and return instructions are executed. -/
namespace GatewayGuard
open Machine.RiscV RV2Lean GatewayQueueLocal GatewayLedger
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def producerGuard : C.Image := ⟨0x42055426, 0x42055426,
  [.half 0x5d 0x71, .half 0x4e 0xde, .full (0xb7, 0x29, 0xca, 0x3f),
   .full (0x37, 0x27, 0xca, 0x3f), .full (0x83, 0xa7, 0x89, 0xd2), .half 0x3e 0xd6,
   .half 0x81 0x47, .full (0x83, 0x27, 0x87, 0xc7), .half 0x86 0xc6,
   .half 0xa2 0xc4, .half 0x85 0x07, .half 0xa6 0xc2,
   .half 0xca 0xc0, .full (0x23, 0x2c, 0xf7, 0xc6), .full (0x83, 0x47, 0x05, 0x02),
   .full (0x93, 0xf7, 0x07, 0x06), .half 0x81 0xcb, .half 0xaa 0x84,
   .half 0x08 0x4d, .half 0x2e 0x84, .half 0x01 0x49,
   .half 0x15 0xed, .full (0x63, 0x11, 0x09, 0x04)]⟩

def producerLog : C.Image := ⟨0x42055464, 0x42055464,
  [.full (0xb7, 0x85, 0x18, 0x3c), .full (0x37, 0x95, 0xc9, 0x3f), .full (0x93, 0x85, 0x05, 0x73),
   .full (0x13, 0x05, 0x45, 0x80), .full (0xef, 0x30, 0xbf, 0xdd), .full (0xb7, 0x27, 0xca, 0x3f),
   .half 0x2d 0x47, .full (0x23, 0xa4, 0xe7, 0xc8), .half 0x05 0x44,
   .half 0x32 0x57, .full (0x83, 0xa7, 0x89, 0xd2), .half 0xb9 0x8f,
   .half 0x01 0x47, .full (0x63, 0x8a, 0x07, 0x0e)]⟩

def producerCount : C.Image := ⟨0x4205549a, 0x4205549a,
  [.half 0x05 0x09, .full (0xef, 0x10, 0x4e, 0xbb), .half 0x7d 0xbf,
   .full (0x83, 0xa6, 0xc1, 0xd0), .half 0xc5 0x47, .full (0x63, 0xd6, 0xd7, 0x02),
   .full (0x37, 0x86, 0x18, 0x3c), .full (0x37, 0x95, 0xc9, 0x3f), .full (0x13, 0x06, 0x86, 0x74),
   .half 0x8d 0x45, .full (0x13, 0x05, 0x45, 0x80), .full (0xef, 0xf0, 0x9e, 0xde),
   .full (0x37, 0x27, 0xca, 0x3f), .full (0x83, 0x27, 0xc7, 0xc7), .half 0x01 0x44,
   .half 0x85 0x07, .full (0x23, 0x2e, 0xf7, 0xc6), .half 0x4d 0xbf]⟩

def producerTake : C.Image := ⟨0x420554d4, 0x420554d4,
  [.full (0x13, 0x85, 0x84, 0x01), .half 0x7c 0x08, .half 0x6c 0x00,
   .full (0x13, 0x09, 0x41, 0x01), .half 0x3e 0xca, .half 0x02 0xcc,
   .full (0x23, 0x0e, 0x01, 0x00), .half 0x4a 0xc6, .half 0x02 0xc8,
   .full (0xef, 0xf0, 0x4f, 0xc6), .full (0x93, 0x05, 0x80, 0x3e), .full (0x33, 0x04, 0xb4, 0x02),
   .full (0xb7, 0x24, 0xca, 0x3f), .full (0x03, 0xa5, 0x44, 0xc6), .full (0xb3, 0x55, 0xb4, 0x02),
   .full (0x97, 0x60, 0x33, 0xfe), .full (0xe7, 0x80, 0xc0, 0x55), .half 0x05 0xed,
   .full (0xb7, 0x85, 0x18, 0x3c), .full (0x37, 0x95, 0xc9, 0x3f), .full (0x93, 0x85, 0xc5, 0x32),
   .full (0x13, 0x05, 0x45, 0x80), .full (0xef, 0x30, 0x1f, 0xd3), .full (0xb7, 0x27, 0xca, 0x3f),
   .half 0x2d 0x47, .full (0x23, 0xa4, 0xe7, 0xc8), .full (0x37, 0x27, 0xca, 0x3f),
   .full (0x83, 0x27, 0xc7, 0xc7), .half 0x01 0x44, .half 0x85 0x07,
   .full (0x23, 0x2e, 0xf7, 0xc6), .half 0x4a 0x85, .full (0xef, 0x70, 0xac, 0x82),
   .half 0x89 0xb7]⟩

def producerExit : C.Image := ⟨0x42055582, 0x42055582,
  [.half 0xb6 0x40, .half 0x22 0x85, .half 0x26 0x44,
   .half 0x96 0x44, .half 0x06 0x49, .half 0xf2 0x59,
   .half 0x61 0x61, .half 0x82 0x80]⟩

def consumerGuard : C.Image := ⟨0x42054026, 0x42054026,
  [.half 0x15 0x71, .half 0xa6 0xcb, .full (0xb7, 0xb5, 0xc9, 0x3f),
   .full (0xb7, 0x24, 0xca, 0x3f), .full (0x37, 0xb5, 0xc9, 0x3f), .full (0x83, 0xa7, 0x84, 0xd2),
   .half 0x3e 0xdf, .half 0x81 0x47, .full (0x93, 0x85, 0x05, 0x64),
   .full (0x13, 0x05, 0x05, 0x65), .half 0x86 0xcf, .half 0xa2 0xcd,
   .half 0xca 0xc9, .half 0xce 0xc7, .half 0xd2 0xc5,
   .full (0xef, 0xe0, 0x0f, 0xb6), .full (0x23, 0xa6, 0xa1, 0xd0), .full (0xb7, 0x27, 0xca, 0x3f),
   .full (0x03, 0xa7, 0x47, 0xc7), .full (0x63, 0x54, 0xa7, 0x00), .full (0x23, 0xaa, 0xa7, 0xc6),
   .full (0x63, 0x5d, 0xa0, 0x04)]⟩

def consumerTake : C.Image := ⟨0x4205406c, 0x4205406c,
  [.half 0x01 0x46, .full (0x93, 0x05, 0x00, 0x40), .half 0x08 0x10,
   .full (0xef, 0x30, 0x6e, 0x9a), .full (0x13, 0x09, 0x81, 0x02), .half 0x4a 0x85,
   .full (0xef, 0x10, 0x2f, 0xa0), .full (0xb7, 0x29, 0xca, 0x3f), .half 0x2a 0xc4,
   .full (0x03, 0xa5, 0x49, 0xc6), .half 0x2e 0xc6, .half 0x85 0x65,
   .full (0x93, 0x85, 0x85, 0xbb), .full (0x97, 0x80, 0x33, 0xfe), .full (0xe7, 0x80, 0xc0, 0x9c),
   .half 0x0d 0xed, .full (0xb7, 0x85, 0x18, 0x3c), .full (0x37, 0x95, 0xc9, 0x3f),
   .full (0x93, 0x85, 0xc5, 0x32), .full (0x13, 0x05, 0x45, 0x80), .full (0xef, 0x50, 0x0f, 0x9a),
   .full (0xb7, 0x27, 0xca, 0x3f), .half 0x2d 0x47, .full (0x23, 0xa4, 0xe7, 0xc8),
   .half 0x08 0x10, .full (0xef, 0x30, 0x8e, 0xb5)]⟩

def consumerCheck : C.Image := ⟨0x420540c2, 0x420540c2,
  [.half 0x7a 0x57, .full (0x83, 0xa7, 0x84, 0xd2), .half 0xb9 0x8f,
   .half 0x01 0x47, .half 0xf9 0xc7]⟩

def consumerExit : C.Image := ⟨0x4205419a, 0x4205419a,
  [.half 0xfe 0x40, .half 0x6e 0x44, .half 0xde 0x44,
   .half 0x4e 0x49, .half 0xbe 0x49, .half 0x2e 0x4a,
   .half 0x2d 0x61, .half 0x82 0x80]⟩

def cached := 0x3fc94d0c
def highWater := 0x3fca1c74
def received := 0x3fca1c78
def blocked := 0x3fca1c7c
def stateWord := 0x3fca1c88
def handle := 0x3fca5a00
def doc := 0x3fca6800
def caller := 0x42000040

-- The two lengths need not agree. The producer inspects the cached word
-- before locking; the consumer refreshes it from the two deque iterators.
def board (producer hasSlot : Bool) (cache : String) (finish : String) : C3.Board :=
  { cpu := { pc := if producer then producerGuard.entry else consumerGuard.entry,
             memory := [], regs := fun r =>
               if r = 1 then caller else if r = 2 then stack else if r = 3 then 0x3fc95000
               else if r = 10 then doc else if r = 11 then 25 else 0 },
    regions := [
      ⟨⟨stack-224, 224, true⟩, ""⟩,
      ⟨⟨0x3fca1d28, 4, false⟩, "12345678"⟩,
      ⟨⟨highWater, 24, true⟩, ""⟩, ⟨⟨cached, 4, true⟩, cache⟩,
      ⟨⟨0x3fca1c64, 4, false⟩, "005aca3f"⟩,
      ⟨⟨doc+24, 4, false⟩, if hasSlot then "4068ca3f" else "00000000"⟩,
      ⟨⟨doc+32, 1, false⟩, "40"⟩,
      ⟨⟨doc+64, 16, false⟩, ""⟩,
      ⟨⟨q+8, 16, true⟩, "0060ca3f0060ca3ff861ca3f0880ca3f"⟩,
      ⟨⟨q+24, 16, true⟩, finish ++ "0060ca3ff861ca3f0880ca3f"⟩] }

-- External return: keep memory and all other registers. The call PC and
-- the link register are obtained by running the caller instructions.
def abi (b : C3.Board) (callee value : Nat) : Option C3.Board := do
  guard (b.cpu.pc == callee)
  return {b with cpu := {write b.cpu 10 value with pc := read b.cpu 1}}

def runN (code : C.Image) (b : C3.Board) (n : Nat) :=
  C3.run code b (List.replicate n .run)

inductive Decision where
  | rejected (why : Rejection)
  | pushEntry
  | readEntry
  deriving DecidableEq, Repr

abbrev Observation := Decision × C3.Board

def producerReturn (why : Rejection) (b : C3.Board) : Option Observation := do
  let canary ← runN producerLog b 5
  let done ← runN producerExit canary 8
  guard (done.cpu.pc == caller && read done.cpu 2 == stack)
  return (.rejected why, done)

def serialize (b : C3.Board) : Option C3.Board := do
  -- Model a successful serializer producing {"v":1} including its NUL.
  let start ← abi b 0x42054950 7
  let obj := stack - 80 + 20
  guard (C3.load start obj 4 == some (obj+8))
  let first ← C3.store start (obj+8) 4 0x2276227b
  let second ← C3.store first (obj+12) 4 0x007d313a
  C3.store second (obj+4) 4 7

def producer (initial : C3.Board) (mutex : Nat) : Option Observation := do
  let zero ← runN producerGuard initial 17
  let start ← runN producerGuard zero 5
  if start.cpu.pc == 0x42055460 then
    let empty ← runN producerGuard start 1
    let log ← runN producerLog empty 5
    let returned ← abi log 0x4204924e 0
    producerReturn .empty (← runN producerLog returned 4)
  else
    let slot ← runN producerCount start 2
    let next ← runN GatewayPublishImage.nextSlot slot 4
    let back ← runN producerCount next 1
    let guardPC ← runN producerGuard back 2
    let size ← runN producerCount guardPC 3
    if size.cpu.pc == 0x420554ac then
      let log ← runN producerCount size 6
      let returned ← abi log 0x420452a6 0
      producerReturn .full (← runN producerCount returned 6)
    else
      let serialized ← serialize (← runN producerTake size 10)
      let take ← runN producerTake serialized 7
      guard (read take.cpu 10 == handle && read take.cpu 11 == 25)
      let locked ← abi take 0x4038ba60 mutex
      let branch ← runN producerTake locked 1
      if branch.cpu.pc == 0x42055544 then
        return (.pushEntry, branch)
      else
        let log ← runN producerTake branch 5
        let returned ← abi log 0x4204924e 0
        let drop ← runN producerTake returned 10
        let disposed ← runN dispose drop 5
        producerReturn .producerMutexTimeout (← runN producerTake disposed 1)

def consumerReturn (why : Rejection) (b : C3.Board) : Option Observation := do
  let canary ← runN consumerCheck b 5
  let done ← runN consumerExit canary 8
  guard (done.cpu.pc == caller && read done.cpu 2 == stack)
  return (.rejected why, done)

def consumer (initial : C3.Board) (mutex : Nat) : Option Observation := do
  let distance ← runN consumerGuard initial 16
  let measured ← runN GatewayEdge.distance distance 23
  let update ← runN consumerGuard measured 4
  let branch ← runN consumerGuard update (if update.cpu.pc == 0x42054064 then 2 else 1)
  if branch.cpu.pc == consumerCheck.entry then
    consumerReturn .emptyDrain branch
  else
    let construct ← runN consumerTake branch 4
    let prepared ← abi construct 0x4203721a 0
    let convert ← runN consumerTake prepared 3
    let converted ← abi convert 0x42045280 0
    let take ← runN consumerTake converted 8
    guard (read take.cpu 10 == handle && read take.cpu 11 == 3000)
    let locked ← abi take 0x4038ba60 mutex
    let check ← runN consumerTake locked 1
    if check.cpu.pc == 0x420540d6 then
      return (.readEntry, check)
    else
      let log ← runN consumerTake check 5
      let returned ← abi log 0x4204924e 0
      let clear ← runN consumerTake returned 5
      consumerReturn .consumerMutexTimeout (← abi clear 0x42037416 0)

def summary (x : Observation) :=
  let b := x.2
  (x.1, b.cpu.pc, read b.cpu 10, C3.load b cached 4, C3.load b received 4,
    C3.load b blocked 4, C3.load b stateWord 4,
    b.writes.all (fun w => w.1 < q || q + 40 ≤ w.1))

def noSlot := board true false "12000000" "b061ca3f"
def fullQueue := board true true "12000000" "b061ca3f"
def hasRoom := board true true "11000000" "9861ca3f"
def noItems := board false false "11000000" "0060ca3f"
def oneItem := board false false "00000000" "1860ca3f"

/-- The no-op precedes the capacity check even when the cache says full.
The last bit certifies that no written byte lies in the deque object. -/
theorem emptyReturnsTrue : (producer noSlot 1).map summary =
    some (.rejected .empty, caller, 1, some 18, some 1, some 0, some 11, true) := by rfl

theorem fullReturnsFalse : (producer fullQueue 1).map summary =
    some (.rejected .full, caller, 0, some 18, some 1, some 1, some 0, true) := by rfl

theorem producerTimeout : (producer hasRoom 0).map summary =
    some (.rejected .producerMutexTimeout, caller, 0, some 17, some 1, some 1, some 11, true) := by rfl

theorem producerLockEntersPush : (producer hasRoom 1).map summary =
    some (.pushEntry, 0x42055544, 1, some 17, some 1, some 0, some 0, true) := by rfl

theorem emptyDrainRefreshesStaleLength : (consumer noItems 1).map summary =
    some (.rejected .emptyDrain, caller, 0, some 0, some 0, some 0, some 0, true) := by rfl

theorem consumerTimeout : (consumer oneItem 0).map summary =
    some (.rejected .consumerMutexTimeout, caller, 0, some 1, some 0, some 0, some 11, true) := by rfl

theorem consumerLockEntersReader : (consumer oneItem 1).map summary =
    some (.readEntry, 0x420540d6, 1, some 1, some 0, some 0, some 0, true) := by rfl

end GatewayGuard
