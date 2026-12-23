import TasmotaOffImage
import TasmotaReplay

/-!
TS-D. Local ExecuteCommand("Power1 OFF", 0) through return. The RV32IMC
instructions parse the command, split the index, consume the leading
space in the payload, execute strtol, scan both token tables with real
strcasecmp, populate the mailbox, then run the same relay path as
TasmotaReplay. Service replies below are assumptions about this path.
-/
namespace TasmotaOff
open RV2Lean Machine.RiscV Tasmota

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

-- Dynamic DRAM after the TS-D linker allocation. The request is read-only
-- to the replay. The malloc model owns a separate 64-byte allocation.
def request := 0x3fca0000
def heap := 0x3fca1000

theorem dynamicLayout :
    0x3fc9c3a0 ≤ request ∧ request % 16 = 0 ∧ request + 12 ≤ heap ∧
    heap % 16 = 0 ∧ heap + 64 ≤ settings ∧ settings + 4096 ≤ sp - 2048 ∧
    sp ≤ 0x3fce0000 := by decide +kernel

/-- The old mailbox is poisoned. A default-initialized POWER_OFF payload
would make it too easy to skip proving that the command actually sets it. -/
def entry (wasOn : Bool) (hex : String := "506f77657231204f464600") : C3.Board :=
  { cpu := {pc := 0x42006ef0, memory := [], regs := fun r =>
      if r = 2 then sp else if r = 10 then request else 0}
    regions := [
      ⟨⟨sp-2048, 2048, true⟩, ""⟩,
      ⟨⟨request, 12, false⟩, hex⟩,
      ⟨⟨heap, 64, true⟩, ""⟩,
      ⟨⟨0x3fc8fa34, 28, true⟩, "ffffffffffffffffffffffffffffffffffffffffffffffffffffffff"⟩,
      wordBytes 0x3fc9b9e8, -- device groups inactive
      wordBytes 0x3fc9ba54, -- no Domoticz instance
      wordBytes (globalBase+0x8c),
      ⟨⟨globalBase+0x181,2,true⟩,""⟩,
      ⟨⟨settings+0x2fb,4,true⟩,""⟩] ++ drom ++
      ((relayStart wasOn false).regions.drop 1).filter (fun d =>
        d.region.base < 0x3fc8fa34 || 0x3fc8fa50 ≤ d.region.base) }

inductive Op where
  | expect (addr val : Nat)
  | put (addr val : Nat)
  deriving Repr

def reads (p : Nat) (xs : List Nat) := xs.zipIdx.map fun (v,i) => Op.expect (p+i) v
def places (p : Nat) (xs : List Nat) := xs.zipIdx.map fun (v,i) => Op.put (p+i) v

def applyOps : C3.Board → List Op → Option C3.Board
  | b, [] => some b
  | b, .expect p v :: xs => do
    guard (C3.load b p 1 == some v)
    applyOps b xs
  | b, .put p v :: xs => do
    let next ← C3.store b p 1 v
    applyOps next xs

structure Reply where
  value : Nat
  ops : List Op := []
  gpio : List (Nat × Nat) := []
  deriving Repr

def topic := [47,80,111,119,101,114,49,0]
def payload := [32,79,70,70,0]
def power := [80,79,87,69,82,0]

/-- Short string contracts check all bytes read, including the zero sentinel.
All remaining service calls preserve unmentioned memory, leave all registers
except a0 and pc untouched and perform no additional GPIO operations. -/
def service (s : State) : Option Reply :=
  let p := s.pc
  let a := read s 10
  let b := read s 11
  let c := read s 12
  let ra := read s 1
  if p == 0x40000374 then
    if ra == 0x42006f82 || ra == 0x42006fa8 then some ⟨4, reads a payload, []⟩
    else if ra == 0x42006b32 then some ⟨1, reads a [88,0], []⟩
    else if ra == 0x42001490 then some ⟨0, reads a [0], []⟩
    else none
  else if p == 0x400003f0 && c == 5 then
    some ⟨4, reads b payload ++ places a payload, []⟩
  else if p == 0x40000408 && b == 47 then some ⟨a, reads a topic, []⟩
  else if p == 0x40000378 && b == 0x3c1e80ac then
    some ⟨0, reads a power ++ reads b [83,69,82,73,65,76,83,69,78,68,0], []⟩
  else if p == 0x40000354 && b == 0 && c == 24 then
    some ⟨a, places a (List.replicate 24 0), []⟩
  else if p == 0x4200068a then some { value := 0x3c1e79c0 }
  else if p == 0x4201110e then some ⟨a,places a [88,0],[]⟩
  else if p == 0x4038aaa2 && a == 64 then some { value := heap }
  else if p == 0x420ad076 then some ⟨a,places a [79,70,70,0],[]⟩
  else if p == 0x4200167a then some { value := 0x3c1e79c0 }
  else if p == 0x420b8916 then some ⟨0,[],[(a,b)]⟩
  else if [0x4200172a, 0x4214f478, 0x420b654a, 0x42002040, 0x420b7ef6,
        0x4038aaaa, 0x4200169a, 0x4201d26e, 0x420016a6].contains p then some {value := 0}
  else if p == 0x4207af08 && a == 27 && ra == 0x4200df86 then some {value := 0}
  else if ra == 0x4207ae9c && (a == 27 || a == 207) && drivers.contains p then
    some {value := 0}
  else none

/-- The word read at the start of strcmp is unaligned after skipping the
space in "Power1 OFF". The base C3 model rejects it. This explicit
environment rule assumes little-endian unaligned RAM support for just
that one linked instruction, with each byte checked for readability. -/
def wordRead (b : C3.Board) (w : Nat) (d a : Reg) (imm : Int) : Option C3.Board := do
  let p := addr b.cpu a imm
  guard (p % 4 != 0 && 0x3fc80000 ≤ p && p+4 ≤ 0x3fce0000)
  let v₀ ← C3.load b p 1
  let v₁ ← C3.load b (p+1) 1
  let v₂ ← C3.load b (p+2) 1
  let v₃ ← C3.load b (p+3) 1
  let cpu := C.fall w (write b.cpu d (v₀ + v₁*256 + v₂*65536 + v₃*16777216))
  return {b with cpu := {cpu with events := cpu.events ++ [.load p 4]}}

def machine (image : C.Image) (b : C3.Board) : Option C3.Board := do
  if b.cpu.pc == 0x4038ae74 && read b.cpu 10 % 4 != 0 then
    guard (!b.cpu.halted && b.cpu.trap.isNone && image.base ≤ b.cpu.pc)
    let (w,.lw d a imm) ← C3.fetch image.text (b.cpu.pc - image.base) | none
    wordRead b w d a imm
  else C3.step image b .run

structure Log extends Trace where
  route : List (Nat × Nat × Nat × Nat) := []

def observe (b : C3.Board) (log : List (Nat × Nat × Nat × Nat)) :=
  let pc := b.cpu.pc
  if pc == 0x4200fcfa then log ++ [(pc,read b.cpu 10,read b.cpu 11,read b.cpu 12)]
  else if pc == 0x420014fc || pc == 0x42006d5a then log ++ [(pc,read b.cpu 10,0,0)]
  else log

def step (t : Log) : Option Log := do
  let b := t.board
  match service b.cpu with
  | none =>
    let image ← code b.cpu.pc
    return {t with board := ← machine image b, route := observe b t.route}
  | some reply =>
    let v ← applyOps b reply.ops
    return {t with board := returned v reply.value, gpio := t.gpio ++ reply.gpio, calls := t.calls ++ [b.cpu.pc]}

def run : Nat → Log → Option Log
  | 0, _ => none
  | fuel+1, t => do
    if t.board.cpu.pc == 0 then return t
    run fuel (← step t)

def summary (t : Log) :=
  (t.gpio, t.route, t.calls, read t.board.cpu 2, t.board.cpu.pc, t.board.io,
   C3.load t.board 0x3fc8fa36 2,
   C3.load t.board 0x3fc8fa40 4, C3.load t.board (globalBase+0xb4) 4)

def callbacksThroughReturn (_wasOn : Bool) :=
  [0x40000374,0x400003f0,0x40000374,0x4200068a,0x4200068a,0x4200068a,0x4200068a,
   0x4201110e,0x40000374,0x40000408,0x40000378,0x4200172a,0x4038aaa2,0x420ad076,
   0x4214f478,0x420b654a,0x42002040,0x420b7ef6,0x40000354,0x40000374] ++
   drivers ++ [0x4207af08] ++ drivers ++ [0x420b8916,0x4201d26e,0x420016a6] ++ [0x4200167a,0x4038aaaa,0x4200169a]

def route : List (Nat × Nat × Nat × Nat) :=
  [(0x42006d5a,0,0,0), (0x420014fc,9,0,0), (0x4200fcfa,1,0,0)]

def initial (wasOn : Bool) : Log := { board := entry wasOn }
def verdict (wasOn : Bool) :=
  ([(5,0)], route, callbacksThroughReturn wasOn, sp, 0, ([] : List C3.Effect),
   some 7, some 0, some 0)

end TasmotaOff
