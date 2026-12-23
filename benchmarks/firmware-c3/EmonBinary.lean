import EmonWindows
import EmonRestartLedger

/-! Local machine effects for EM-D. Byte identity is checked separately by
tools/firmware_emon.py. These open windows do not certify boot, TLS, parsing
of arbitrary input, memory layout, scheduler behavior or physical I/O. -/

namespace EmonBinary
open RV2Lean Machine.RiscV EmonWindows
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

/-- Unsigned decision for *all* loaded counter pairs, including equality.
The incoming registers must already have been populated by the caller. -/
theorem restartDecision (b : C3.Board) (previous count : Nat)
    (pc : b.cpu.pc = 0x42011052) (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true)
    (old : read b.cpu 15 = previous) (new : read b.cpu 9 = count) :
    C3.step compareCount b .run =
      some {b with cpu := {b.cpu with pc :=
        if count ≤ previous then 0x42011056 else 0x42011072}} := by
  have inRange : (compareCount.base ≤ b.cpu.pc && b.cpu.pc < modulus &&
      b.cpu.pc % 2 == 0) = true := by rw [pc]; decide +kernel
  have decoded : C3.fetch compareCount.text (b.cpu.pc - compareCount.base) =
      some (4, .bltu 15 9 32) := by rw [pc]; decide +kernel
  rw [C3Segments.step_from_fetch _ _ _ _ ready inRange decoded]
  simp only [C3.execute, C.execute, C.choose, old, new, C.fall, branch, pc, Option.map_some]
  by_cases h : count ≤ previous
  · rw [ite_eq_right (Nat.not_lt.mpr h), ite_eq_left h]
    rfl
  · rw [ite_eq_left (Nat.lt_of_not_ge h), ite_eq_right h]
    rfl

def obj : Nat := 0x3fc94e98
def uart : Nat := 0x3fc952d8
def sp : Nat := 0x3fca5000
def line : Nat := obj + 32

/-- Post-assembly state, line MSG:42 with the previous observation supplied
in little-endian memory. The stack frame and UART object are fixture inputs. -/
def before (previous pausedByte digitsHex : String) : C3.Board :=
  { cpu := {pc := 0x4201130a, memory := [], regs := fun r =>
      if r = 2 then sp+32 else if r = 8 then obj else if r = 9 then 6 else
      if r = 19 then line else 0}
    regions := [
      ⟨⟨line, 6, false⟩, "4d53473a" ++ digitsHex⟩,
      ⟨⟨obj+28, 4, true⟩, previous⟩,
      ⟨⟨obj+20, 1, false⟩, pausedByte⟩,
      ⟨⟨obj+22, 4, true⟩, "02010000"⟩,
      ⟨⟨obj+8, 4, false⟩, "d852c93f"⟩,
      ⟨⟨uart, 4, false⟩, "10340c3c"⟩,
      uartVtable, versionString, textPrefix,
      ⟨⟨sp-64, 96, true⟩, String.ofList (List.replicate 192 '0')⟩] }

def run (windows : List C.Image) (b : C3.Board) (n : Nat) :=
  C3Segments.run windows b (List.replicate n .run)

def throughDigits (previous pausedByte digitsHex : String) (steps : Nat) := do
  let b ← run [chooseParser] (before previous pausedByte digitsHex) 10
  let text ← run [matchPrefix, shortLine, strncmp] b 38
  run [readCount, number] text steps

def parsed (previous pausedByte digitsHex : String) :=
  throughDigits previous pausedByte digitsHex 49

def frame (previous pausedByte : String) := do
  let b ← parsed previous pausedByte "3432"
  run [compareCount, requestVersion, sendVersion, isPaused, writeByte] b 29

def uartArgs (b : C3.Board) :=
  (b.cpu.pc, read b.cpu 10, read b.cpu 12, C3.load b (read b.cpu 11) 1)

/-- Explicit local stubs. Only resume at the expected external callee.
Assume return with registers and machine memory preserved apart from a0.
No evidence that the corresponding routines have such effects. -/
def resume (target result : Nat) (b : C3.Board) : Option C3.Board := do
  guard (b.cpu.pc == target)
  return {b with cpu := {write b.cpu 10 result with pc := read b.cpu 1}}

def timer := do
  let b ← frame "2b000000" "00"
  let after ← resume 0x42018044 0 b
  run [writeByte, sendVersion] after 12

def timerArgs (b : C3.Board) :=
  ((b.cpu.pc, read b.cpu 10), (read b.cpu 11, read b.cpu 12),
   C3.load b (read b.cpu 13) 4, C3.load b (read b.cpu 13+4) 4)

def finishCall := do
  let t ← timer
  let after ← resume 0x4200e8f4 0 t
  run [sendVersion, compareCount] after 5

/-- Scheduler witness consuming the linked callback and capture.
Delivery and continued availability of the callback bytes in this
fixture are assumptions. This does not model the timer queue. -/
def logged := do
  let t ← timer
  guard (t.cpu.pc == 0x4200e8f4)
  let ptr := read t.cpu 13
  let fn ← C3.load t ptr 4
  let done ← finishCall
  let b := {done with cpu := {write done.cpu 10 ptr with pc := fn}}
  run [callback, sendCommand, isPaused] b 26

def atLength := do
  let b ← logged
  let after ← resume 0x4200f380 0 b
  run [sendCommand] after 4

def version := do
  let b ← atLength
  let after ← resume 0x40000374 1 b
  run [sendCommand] after 6

def newline := do
  let b ← version
  let after ← resume 0x42018044 0 b
  run [sendCommand, writeByte] after 16

theorem parserLoadsCount :
    (parsed "2b000000" "00" "3432").map (fun b => (b.cpu.pc, read b.cpu 15, read b.cpu 9)) =
        some (0x42011052, 43, 42) := by rfl

theorem requestAndCallback :
    (frame "2b000000" "00").map uartArgs = some (0x42018044, uart, 1, some 10) ∧
    timer.map timerArgs = some ((0x4200e8f4, obj), (1, 250), some 0x42011522, some obj) ∧
    finishCall.map (fun b => (b.cpu.pc, C3.load b (obj+28) 4)) = some (0x4201105e, some 42) ∧
    version.map uartArgs = some (0x42018044, uart, 1, some 118) ∧
    newline.map uartArgs = some (0x42018044, uart, 1, some 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def afterCompare (previous : String) := do
  let b ← parsed previous "00" "3432"
  C3.step compareCount b .run

def paused := do
  let b ← parsed "2b000000" "01" "3432"
  run [compareCount, requestVersion, sendVersion, isPaused] b 18

theorem controls :
    (afterCompare "2a000000").map (·.cpu.pc) = some 0x42011056 ∧
    (afterCompare "29000000").map (·.cpu.pc) = some 0x42011072 ∧
    (throughDigits "2b000000" "00" "7832" 22).map (·.cpu.pc) = some 0x42011066 ∧
    paused.map (·.cpu.pc) = some 0x42010f98 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The counter comparison in the image and the ledger agree on selecting
the restart arm whenever the loaded numbers match the parsed inputs. -/
theorem parsedRestart (b : C3.Board) (st : EmonRestartLedger.Observer) (digits : List Nat)
    (pc : b.cpu.pc = 0x42011052) (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true)
    (active : st.active = true) (unpaused : st.paused = false)
    (old : read b.cpu 15 = st.previous)
    (new : read b.cpu 9 = EmonRestartLedger.decimal (EmonRestartLedger.digits digits))
    (positive : 0 < read b.cpu 9) (restart : read b.cpu 9 ≤ st.previous) :
    C3.step compareCount b .run = some {b with cpu := {b.cpu with pc := 0x42011056}} ∧
    (EmonRestartLedger.onRestartReading st
      (EmonRestartLedger.decimal (EmonRestartLedger.digits digits))).timer = true := by
  constructor
  · rw [restartDecision b st.previous (read b.cpu 9) pc ready old rfl, ite_eq_left restart]
  · rw [← new]
    exact (EmonRestartLedger.queued_then_emitted st _ active unpaused positive restart).1

#print axioms controls
#print axioms parsedRestart
#print axioms requestAndCallback
#print axioms restartDecision
#print axioms parserLoadsCount
end EmonBinary
