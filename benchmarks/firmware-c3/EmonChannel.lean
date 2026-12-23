import EmonBinary

/-! EM-D registration and sensor forwarding. Each register call reuses
the previous slot table, with the next entry PC supplied at setup gaps.
The converter's 32-bit return value is an input. This does not assert
decimal exactness, key-lookup correctness, or UART reachability. -/
namespace EmonChannel
open RV2Lean Machine.RiscV EmonWindows EmonBinary
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def table := obj + 0x424

def setup : C3.Board :=
  { cpu := {pc := registerV.base, memory := [], regs := fun r =>
      if r = 9 then 0x3fc95000 else if r = 18 then obj else 0}
    regions := [tagV, tagP, tagE, ⟨⟨table, 28, true⟩, String.ofList (List.replicate 56 '0')⟩] }

def registered := do
  let v ← run [registerV, registerSensor] setup 16
  guard (v.cpu.pc == 0x420108cc)
  let p ← run [registerP, registerSensor] {v with cpu := {v.cpu with pc := registerP.base}} 16
  guard (p.cpu.pc == 0x4201094c)
  run [registerE, registerSensor] {p with cpu := {p.cpu with pc := registerE.base}} 15

def slot (b : C3.Board) (i : Nat) :=
  (C3.load b (table+8*i) 4, C3.load b (table+8*i+4) 4)

theorem setupBindsAllThree :
    registered.map (fun b => (b.cpu.pc, C3.load b (table+24) 4)) =
      some (0x420109c6, some 3) ∧
    registered.map (slot · 0) = some (some tagV.region.base, some 0x3fc94e78) ∧
    registered.map (slot · 1) = some (some tagP.region.base, some 0x3fc94e2c) ∧
    registered.map (slot · 2) = some (some tagE.region.base, some 0x3fc94de0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Isolate the callee return. Keep the entire registered memory image and
supply only the register context consumed by the three linked instructions. -/
def returned (b : C3.Board) (i bits : Nat) : C3.Board :=
  { b with cpu := {pc := 0x420117d6, memory := [], regs := fun r =>
    if r = 8 then table+8*i else if r = 10 then bits else 0} }

def publish (b : C3.Board) (i bits : Nat) :=
  (C3.run sensor (returned b i bits) [.run, .run, .run]).map fun out =>
    (out.cpu.pc, read out.cpu 10, read out.cpu 11)

theorem forward (b : C3.Board) (i bits ptr : Nat) (bounded : i < 3)
    (found : C3.load b (table+8*i+4) 4 = some ptr) :
    publish b i bits = some (0x42017e3e, mask ptr, mask bits) := by
  let start := returned b i bits
  let moved := {start with cpu := {write start.cpu 11 (0 + mask bits) with pc := 0x420117d8}}
  let loaded := {moved with cpu := {write moved.cpu 10 ptr with
    pc := 0x420117da, events := [.load (table+8*i+4) 4]}}
  have hm : C3.step sensor start .run = some moved := by
    rw [C3Segments.step_from_fetch sensor start 2 (.add 11 0 10) rfl
      (by rw [show start.cpu.pc = 0x420117d6 from rfl]; decide +kernel)
      (by rw [show start.cpu.pc = 0x420117d6 from rfl]; decide +kernel)]
    rfl
  have addrOk : addr moved.cpu 8 4 = table+8*i+4 := by
    have possibilities : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases possibilities with rfl | rfl | rfl <;> rfl
  have hl : C3.step sensor moved .run = some loaded := by
    rw [C3Segments.step_from_fetch sensor moved 2 (.lw 10 8 4) rfl
      (by rw [show moved.cpu.pc = 0x420117d8 from rfl]; decide +kernel)
      (by rw [show moved.cpu.pc = 0x420117d8 from rfl]; decide +kernel)]
    have hload : C3.load moved (table+8*i+4) 4 = some ptr := found
    simp only [C3.execute, C3.readMem, addrOk, hload]
    rfl
  have hj : C3.step sensor loaded .run = some {loaded with cpu :=
      {write loaded.cpu 1 0x420117de with pc := 0x42017e3e}} := by
    rw [C3Segments.step_from_fetch sensor loaded 4 (.jal 1 0x6664) rfl
      (by rw [show loaded.cpu.pc = 0x420117da from rfl]; decide +kernel)
      (by rw [show loaded.cpu.pc = 0x420117da from rfl]; decide +kernel)]
    have dest : unsigned (Int.ofNat loaded.cpu.pc + 0x6664) = 0x42017e3e := by
      rw [show loaded.cpu.pc = 0x420117da from rfl]
      decide +kernel
    simp only [C3.execute, C.execute, C.jumpTo, dest,
      show (0x42017e3e : Nat) % 2 = 0 by decide, ite_true, Option.map_some]
    rfl
  let result := fun out : C3.Board => (out.cpu.pc, read out.cpu 10, read out.cpu 11)
  change ((C3.step sensor start .run).bind
    (fun s => C3.run sensor s [.run, .run])).map result = _
  rw [hm]
  change ((C3.step sensor moved .run).bind (fun s => C3.run sensor s [.run])).map result = _
  rw [hl]
  change ((C3.step sensor loaded .run).bind some).map result = _
  rw [hj]
  change some (0x42017e3e, mask (mask ptr), mask (mask (0 + mask bits))) = _
  simp [mask]

/-- The null result skips both conversion and publication. A non-null
result heads to the argument setup for asFloat. -/
theorem lookupGate (b : C3.Board)
    (pc : b.cpu.pc = 0x420117ce) (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true) :
    C3.step sensor b .run = some {b with cpu := {b.cpu with pc :=
      if (read b.cpu 10) = 0 then 0x420117de else 0x420117d0}} := by
  rw [C3Segments.step_from_fetch sensor b 2 (.beq 10 0 16) ready
    (by rw [pc]; decide +kernel) (by rw [pc]; decide +kernel)]
  simp only [C3.execute, C.execute, C.choose, C.fall, branch, pc, Option.map_some,
    show read b.cpu 0 = 0 from rfl]
  split <;> rfl

/-- Compose the linked registration trace with forwarding for every
binary32 bit pattern, retaining the table in the same board. Entry into
the correct slot and the conversion result are explicit inputs. -/
theorem registeredForwarding :
    ∃ b, registered = some b ∧ ∀ bits : Nat,
      publish b 0 bits = some (0x42017e3e, 0x3fc94e78, mask bits) ∧
      publish b 1 bits = some (0x42017e3e, 0x3fc94e2c, mask bits) ∧
      publish b 2 bits = some (0x42017e3e, 0x3fc94de0, mask bits) := by
  obtain ⟨_, hv, hp, he⟩ := setupBindsAllThree
  cases h : registered with
  | none => rw [h] at hv; contradiction
  | some b =>
    refine ⟨b, rfl, fun bits => ?_⟩
    rw [h, Option.map_some, Option.some.injEq] at hv hp he
    exact ⟨forward b 0 bits 0x3fc94e78 (by decide) (congrArg Prod.snd hv),
           forward b 1 bits 0x3fc94e2c (by decide) (congrArg Prod.snd hp),
           forward b 2 bits 0x3fc94de0 (by decide) (congrArg Prod.snd he)⟩

#print axioms lookupGate
#print axioms setupBindsAllThree
#print axioms forward
#print axioms registeredForwarding

/-- Fixture allocations above the linked end of static DRAM. The sensor
addresses and registration base above are linked data, not scratch RAM. -/
def parser : Nat := 0x3fca6100
def variant : Nat := 0x3fca6200

/-- The contiguous numeric token is already in the JSON deserializer's
buffer. The compiled code supplies the terminator. The last input byte
below is deliberately nonzero. -/
def token : C3.Board :=
  { cpu := {pc := numericCall.base, memory := [], regs := fun r =>
      if r = 2 then sp else if r = 8 then parser else if r = 9 then 8 else
      if r = 18 then variant else 0}
    regions := [
      ⟨⟨parser+28, 4, false⟩, "00000000"⟩,
      ⟨⟨parser+32, 9, true⟩, "3136373737323137ff"⟩,
      ⟨⟨variant, 8, true⟩, "0000000000000000"⟩,
      ⟨⟨sp-32, 48, true⟩, String.ofList (List.replicate 96 '0')⟩] }

def tokenRun (n : Nat) := run [numericCall, parseToken, integerResult, tokenEpilogue,
    unsignedCase, setInteger] token n

/-- Execute the token parser, supply the resulting member at the lookup
boundary, and follow the linked asFloat conversion to __floatunsisf.
The ROM result is supplied as an argument. -/
def convertToken (resultBits : Nat) := do
  let b ← tokenRun 220
  guard (b.cpu.pc == 0x42012e5a)
  let found := {b with cpu := {write b.cpu 10 variant with pc := 0x420117ce}}
  let rom ← run [sensor, asFloat, unsignedToFloat] found 25
  let after ← resume 0x40000810 resultBits rom
  let done ← run [unsignedToFloat] after 5
  return ((C3.load b variant 4, C3.load b (variant+4) 1),
    (read rom.cpu 10, read rom.cpu 1), done.cpu.pc, read done.cpu 10)

/-- With round-to-nearest ties-to-even, 2^24 + 1 is halfway between
2^24 and 2^24 + 2. The lower neighbor has even significand. The proof
checks the ROM input and propagation of a supplied ROM answer. -/
theorem roundedIntegerWitness :
    convertToken 0x4b800000 =
      some ((some 16777217, some 10), (16777217, 0x420115dc), 0x420117d6, 0x4b800000) :=
  by decide +kernel

#print axioms roundedIntegerWitness
end EmonChannel
