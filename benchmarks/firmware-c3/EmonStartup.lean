import EmonStartupWindows
import EmonBinary

/-!
Check that the AUTO mode and UART pointer assumed by the handler are
actually stored by the EM-D application. A continuous instruction slice
of global setup is replayed with returning callees, starting before s5
is assigned, and the EmonTx setup method reads the resulting mode.
This slice does not verify the effects of the other components' setup,
the scheduler, or task startup.
-/
namespace EmonStartup
open RV2Lean Machine.RiscV EmonStartupWindows
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

/-- Setup's live callee-save values at 0x42010492 are fixture inputs.
The linked BSS and the 144-byte setup frame are disjoint. Neither maps
the shared IRAM reservation at the bottom of DRAM. -/
def entry : C3.Board :=
  {cpu := {pc := configure.base, memory := [], regs := fun i =>
      if i = 2 then EmonBinary.sp else if i = 8 then 0x3fc94d04 else
      if i = 9 then 0x3fc96000 else if i = 18 then 0x3c0be73c else
      if i = 19 then 1 else if i = 24 then 4 else if i = 25 then 0x3c0b4bdc else 0}
   regions := [⟨⟨0x3fc92110,0x8070,true⟩,""⟩,⟨⟨EmonBinary.sp,144,true⟩,""⟩,
     EmonWindows.uartVtable]}

theorem frame :
    0x3fc92110 + 0x8070 = 0x3fc9a180 ∧ 0x3fc9a180 ≤ 0x3fca0000 ∧
    0x3fca0000 ≤ EmonBinary.sp ∧
    EmonBinary.sp % 16 = 0 ∧ EmonBinary.sp+144 ≤ 0x3fcc0000 := by decide +kernel

/-- The two packed fields are written via checked byte stores. The default
C3 execution model supports only naturally aligned halfwords. -/
def packed (b : C3.Board) (a r : Reg) (d : Int) : Option C3.Board := do
  guard (b.cpu.pc == 0x420104bc || b.cpu.pc == 0x420104e4)
  let p := addr b.cpu a d
  let v := read b.cpu r
  guard (p%2 == 1)
  let low ← C3.store b p 1 v
  let high ← C3.store low (p+1) 1 (v / 256)
  return {high with cpu := C.fall 4 b.cpu}

/-- Only explicit calls writing ra are summarized. ABI model with no
writes to the tracked registers or memory. The fixture begins with all
component fields zero, including both ranges passed to memset. -/
def setup : List C.Packet → C3.Board → Nat → Option (C3.Board × Nat)
  | [], b, calls => some (b,calls)
  | pkt::ps, b, calls => do
    let (w,i) ← C.unpack pkt
    guard (!b.cpu.halted && b.cpu.trap.isNone)
    let t ← match i with
      | .sh a r d => if addr b.cpu a d % 2 != 0 then packed b a r d else C3.execute b w i
      | _ => C3.execute b w i
    let call := match i with | .jal 1 _ | .jalr 1 _ _ => true | _ => false
    let next := if call then {t with cpu := {write t.cpu 10 0 with pc := read t.cpu 1}} else t
    guard (next.cpu.pc == b.cpu.pc+w)
    setup ps next (calls + if call then 1 else 0)

def active := do
  let (b,calls) ← setup configure.text entry 0
  guard (b.cpu.pc == 0x42010856 && calls == 47)
  let m ← C3.load b (EmonBinary.obj+22) 1
  let u ← C3.load b (EmonBinary.obj+8) 4
  let z ← C3.load b (EmonBinary.obj+20) 1
  let vtable ← C3.load b u 4
  guard (vtable == 0x3c0c3410 && (← C3.load b vtable 4) == 0x42018044)
  guard ((← C3.load b (EmonBinary.obj+28) 4) == 0 && (← C3.load b (EmonBinary.obj+0x422) 2) == 0)
  let start := {b with cpu := {write b.cpu 10 EmonBinary.obj with pc := enterSetup.base}}
  let called ← C3.run enterSetup start (List.replicate 6 .run)
  return (m,u,z,called.cpu.pc,read called.cpu 10)

theorem configured : active = some (2,EmonBinary.uart,0,0x42010fa0,EmonBinary.obj) := by
  decide +kernel

#print axioms configured
end EmonStartup
