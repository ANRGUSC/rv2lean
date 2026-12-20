import RV2Lean.C3Segments

/-! Compiled OpenMQTTGateway benign MQTT configuration gate, ending at shared
cleanup or the publication path entry. This does not model publication. -/
namespace GatewayMQTTGate
open Machine.RiscV RV2Lean

set_option maxRecDepth 8192

def code : C.Image := ⟨0x42053fbe, 0x42053fbe,
  [.full (0x03, 0xc5, 0x07, 0x00), .half 0x0d 0xcd,
   .full (0x83, 0xc7, 0x37, 0x00), .half 0x01 0x45,
   .half 0x8d 0xeb]⟩

def configBase : Nat := 0x3fc9acc8
def cleanup : Nat := 0x42053ffc
def publishPath : Nat := 0x42053fcc

def setPC (b : C3.Board) (pc : Nat) : C3.Board := {b with cpu := {b.cpu with pc := pc}}

def regLoad (b : C3.Board) (d : Reg) (v pc addr : Nat) : C3.Board :=
  { b with cpu := { write b.cpu d v with
      pc := pc
      events := b.cpu.events ++ [.load addr 1] }}

private theorem stepAt (b : C3.Board) (pc w : Nat) (i : Instr)
    (same : b.cpu.pc = pc)
    (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true)
    (inRange : (code.base ≤ pc && pc < modulus && pc % 2 == 0) = true)
    (decoded : C3.fetch code.text (pc - code.base) = some (w, i)) :
    C3.step code b .run = C3.execute b w i :=
  C3Segments.step_from_fetch code b w i ready
    ((congrArg (fun n => code.base ≤ n && n < modulus && n % 2 == 0) same).trans inRange)
    ((congrArg (fun n => C3.fetch code.text (n - code.base)) same).trans decoded)

private theorem byteRead (b : C3.Board) (d : Reg) (off : Int) (a v pc target : Nat)
    (basePC : b.cpu.pc = pc) (address : addr b.cpu 15 off = a)
    (nextPC : mask (pc + 4) = target) (available : C3.load b a 1 = some v) :
    C3.execute b 4 (.lbu d 15 off) = some (regLoad b d v target a) := by
  simp only [C3.execute, C3.readMem, address, available]
  have writePC : (write b.cpu d v).pc = b.cpu.pc := by
    unfold write
    split <;> rfl
  change some { b with cpu := { write b.cpu d v with
    pc := mask ((write b.cpu d v).pc + 4)
    events := (write b.cpu d v).events ++ [Event.load a 1] } } = _
  rw [writePC, basePC, nextPC]
  unfold regLoad write
  split <;> rfl

theorem gate_effect (b : C3.Board)
    (site : b.cpu.pc = 0x42053fbe) (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true)
    (baseReg : read b.cpu 15 = configBase)
    (f g : Nat) (flag : C3.load b configBase 1 = some f) (boundedF : f < 256)
    (offline : f ≠ 0 → C3.load b (configBase+3) 1 = some g) (boundedG : g < 256) :
    ∃ out, C3.run code b (if f = 0 then [.run,.run] else [.run,.run,.run,.run,.run]) = some out ∧
      out.cpu.pc = (if f = 0 ∨ g ≠ 0 then cleanup else publishPath) ∧
      read out.cpu 10 = 0 ∧ out.writes = b.writes ∧ out.io = b.io ∧ out.cpu.memory = b.cpu.memory := by
  let b1 := regLoad b 10 f 0x42053fc2 configBase
  let b2 := setPC b1 0x42053fc4
  let b3 := regLoad b2 15 g 0x42053fc8 (configBase+3)
  let b4 := { b3 with cpu := { write b3.cpu 10 0 with pc := 0x42053fca } }
  have r1 : (!b1.cpu.halted && b1.cpu.trap.isNone) = true := ready
  have r2 : (!b2.cpu.halted && b2.cpu.trap.isNone) = true := ready
  have r3 : (!b3.cpu.halted && b3.cpu.trap.isNone) = true := ready
  have r4 : (!b4.cpu.halted && b4.cpu.trap.isNone) = true := ready
  have a0 : addr b.cpu 15 0 = configBase := by
    unfold addr
    rw [baseReg]
    decide +kernel
  have s1 : C3.step code b .run = some b1 := by
    rw [stepAt b 0x42053fbe 4 (.lbu 10 15 0) site ready (by decide +kernel) (by decide +kernel)]
    exact byteRead b 10 0 configBase f 0x42053fbe 0x42053fc2 site a0 (by decide +kernel) flag
  have gotF : read b1.cpu 10 = f := by
    have h : f < modulus := by change f < 4294967296; omega
    simp [b1, regLoad, Machine.RiscV.read, write, mask, Nat.mod_eq_of_lt h]
  have zero1 : read b1.cpu 0 = 0 := rfl
  have s2raw := stepAt b1 0x42053fc2 2 (.beq 10 0 58) rfl r1 (by decide +kernel) (by decide +kernel)
  by_cases h : f = 0
  · let out := setPC b1 cleanup
    have s2 : C3.step code b1 .run = some out := by
      rw [s2raw]
      have pc1 : b1.cpu.pc = 0x42053fc2 := rfl
      simp [C3.execute,C.execute,C.choose,zero1,gotF,h,Machine.RiscV.branch,pc1,unsigned,modulus,
        out,setPC,cleanup]
    refine ⟨out, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · simp [h, C3.run, List.foldlM, s1, s2]
    · simp [h, out, setPC]
    · change read b1.cpu 10 = 0
      exact gotF.trans h
  · have s2 : C3.step code b1 .run = some b2 := by
      rw [s2raw]
      have pc1 : b1.cpu.pc = 0x42053fc2 := rfl
      simp [C3.execute,C.execute,C.choose,zero1,gotF,h,pc1,C.fall,mask,modulus,b2,setPC]
    have savedBase : read b2.cpu 15 = configBase := by
      simpa [b2,b1,setPC,regLoad,Machine.RiscV.read,write,mask] using baseReg
    have a3 : addr b2.cpu 15 3 = configBase+3 := by
      unfold addr
      rw [savedBase]
      decide +kernel
    have readsG : C3.load b2 (configBase+3) 1 = some g := offline h
    have s3 : C3.step code b2 .run = some b3 := by
      rw [stepAt b2 0x42053fc4 4 (.lbu 15 15 3) rfl r2 (by decide +kernel) (by decide +kernel)]
      exact byteRead b2 15 3 (configBase+3) g 0x42053fc4 0x42053fc8 rfl a3 (by decide +kernel) readsG
    have s4 : C3.step code b3 .run = some b4 := by
      rw [stepAt b3 0x42053fc8 2 (.addi 10 0 0) rfl r3 (by decide +kernel) (by decide +kernel)]
      have clean : b3.cpu.trap = none := by
        cases hc : b3.cpu.trap with
        | none => rfl
        | some t => simp [hc] at r3
      have pc3 : b3.cpu.pc = 0x42053fc8 := rfl
      simp [C3.execute,C.execute,C.data,Machine.RiscV.exec,Machine.RiscV.read,unsigned,signed32,sext,
        write,b4,next,clean,pc3,mask,modulus]
    have gotG : read b4.cpu 15 = g := by
      have hG : g < modulus := by change g < 4294967296; omega
      simp [b4,b3,regLoad,Machine.RiscV.read,write,mask,Nat.mod_eq_of_lt hG]
    have gotZero : read b4.cpu 10 = 0 := by
      simp [b4,Machine.RiscV.read,write,mask]
    have zero4 : read b4.cpu 0 = 0 := rfl
    have pc4 : b4.cpu.pc = 0x42053fca := rfl
    let out := setPC b4 (if g ≠ 0 then cleanup else publishPath)
    have s5 : C3.step code b4 .run = some out := by
      rw [stepAt b4 0x42053fca 2 (.bne 15 0 50) pc4 r4 (by decide +kernel) (by decide +kernel)]
      by_cases hh : g = 0
      · simp [C3.execute,C.execute,C.choose,zero4,gotG,hh,pc4,C.fall,mask,modulus,out,setPC,publishPath]
      · simp [C3.execute,C.execute,C.choose,zero4,gotG,hh,pc4,Machine.RiscV.branch,unsigned,modulus,out,setPC,cleanup]
    refine ⟨out, ?_, ?_, gotZero, rfl, rfl, rfl⟩
    · simp [h, C3.run, List.foldlM, s1, s2, s3, s4, s5]
    · simp [out, setPC, h]

end GatewayMQTTGate
