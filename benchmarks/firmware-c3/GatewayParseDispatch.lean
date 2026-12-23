import RV2Lean.C3Segments

/-! Exact compiled OpenMQTTGateway parse-result -> dispatch-entry slice.
The premise is the ABI return observed after the ArduinoJson error
conversion, not a verified result from the JSON parser. -/
namespace GatewayParseDispatch
open Machine.RiscV RV2Lean

set_option maxRecDepth 8192

def guardCode : C.Image := ⟨0x42054156, 0x42054156, [.half 0x15 0xc5]⟩
def callCode : C.Image := ⟨0x42054182, 0x42054182,
  [.half 0x28 0x00, .full (0xef, 0xf0, 0x7f, 0xdf)]⟩
def dispatchCode : C.Image := ⟨0x42053f7a, 0x42053f7a, [.half 0x01 0x11]⟩
def image := [guardCode, callCode, dispatchCode]

def setPC (b : C3.Board) (pc : Nat) : C3.Board := {b with cpu := {b.cpu with pc := pc}}

def arg (b : C3.Board) : Nat := unsigned (signed32 (read b.cpu 2) + 8)
def newSP (b : C3.Board) : Nat := unsigned (signed32 (read b.cpu 2) + (-32))
def writesReg (b : C3.Board) (r : Reg) (v : Nat) (target : Nat) : C3.Board :=
  {b with cpu := {write b.cpu r v with pc := target}}

private theorem stepAt (code : C.Image) (b : C3.Board) (pc w : Nat) (i : Instr)
    (same : b.cpu.pc = pc)
    (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true)
    (inRange : (code.base ≤ pc && pc < modulus && pc % 2 == 0) = true)
    (decoded : C3.fetch code.text (pc - code.base) = some (w, i))
    (route : C3Segments.atPC image pc = some code) :
    C3Segments.step image b .run = C3.execute b w i := by
  have chosen : C3Segments.atPC image b.cpu.pc = some code := by rwa [same]
  rw [C3Segments.route_run image b code chosen]
  exact C3Segments.step_from_fetch code b w i ready
    ((congrArg (fun n => code.base ≤ n && n < modulus && n % 2 == 0) same).trans inRange)
    ((congrArg (fun n => C3.fetch code.text (n - code.base)) same).trans decoded)

private theorem gate (b : C3.Board) (atGate : b.cpu.pc = 0x42054156)
    (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true) :
    C3Segments.step image b .run =
      some (setPC b (if read b.cpu 10 = 0 then 0x42054182 else 0x42054158)) := by
  rw [stepAt guardCode b 0x42054156 2 (.beq 10 0 44) atGate ready
    (by decide +kernel) (by decide +kernel) (by
      have hg : C3Segments.startsAt guardCode 0x42054156 = true := by decide +kernel
      have hc : C3Segments.startsAt callCode 0x42054156 = false := by decide +kernel
      have hd : C3Segments.startsAt dispatchCode 0x42054156 = false := by decide +kernel
      simp [C3Segments.atPC, image, hg, hc, hd])]
  have zero : read b.cpu 0 = 0 := rfl
  by_cases h : read b.cpu 10 = 0
  · simp [C3.execute, C.execute, C.choose, zero, h, Machine.RiscV.branch,
          setPC, atGate, unsigned, modulus]
  · simp [C3.execute, C.execute, C.choose, zero, h, C.fall, setPC, atGate, mask, modulus]

theorem parser_error_gates_away_from_dispatch (b : C3.Board)
    (atGate : b.cpu.pc = 0x42054156) (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true)
    (parseError : read b.cpu 10 ≠ 0) :
    C3Segments.step image b .run = some (setPC b 0x42054158) := by
  simpa only [parseError, ite_false] using gate b atGate ready

private theorem addiEffect (b : C3.Board) (d r : Reg) (imm : Int) (pc target : Nat)
    (site : b.cpu.pc = pc) (clean : b.cpu.trap = none)
    (nextPC : mask (pc + 2) = target) :
    C3.execute b 2 (.addi d r imm) =
      some (writesReg b d (unsigned (signed32 (read b.cpu r) + imm)) target) := by
  have slotTrap : (write b.cpu d (unsigned (signed32 (read b.cpu r) + imm))).trap = none := by
    unfold write
    split <;> exact clean
  simp only [C3.execute, C.execute, Machine.RiscV.exec, C.data, show (2 : Nat) ≠ 4 by decide, ite_false,
    Option.map_some, Option.isSome_none, Bool.false_eq_true, site, nextPC,
    next, writesReg, slotTrap]
  all_goals rfl

theorem parser_success_enters_real_dispatch (b : C3.Board)
    (atGate : b.cpu.pc = 0x42054156) (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true)
    (parseOK : read b.cpu 10 = 0) :
    ∃ out, C3Segments.run image b [.run, .run, .run, .run] = some out ∧
      out.cpu.pc = 0x42053f7c ∧ read out.cpu 1 = 0x42054188 ∧
      read out.cpu 10 = mask (arg b) ∧ read out.cpu 2 = mask (newSP b) ∧
      out.writes = b.writes ∧ out.cpu.memory = b.cpu.memory ∧ out.io = b.io := by
  let b1 := setPC b 0x42054182
  let b2 := writesReg b1 10 (arg b) 0x42054184
  let b3 := writesReg b2 1 0x42054188 0x42053f7a
  let b4 := writesReg b3 2 (newSP b) 0x42053f7c
  have r1 : (!b1.cpu.halted && b1.cpu.trap.isNone) = true := ready
  have r2 : (!b2.cpu.halted && b2.cpu.trap.isNone) = true := ready
  have r3 : (!b3.cpu.halted && b3.cpu.trap.isNone) = true := ready
  have clean : b.cpu.trap = none := by
    cases hc : b.cpu.trap with
    | none => rfl
    | some t => simp [hc] at ready
  have s1 : C3Segments.step image b .run = some b1 := by
    simpa only [parseOK, ite_true] using gate b atGate ready
  have s2 : C3Segments.step image b1 .run = some b2 := by
    rw [stepAt callCode b1 0x42054182 2 (.addi 10 2 8) rfl r1
      (by decide +kernel) (by decide +kernel) (by
      have hg : C3Segments.startsAt guardCode 0x42054182 = false := by decide +kernel
      have hc : C3Segments.startsAt callCode 0x42054182 = true := by decide +kernel
      have hd : C3Segments.startsAt dispatchCode 0x42054182 = false := by decide +kernel
      simp [C3Segments.atPC, image, hg, hc, hd])]
    exact addiEffect b1 10 2 8 0x42054182 0x42054184 rfl clean (by decide +kernel)
  have s3 : C3Segments.step image b2 .run = some b3 := by
    rw [stepAt callCode b2 0x42054184 4 (.jal 1 (-522)) rfl r2
      (by decide +kernel) (by decide +kernel) (by
      have hg : C3Segments.startsAt guardCode 0x42054184 = false := by decide +kernel
      have hc : C3Segments.startsAt callCode 0x42054184 = true := by decide +kernel
      have hd : C3Segments.startsAt dispatchCode 0x42054184 = false := by decide +kernel
      simp [C3Segments.atPC, image, hg, hc, hd])]
    have pc2 : b2.cpu.pc = 0x42054184 := rfl
    simp [C3.execute, C.execute, C.jumpTo, pc2, b3, writesReg, unsigned, modulus]
  have s4 : C3Segments.step image b3 .run = some b4 := by
    rw [stepAt dispatchCode b3 0x42053f7a 2 (.addi 2 2 (-32)) rfl r3
      (by decide +kernel) (by decide +kernel) (by
      have hg : C3Segments.startsAt guardCode 0x42053f7a = false := by decide +kernel
      have hc : C3Segments.startsAt callCode 0x42053f7a = false := by decide +kernel
      have hd : C3Segments.startsAt dispatchCode 0x42053f7a = true := by decide +kernel
      simp [C3Segments.atPC, image, hg, hc, hd])]
    have useSP : read b3.cpu 2 = read b.cpu 2 := by
      simp [b3, b2, b1, setPC, writesReg, Machine.RiscV.read, write]
    have step := addiEffect b3 2 2 (-32) 0x42053f7a 0x42053f7c rfl clean (by decide +kernel)
    simpa only [useSP, b4, newSP] using step
  refine ⟨b4, ?_, rfl, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · simp [C3Segments.run, s1, s2, s3, s4]
  · simp [b4, b3, b2, writesReg, Machine.RiscV.read, write, mask]
  · simp [b4, writesReg, Machine.RiscV.read, write, mask]

end GatewayParseDispatch
