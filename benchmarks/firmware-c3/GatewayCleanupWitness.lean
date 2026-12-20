import RV2Lean.C3Segments

/-! Nonvacuity witnesses on actual compiled dispatch cleanup bytes. These
concrete board states do not imply an all-state epilogue theorem. -/
namespace GatewayCleanupWitness
open Machine.RiscV RV2Lean

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def flagCode : C.Image := ⟨0x42053fbe, 0x42053fbe,
  [.full (0x03, 0xc5, 0x07, 0x00), .half 0x0d 0xcd,
   .full (0x83, 0xc7, 0x37, 0x00), .half 0x01 0x45, .half 0x8d 0xeb]⟩
def epilogue : C.Image := ⟨0x42053ffc, 0x42053ffc,
  [.half 0xf2 0x40, .half 0x62 0x44, .full (0x23, 0x24, 0x49, 0xc9),
   .half 0xd2 0x44, .half 0x42 0x49, .half 0xb2 0x49, .half 0x22 0x4a,
   .half 0x05 0x61, .half 0x82 0x80]⟩
def callerResume : C.Image := ⟨0x42054188, 0x42054188, [.half 0x15 0xd9]⟩
def image := [flagCode, epilogue, callerResume]

def ramStack : Nat := 0x3fc82000
def stateAddr : Nat := 0x3fca1c88

def init (flags linkLowBytes : String) : C3.Board :=
  { cpu := {pc := 0x42053fbe, regs := fun r =>
              if r = 2 then ramStack else if r = 15 then 0x3fc9acc8
              else if r = 18 then 0x3fca2000 else if r = 20 then 3 else 0,
            memory := []},
    regions :=
      [⟨⟨0x3fc9acc8, 4, false⟩, flags⟩,
       ⟨⟨ramStack, 32, false⟩, "00000000000000001100000012000000130000001400000015000000" ++ linkLowBytes⟩,
       ⟨⟨stateAddr, 4, true⟩, "05000000"⟩] }

abbrev Summary := Nat × Nat × Nat × Nat × List (Nat × Byte) × List C3.Effect

def summary (b : C3.Board) : Summary :=
  (b.cpu.pc, read b.cpu 1, read b.cpu 2, read b.cpu 10, b.writes, b.io)

def executeRun (flags linkLowBytes : String) (steps : Nat) :=
  (C3Segments.run image (init flags linkLowBytes) (List.replicate steps .run)).map summary

def expected : Summary :=
  (0x420540bc, 0x42054188, ramStack+32, 0,
    [(stateAddr, C3.tx 3), (stateAddr+1, C3.tx 0), (stateAddr+2, C3.tx 0), (stateAddr+3, C3.tx 0)],
    ([] : List C3.Effect))

theorem mqttDisabled_returnsWithoutIncrement :
    executeRun "00000000" "88410542" 12 = some expected := by rfl

theorem mqttOffline_returnsWithoutIncrement :
    executeRun "01000001" "88410542" 15 = some expected := by rfl

theorem mismatchedSavedReturnCannotReuseWitness :
    executeRun "00000000" "8a410542" 12 = none := by decide +kernel

end GatewayCleanupWitness
