-- RV32IMC. ELF SHA-256 4fb77aa339a2c44279497dea4829b8e39f312dcb447bbd214366bff5213352cd  file offset 4096
import RV2Lean.Compressed

open Machine.RiscV RV2Lean
namespace IMCRustMix
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : C.Image where
  base := 0x42010000
  entry := 0x42010000
  text := [
    .full (0x33, 0x85, 0xa5, 0x02),
    .half 0x32 0x95,
    .half 0x82 0x80 ]

def blocks : C.Plan := [
    /- 42010000 mul 10, 11, 10 -/ (4, fun s => C.data 4 s (setReg s 10 ((read s 11) * (read s 10)))),
    /- 42010004 add 10, 10, 12 -/ (2, fun s => C.data 2 s (setReg s 10 ((read s 10) + (read s 12)))),
    /- 42010006 jalr 0, 1, 0 -/ (2, fun s => C.jumpTo s 2 0 (addr s 1 0 &&& 0xfffffffe)) ]

theorem checked : C.Valid image blocks := by
  apply C.validate [(4, .mul 10 11 10), (2, .add 10 10 12), (2, .jalr 0 1 0)]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (C.dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (C.machine image) stop fuel s = lifted stop fuel s := by
  rw [C.specialize checked]
  rfl

/- Pure expression recovered by symbolic substitution of register assignments. -/
set_option linter.unusedVariables false in
def scalar (x y z : Nat) : Nat :=
  let a0 := mask ((mask y) * (mask x))
  let a0 := mask (a0 + (mask z))
  a0

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    C.Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
    let a0 := mask (mask ((mask y) * (mask x)))
    let a0 := mask (mask (a0 + (mask z)))
    a0) := by
    simp only [scalar, mask_mask]
  rw [expansion]
  refine ⟨3, ?_⟩
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
  let s1 : State := C.fall 4 (write s0 10 ((mask y) * (mask x)))
  rw [C.advance 0x42010000 s1 rfl rfl (by decide) (by rfl) (by decide)]
  let s2 : State := C.fall 2 (write s1 10 ((mask (mask ((mask y) * (mask x)))) + (mask z)))
  rw [C.advance 0x42010004 s2 rfl rfl (by decide) (by rfl) (by decide)]
  let s3 : State := {s2 with pc := 0}
  rw [C.advance 0x42010006 s3 rfl rfl (by decide) (by exact C.ret_zero s2 2 rfl) (by decide)]
  rfl

end IMCRustMix
