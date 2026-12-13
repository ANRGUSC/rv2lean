-- RV32IMC. ELF SHA-256 a0c20d2bb80b1290ca05070288e622b5828d8da51a22e087f36984bd0489c225  file offset 4096
import RV2Lean.Compressed

open Machine.RiscV RV2Lean
namespace IMCRustBigger
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : C.Image where
  base := 0x42010000
  entry := 0x42010000
  text := [
    .full (0x63, 0x63, 0xb5, 0x00),
    .half 0xaa 0x85,
    .half 0x2e 0x85,
    .half 0x82 0x80 ]

def blocks : C.Plan := [
    /- 42010000 bltu 10, 11, 6 -/ (4, fun s => C.choose s 4 6 ((read s 10) < (read s 11))),
    /- 42010004 add 11, 0, 10 -/ (2, fun s => C.data 2 s (setReg s 11 ((read s 0) + (read s 10)))),
    /- 42010006 add 10, 0, 11 -/ (2, fun s => C.data 2 s (setReg s 10 ((read s 0) + (read s 11)))),
    /- 42010008 jalr 0, 1, 0 -/ (2, fun s => C.jumpTo s 2 0 (addr s 1 0 &&& 0xfffffffe)) ]

theorem checked : C.Valid image blocks := by
  apply C.validate [(4, .bltu 10 11 6), (2, .add 11 0 10), (2, .add 10 0 11), (2, .jalr 0 1 0)]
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
  if (mask x) < (mask y) then
    let a0 := mask (0 + (mask y))
    a0
  else
    let a1 := mask (0 + (mask x))
    let a0 := mask (0 + a1)
    a0

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    C.Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
    if (mask x) < (mask y) then
      let a0 := mask (mask (0 + (mask y)))
      a0
    else
      let a1 := mask (mask (0 + (mask x)))
      let a0 := mask (mask (0 + a1))
      a0) := by
    simp only [scalar, mask_mask]
  rw [expansion]
  refine ⟨4, ?_⟩
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
  by_cases h0 : (mask x) < (mask y)
  · rw [ite_eq_left h0]
    let s1 : State := {s0 with pc := 0x42010006}
    rw [C.advance 0x42010000 s1 rfl rfl (by decide) (by change some (if (mask x) < (mask y) then branch s0 6 else C.fall 4 s0) = _; rw [ite_eq_left h0, C.taken s0 1107361792 6 1107361798 rfl rfl]) (by decide)]
    let s2 : State := C.fall 2 (write s1 10 (0 + (mask y)))
    rw [C.advance 0x42010006 s2 rfl rfl (by decide) (by rfl) (by decide)]
    let s3 : State := {s2 with pc := 0}
    rw [C.advance 0x42010008 s3 rfl rfl (by decide) (by exact C.ret_zero s2 2 rfl) (by decide)]
    rfl
  · rw [ite_eq_right h0]
    let s1 : State := C.fall 4 s0
    rw [C.advance 0x42010000 s1 rfl rfl (by decide) (by change some (if (mask x) < (mask y) then branch s0 6 else C.fall 4 s0) = _; rw [ite_eq_right h0]) (by decide)]
    let s2 : State := C.fall 2 (write s1 11 (0 + (mask x)))
    rw [C.advance 0x42010004 s2 rfl rfl (by decide) (by rfl) (by decide)]
    let s3 : State := C.fall 2 (write s2 10 (0 + (mask (mask (0 + (mask x))))))
    rw [C.advance 0x42010006 s3 rfl rfl (by decide) (by rfl) (by decide)]
    let s4 : State := {s3 with pc := 0}
    rw [C.advance 0x42010008 s4 rfl rfl (by decide) (by exact C.ret_zero s3 2 rfl) (by decide)]
    rfl

end IMCRustBigger
