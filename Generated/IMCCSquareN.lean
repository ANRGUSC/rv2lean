-- RV32IMC. ELF SHA-256 da3e1b412181cf32b45a0aba2d0114df08c4f045fdc9cf16d98b2610d768fd8b  file offset 4096
import RV2Lean.Compressed

open Machine.RiscV RV2Lean
namespace IMCCSquareN
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : C.Image where
  base := 0x42010000
  entry := 0x42010000
  text := [
    .half 0x89 0xc5,
    .half 0xfd 0x15,
    .full (0x33, 0x05, 0xa5, 0x02),
    .half 0xed 0xfd,
    .half 0x82 0x80 ]

def blocks : C.Plan := [
    /- 42010000 beq 11, 0, 10 -/ (2, fun s => C.choose s 2 10 ((read s 11) = (read s 0))),
    /- 42010002 addi 11, 11, -1 -/ (2, fun s => C.data 2 s (setReg s 11 (addImm (read s 11) (-1)))),
    /- 42010004 mul 10, 10, 10 -/ (4, fun s => C.data 4 s (setReg s 10 ((read s 10) * (read s 10)))),
    /- 42010008 bne 11, 0, -6 -/ (2, fun s => C.choose s 2 (-6) ((read s 11) ≠ (read s 0))),
    /- 4201000a jalr 0, 1, 0 -/ (2, fun s => C.jumpTo s 2 0 (addr s 1 0 &&& 0xfffffffe)) ]

theorem checked : C.Valid image blocks := by
  apply C.validate [(2, .beq 11 0 10), (2, .addi 11 11 (-1)), (4, .mul 10 10 10), (2, .bne 11 0 (-6)), (2, .jalr 0 1 0)]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (C.dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (C.machine image) stop fuel s = lifted stop fuel s := by
  rw [C.specialize checked]
  rfl

end IMCCSquareN
