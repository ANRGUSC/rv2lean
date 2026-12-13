-- RV32IMC. ELF SHA-256 83b04e95572f030552efaa0138cd6ab0d294df6af6954f674673dd03b9723340  file offset 4096
import RV2Lean.Compressed

open Machine.RiscV RV2Lean
namespace IMCCCaller
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : C.Image where
  base := 0x42010000
  entry := 0x42010006
  text := [
    .full (0x33, 0x05, 0xa5, 0x02),
    .half 0x82 0x80,
    .half 0x41 0x11,
    .half 0x06 0xc6,
    .half 0xdd 0x3f,
    .half 0x05 0x05,
    .half 0xb2 0x40,
    .half 0x41 0x01,
    .half 0x82 0x80 ]

def blocks : C.Plan := [
    /- 42010000 mul 10, 10, 10 -/ (4, fun s => C.data 4 s (setReg s 10 ((read s 10) * (read s 10)))),
    /- 42010004 jalr 0, 1, 0 -/ (2, fun s => C.jumpTo s 2 0 (addr s 1 0 &&& 0xfffffffe)),
    /- 42010006 addi 2, 2, -16 -/ (2, fun s => C.data 2 s (setReg s 2 (addImm (read s 2) (-16)))),
    /- 42010008 sw 2, 1, 12 -/ (2, fun s => C.data 2 s (storeResult s (addr s 2 12) 4 (read s 1))),
    /- 4201000a jal 1, -10 -/ (2, fun s => C.jumpTo s 2 1 (unsigned (Int.ofNat s.pc + (-10)))),
    /- 4201000c addi 10, 10, 1 -/ (2, fun s => C.data 2 s (setReg s 10 (addImm (read s 10) 1))),
    /- 4201000e lw 1, 2, 12 -/ (2, fun s => C.data 2 s (loadResult s (addr s 2 12) 4 (fun v => next (write s 1 v)))),
    /- 42010010 addi 2, 2, 16 -/ (2, fun s => C.data 2 s (setReg s 2 (addImm (read s 2) 16))),
    /- 42010012 jalr 0, 1, 0 -/ (2, fun s => C.jumpTo s 2 0 (addr s 1 0 &&& 0xfffffffe)) ]

theorem checked : C.Valid image blocks := by
  apply C.validate [(4, .mul 10 10 10), (2, .jalr 0 1 0), (2, .addi 2 2 (-16)), (2, .sw 2 1 12), (2, .jal 1 (-10)), (2, .addi 10 10 1), (2, .lw 1 2 12), (2, .addi 2 2 16), (2, .jalr 0 1 0)]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (C.dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (C.machine image) stop fuel s = lifted stop fuel s := by
  rw [C.specialize checked]
  rfl

end IMCCCaller
