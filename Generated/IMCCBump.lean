-- RV32IMC. ELF SHA-256 f6c78de5624d8b70fd9367ccb272c017e0d1f718e792ba55ff24f72cc50a4b79  file offset 4096
import RV2Lean.Compressed

open Machine.RiscV RV2Lean
namespace IMCCBump
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : C.Image where
  base := 0x42010000
  entry := 0x42010000
  text := [
    .half 0x01 0x46,
    .half 0x89 0xcd,
    .half 0xaa 0x95,
    .full (0x83, 0x46, 0x05, 0x00),
    .half 0x85 0x06,
    .full (0x23, 0x00, 0xd5, 0x00),
    .full (0x93, 0xf6, 0xf6, 0x0f),
    .half 0x05 0x05,
    .half 0x36 0x96,
    .full (0xe3, 0x17, 0xb5, 0xfe),
    .half 0x32 0x85,
    .half 0x82 0x80 ]

def blocks : C.Plan := [
    /- 42010000 addi 12, 0, 0 -/ (2, fun s => C.data 2 s (setReg s 12 (addImm (read s 0) 0))),
    /- 42010002 beq 11, 0, 26 -/ (2, fun s => C.choose s 2 26 ((read s 11) = (read s 0))),
    /- 42010004 add 11, 11, 10 -/ (2, fun s => C.data 2 s (setReg s 11 ((read s 11) + (read s 10)))),
    /- 42010006 lbu 13, 10, 0 -/ (4, fun s => C.data 4 s (loadResult s (addr s 10 0) 1 (fun v => next (write s 13 v)))),
    /- 4201000a addi 13, 13, 1 -/ (2, fun s => C.data 2 s (setReg s 13 (addImm (read s 13) 1))),
    /- 4201000c sb 10, 13, 0 -/ (4, fun s => C.data 4 s (storeResult s (addr s 10 0) 1 (read s 13))),
    /- 42010010 andi 13, 13, 255 -/ (4, fun s => C.data 4 s (setReg s 13 ((read s 13) &&& unsigned 255))),
    /- 42010014 addi 10, 10, 1 -/ (2, fun s => C.data 2 s (setReg s 10 (addImm (read s 10) 1))),
    /- 42010016 add 12, 12, 13 -/ (2, fun s => C.data 2 s (setReg s 12 ((read s 12) + (read s 13)))),
    /- 42010018 bne 10, 11, -18 -/ (4, fun s => C.choose s 4 (-18) ((read s 10) ≠ (read s 11))),
    /- 4201001c add 10, 0, 12 -/ (2, fun s => C.data 2 s (setReg s 10 ((read s 0) + (read s 12)))),
    /- 4201001e jalr 0, 1, 0 -/ (2, fun s => C.jumpTo s 2 0 (addr s 1 0 &&& 0xfffffffe)) ]

theorem checked : C.Valid image blocks := by
  apply C.validate [(2, .addi 12 0 0), (2, .beq 11 0 26), (2, .add 11 11 10), (4, .lbu 13 10 0), (2, .addi 13 13 1), (4, .sb 10 13 0), (4, .andi 13 13 255), (2, .addi 10 10 1), (2, .add 12 12 13), (4, .bne 10 11 (-18)), (2, .add 10 0 12), (2, .jalr 0 1 0)]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (C.dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (C.machine image) stop fuel s = lifted stop fuel s := by
  rw [C.specialize checked]
  rfl

end IMCCBump
