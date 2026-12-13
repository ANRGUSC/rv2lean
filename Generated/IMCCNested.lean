-- RV32IMC. ELF SHA-256 f458111b9a77b7b3861849cc08ae3e2686473446f826be7d5442c6ecca97c606  file offset 4096
import RV2Lean.Compressed

open Machine.RiscV RV2Lean
namespace IMCCNested
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : C.Image where
  base := 0x42010000
  entry := 0x42010000
  text := [
    .half 0x95 0xc5,
    .half 0x05 0x48,
    .half 0x21 0xa0,
    .half 0x2d 0x8d,
    .half 0xfd 0x15,
    .half 0x8d 0xc1,
    .half 0x6d 0xde,
    .half 0x81 0x47,
    .half 0x05 0x47,
    .full (0xb3, 0x06, 0xa5, 0x02),
    .full (0x33, 0x85, 0xd7, 0x00),
    .half 0x7d 0x17,
    .full (0xb3, 0x08, 0xe6, 0x00),
    .half 0x85 0x07,
    .full (0xe3, 0x98, 0x08, 0xff),
    .full (0x33, 0x85, 0xe6, 0x40),
    .half 0xf1 0xbf,
    .half 0x82 0x80 ]

def blocks : C.Plan := [
    /- 42010000 beq 11, 0, 44 -/ (2, fun s => C.choose s 2 44 ((read s 11) = (read s 0))),
    /- 42010002 addi 16, 0, 1 -/ (2, fun s => C.data 2 s (setReg s 16 (addImm (read s 0) 1))),
    /- 42010004 jal 0, 8 -/ (2, fun s => C.jumpTo s 2 0 (unsigned (Int.ofNat s.pc + 8))),
    /- 42010006 xor 10, 10, 11 -/ (2, fun s => C.data 2 s (setReg s 10 ((read s 10) ^^^ (read s 11)))),
    /- 42010008 addi 11, 11, -1 -/ (2, fun s => C.data 2 s (setReg s 11 (addImm (read s 11) (-1)))),
    /- 4201000a beq 11, 0, 34 -/ (2, fun s => C.choose s 2 34 ((read s 11) = (read s 0))),
    /- 4201000c beq 12, 0, -6 -/ (2, fun s => C.choose s 2 (-6) ((read s 12) = (read s 0))),
    /- 4201000e addi 15, 0, 0 -/ (2, fun s => C.data 2 s (setReg s 15 (addImm (read s 0) 0))),
    /- 42010010 addi 14, 0, 1 -/ (2, fun s => C.data 2 s (setReg s 14 (addImm (read s 0) 1))),
    /- 42010012 mul 13, 10, 10 -/ (4, fun s => C.data 4 s (setReg s 13 ((read s 10) * (read s 10)))),
    /- 42010016 add 10, 15, 13 -/ (4, fun s => C.data 4 s (setReg s 10 ((read s 15) + (read s 13)))),
    /- 4201001a addi 14, 14, -1 -/ (2, fun s => C.data 2 s (setReg s 14 (addImm (read s 14) (-1)))),
    /- 4201001c add 17, 12, 14 -/ (4, fun s => C.data 4 s (setReg s 17 ((read s 12) + (read s 14)))),
    /- 42010020 addi 15, 15, 1 -/ (2, fun s => C.data 2 s (setReg s 15 (addImm (read s 15) 1))),
    /- 42010022 bne 17, 16, -16 -/ (4, fun s => C.choose s 4 (-16) ((read s 17) ≠ (read s 16))),
    /- 42010026 sub 10, 13, 14 -/ (4, fun s => C.data 4 s (setReg s 10 ((read s 13) + modulus - (read s 14)))),
    /- 4201002a jal 0, -36 -/ (2, fun s => C.jumpTo s 2 0 (unsigned (Int.ofNat s.pc + (-36)))),
    /- 4201002c jalr 0, 1, 0 -/ (2, fun s => C.jumpTo s 2 0 (addr s 1 0 &&& 0xfffffffe)) ]

theorem checked : C.Valid image blocks := by
  apply C.validate [(2, .beq 11 0 44), (2, .addi 16 0 1), (2, .jal 0 8), (2, .xor 10 10 11), (2, .addi 11 11 (-1)), (2, .beq 11 0 34), (2, .beq 12 0 (-6)), (2, .addi 15 0 0), (2, .addi 14 0 1), (4, .mul 13 10 10), (4, .add 10 15 13), (2, .addi 14 14 (-1)), (4, .add 17 12 14), (2, .addi 15 15 1), (4, .bne 17 16 (-16)), (4, .sub 10 13 14), (2, .jal 0 (-36)), (2, .jalr 0 1 0)]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (C.dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (C.machine image) stop fuel s = lifted stop fuel s := by
  rw [C.specialize checked]
  rfl

end IMCCNested
