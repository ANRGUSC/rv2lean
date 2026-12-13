-- RV32IMC. ELF SHA-256 83b04e95572f030552efaa0138cd6ab0d294df6af6954f674673dd03b9723340  file offset 4096
import RV2Lean.Total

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

/-- The leaf is pure. The wrapper spills and restores ra on a private stack. -/
def leaf (x : Nat) : Nat := mask (x * x)
def call (x : Nat) : Nat := mask (leaf (mask x) + 1)

def withStack (x y z : Nat) (s : State) :=
  enter image.entry x y z {write s 2 16 with memory := List.replicate 16 0 ++ s.memory}

theorem call_correct (x y z : Nat) (s : State) :
    Total (C.machine image) (withStack x y z s) (call x)
      (List.replicate 16 0 ++ s.memory) (s.events ++ [Event.store 12 4 0, .load 12 4]) := by
  let a := withStack x y z s
  let b := C.fall 2 (write a 2 0)
  let c := {C.fall 2 b with events := s.events ++ [Event.store 12 4 0]}
  let d := {write c 1 0x4201000c with pc := 0x42010000}
  let e := C.fall 4 (write d 10 ((read d 10) * (read d 10)))
  let f := {e with pc := 0x4201000c}
  let g := C.fall 2 (write f 10 (addImm (read f 10) 1))
  let h := {C.fall 2 (write g 1 0) with events := g.events ++ [Event.load 12 4]}
  let i := C.fall 2 (write h 2 16)
  let t := {i with pc := 0}
  refine ⟨9, ?_⟩
  rw [C.specialize checked]
  rw [C.advance 0x42010006 b rfl rfl (by decide) (by rfl) (by decide)]
  rw [C.advance 0x42010008 c rfl rfl (by decide) (by change C.data 2 b (storeResult b (addr b 2 12) 4 (read b 1)) = _; rw [show addr b 2 12 = 12 from rfl, show read b 1 = 0 from rfl]; unfold storeResult; rw [spill b s.memory rfl]; rfl) (by decide)]
  rw [C.advance 0x4201000a d rfl rfl (by decide) (by change C.jumpTo c 2 1 (unsigned (Int.ofNat c.pc + (-10))) = _; rw [show c.pc = 0x4201000a from rfl]; rfl) (by decide)]
  rw [C.advance 0x42010000 e rfl rfl (by decide) (by rfl) (by decide)]
  rw [C.advance 0x42010004 f rfl rfl (by decide) (by change C.jumpTo e 2 0 (addr e 1 0 &&& 0xfffffffe) = _; unfold addr; rw [show read e 1 = 0x4201000c from rfl]; rfl) (by decide)]
  rw [C.advance 0x4201000c g rfl rfl (by decide) (by rfl) (by decide)]
  rw [C.advance 0x4201000e h rfl rfl (by decide) (by change C.data 2 g (loadResult g (addr g 2 12) 4 (fun v => next (write g 1 v))) = _; rw [show addr g 2 12 = 12 from rfl]; unfold loadResult; rw [reload g s.memory rfl]; rfl) (by decide)]
  rw [C.advance 0x42010010 i rfl rfl (by decide) (by rfl) (by decide)]
  rw [C.advance 0x42010012 t rfl rfl (by decide) (by exact C.ret_zero i 2 rfl) (by decide)]
  have hx : read t 10 = call x := by
    change mask (mask (addImm (mask (mask ((mask x) * (mask x)))) 1)) = _
    rw [mask_mask, mask_mask, add_one, mask_mask]
    rfl
  rw [← hx, show s.events ++ [Event.store 12 4 0, .load 12 4] = (s.events ++ [Event.store 12 4 0]) ++ [Event.load 12 4] by rw [List.append_assoc]; rfl]
  rfl

end IMCCCaller
