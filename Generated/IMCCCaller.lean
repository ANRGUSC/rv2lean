-- RV32IMC. ELF SHA-256 83b04e95572f030552efaa0138cd6ab0d294df6af6954f674673dd03b9723340  file offset 4096
import RV2Lean.Rules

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

def leaf (x : Nat) := (mask (x * x))
def call (x : Nat) := (mask (addImm (leaf (mask x)) 1))

def leafEffect (seed : State) : State :=
  let r0 := resume seed 0x42010000
  let r1 := C.fall 4 (write r0 10 ((read r0 10) * (read r0 10)))
  let last := {r1 with pc := 0x4201000c}
  last

/-- Reusable machine contract at this link address, for arbitrary remaining fuel. -/
theorem leaf_segment (seed : State) (ra : read seed 1 = 0x4201000c) (n : Nat) :
    drive (C.dispatch image.base blocks) 0 (n + 2) (resume seed 0x42010000) =
      drive (C.dispatch image.base blocks) 0 n (leafEffect seed) := by
  let r0 := resume seed 0x42010000
  let r1 := C.fall 4 (write r0 10 ((read r0 10) * (read r0 10)))
  let last := {r1 with pc := 0x4201000c}
  rw [C.advance 0x42010000 r1 rfl rfl (by decide) (by rfl) (by decide)]
  rw [C.advance 0x42010004 last rfl rfl (by decide) (by change C.jumpTo r1 2 0 (addr r1 1 0 &&& 0xfffffffe) = _; unfold addr; rw [show read r1 1 = 0x4201000c from ra]; rfl) (by decide)]
  rfl

theorem leaf_result (seed : State) : read (leafEffect seed) 10 = leaf (read seed 10) := by
  change (mask (mask ((read seed 10) * (read seed 10)))) = _
  simp only [leaf, mask_mask]

/-- p is the address of the private frame after allocation. -/
theorem call_correct (x y z p : Nat) (s : State) (m : List Byte)
    (sp : read s 2 = p+16) (bound : p+16 < modulus)
    (slot : StackSlot s (p+12) m) :
    Total (C.machine image) (enter image.entry x y z s) (call x) m
      ((s.events ++ [Event.store (p+12) 4 0]) ++ [Event.load (p+12) 4]) := by
  let a := enter image.entry x y z s
  let b := C.fall 2 (write a 2 (addImm (read a 2) (-16)))
  have low : read b 2 = p := by
    change mask (mask (addImm (read s 2) (-Int.ofNat 16))) = p
    rw [sp, shiftSP _ 16 (by omega) bound, Nat.add_sub_cancel]
  have ok : p + 12 < modulus := by omega
  let c := {C.fall 2 b with memory := m, events := s.events ++ [Event.store (p+12) 4 0]}
  refine ⟨9, ?_⟩
  rw [C.specialize checked]
  rw [C.advance 0x42010006 b rfl rfl (by decide) (by rfl) (by decide)]
  rw [C.advance 0x42010008 c rfl rfl (by decide) (by change C.data 2 b (storeResult b (addr b 2 (Int.ofNat 12)) 4 (read b 1)) = _; rw [stackAddr b p 12 low ok, show read b 1 = 0 from rfl]; unfold storeResult; rw [slot.spillAt b rfl]; rfl) (by decide)]
  let d := {write c 1 0x4201000c with pc := 0x42010000}
  rw [C.advance 0x4201000a d rfl rfl (by decide) (by change C.jumpTo c 2 1 (unsigned (Int.ofNat c.pc + (-10))) = _; rw [show c.pc = 1107361802 from rfl]; rfl) (by decide)]
  rw [show drive (C.dispatch image.base blocks) 0 6 d = drive (C.dispatch image.base blocks) 0 4 (leafEffect d) from leaf_segment d rfl 4]
  let e := leafEffect d
  have leafValue : read e 10 = leaf (mask x) := leaf_result d
  let t0 := C.fall 2 (write e 10 (addImm (read e 10) 1))
  rw [C.advance 0x4201000c t0 rfl rfl (by decide) (by rfl) (by decide)]
  let t1 := {C.fall 2 (write t0 1 0) with events := t0.events ++ [Event.load (p+12) 4]}
  rw [C.advance 0x4201000e t1 rfl rfl (by decide) (by change C.data 2 t0 (loadResult t0 (addr t0 2 (Int.ofNat 12)) 4 (fun v => next (write t0 1 v))) = _; rw [stackAddr t0 p 12 low ok]; unfold loadResult; rw [slot.loadAt t0 rfl]; rfl) (by decide)]
  let t2 := C.fall 2 (write t1 2 (addImm (read t1 2) 16))
  rw [C.advance 0x42010010 t2 rfl rfl (by decide) (by rfl) (by decide)]
  let u := {t2 with pc := 0}
  rw [C.advance 0x42010012 u rfl rfl (by decide) (by exact C.ret_zero t2 2 rfl) (by decide)]
  have hx : read u 10 = call x := by
    change (mask (mask (addImm (read e 10) 1))) = _
    rw [leafValue]
    simp only [call, mask_mask]
  have hs : read u 2 = read a 2 := by
    change mask (mask (addImm (read b 2) (Int.ofNat 16))) = read s 2
    rw [low, raiseSP p 16 bound, sp]
  have fr : frame u = frame a := by
    unfold frame; rw [List.map_cons, List.map_cons, hs]; rfl
  rw [← hx, show frame (enter image.entry x y z s) = frame u from fr.symm]
  rfl

end IMCCCaller
