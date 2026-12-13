-- RV32IMC. ELF SHA-256 341a4ed09e7634a1d556263cff4708ca07aa45dd79831073f9b8e62bf1810038  file offset 4096
import RV2Lean.Total

open Machine.RiscV RV2Lean
namespace IMCRustSquareN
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

/-- One iteration. a2 is loop invariant and a0 carries the result. -/
def update (_z x : Nat) : Nat :=
  let v2 := mask (x * x)
  v2

def scalar (x y z : Nat) := repeatWord (update (mask z)) (mask x) (mask y)

private theorem finish (seed : State) (hr : read seed 1 = 0) :
    Total (C.dispatch image.base blocks) (resume seed 0x4201000a) (read seed 10) seed.memory seed.events := by
  let a := resume seed 0x4201000a
  let t := {a with pc := 0}
  refine onward t (fun _ => C.advance 0x4201000a t rfl rfl (by decide) (by exact C.ret_zero a 2 hr) (by decide)) rfl ?_
  exact ⟨0, rfl⟩

private theorem iterate (n : Nat) (seed : State) (hr : read seed 1 = 0)
    (hn : read seed 11 = n+1) (lt : n+1 < modulus) :
    Total (C.dispatch image.base blocks) (resume seed 0x42010002)
      (repeatWord (update (read seed 12)) (read seed 10) (n+1)) seed.memory seed.events := by
  induction n using Nat.strongRecOn generalizing seed with
  | ind n ih =>
    let a := resume seed 0x42010002
    let b1 := C.fall 2 (write a 11 (addImm (read a 11) (-1)))
    refine onward b1 (fun _ => C.advance 0x42010002 b1 rfl rfl (by decide) (by rfl) (by decide)) rfl ?_
    let b2 := C.fall 4 (write b1 10 ((read b1 10) * (read b1 10)))
    refine onward b2 (fun _ => C.advance 0x42010004 b2 rfl rfl (by decide) (by rfl) (by decide)) rfl ?_
    have dec : read b2 11 = n := by
      change mask (mask (addImm (read seed 11) (-1))) = n
      rw [mask_mask, hn, decrement lt]
      exact Nat.mod_eq_of_lt (by omega)
    have result : read b2 10 = mask (update (read seed 12) (read seed 10)) := by
      change (mask (mask ((read seed 10) * (read seed 10)))) = _
      simp only [update, mask_mask]
    rw [repeatWord, ← result]
    cases n with
    | zero =>
      have eq : ¬ read b2 11 ≠ 0 := fun h => h dec
      let t := C.fall 2 b2
      refine onward t (fun _ => C.advance 0x42010008 t rfl rfl (by decide) (by change some (if read b2 11 ≠ 0 then branch b2 (-6) else C.fall 2 b2) = _; rw [ite_eq_right eq]) (by decide)) rfl ?_
      exact finish b2 hr
    | succ k =>
      have ne : read b2 11 ≠ 0 := fun h => Nat.succ_ne_zero _ (dec.symm.trans h)
      let t := {b2 with pc := 0x42010002}
      refine onward t (fun _ => C.advance 0x42010008 t rfl rfl (by decide) (by change some (if read b2 11 ≠ 0 then branch b2 (-6) else C.fall 2 b2) = _; rw [ite_eq_left ne, C.taken b2 0x42010008 (-6) 0x42010002 rfl rfl]) (by decide)) rfl ?_
      exact ih k (by omega) b2 hr dec (by omega)

theorem scalar_correct (x y z : Nat) (s : State) :
    C.Correct image (enter image.entry x y z s) (scalar x y z) := by
  change Total (C.machine image) (enter image.entry x y z s) (scalar x y z) s.memory s.events
  rw [C.specialize checked]
  let a := enter image.entry x y z s
  unfold scalar
  have hy : read a 11 = mask y := rfl
  have small := read_lt a 11
  cases hn : mask y with
  | zero =>
    have eq := hy.trans hn
    let t := {a with pc := 0x4201000a}
    refine onward t (fun _ => C.advance 0x42010000 t rfl rfl (by decide) (by change some (if read a 11 = 0 then branch a 10 else C.fall 2 a) = _; rw [ite_eq_left eq, C.taken a 0x42010000 10 0x4201000a rfl rfl]) (by decide)) rfl ?_
    exact finish a rfl
  | succ n =>
    have eq := hy.trans hn
    have ne : ¬ read a 11 = 0 := fun h => Nat.succ_ne_zero _ (eq.symm.trans h)
    let t := C.fall 2 a
    refine onward t (fun _ => C.advance 0x42010000 t rfl rfl (by decide) (by change some (if read a 11 = 0 then branch a 10 else C.fall 2 a) = _; rw [ite_eq_right ne]) (by decide)) rfl ?_
    exact iterate n a rfl eq (eq ▸ small)

end IMCRustSquareN
