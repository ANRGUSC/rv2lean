-- RV32IMC. ELF SHA-256 f458111b9a77b7b3861849cc08ae3e2686473446f826be7d5442c6ecca97c606  file offset 4096
import RV2Lean.Total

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

/-- j counts up and the final argument counts down. -/
def inner (x j : Nat) : Nat → Nat
  | 0 => x
  | k+1 => inner (mask (j + mask (x*x))) (j+1) k

def outer (m x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => outer m (mask (inner x 0 m ^^^ (n+1))) n

def scalar (x y z : Nat) := outer (mask z) (mask x) (mask y)

private theorem finish (seed : State) (hr : read seed 1 = 0) :
    Total (C.dispatch image.base blocks) (resume seed 0x4201002c) (read seed 10) seed.memory seed.events := by
  let a := resume seed 0x4201002c
  let t := {a with pc := 0}
  refine onward t (fun _ => C.advance 0x4201002c t rfl rfl (by decide) (by exact C.ret_zero a 2 hr) (by decide)) rfl ?_
  exact ⟨0, rfl⟩

private theorem exitInner (seed : State) (j out : Nat) (small : j < modulus)
    (eq : ¬ read seed 17 ≠ read seed 16)
    (neg : read seed 14 = mask (modulus-j))
    (carry : read seed 10 = mask (j + read seed 13))
    (post : ∀ t : State, read t 10 = read seed 10 →
      read t 1 = read seed 1 → read t 11 = read seed 11 → read t 12 = read seed 12 →
      read t 16 = read seed 16 → Total (C.dispatch image.base blocks) (resume t 0x42010006) out t.memory t.events) :
    Total (C.dispatch image.base blocks) (resume seed 0x42010022) out seed.memory seed.events := by
  let f := resume seed 0x42010022
  have no : ¬ read f 17 ≠ read f 16 := eq
  let g := C.fall 4 f
  refine onward g (fun _ => C.advance 0x42010022 g rfl rfl (by decide) (by change some (if read f 17 ≠ read f 16 then branch f (-16) else C.fall 4 f) = _; rw [ite_eq_right no]) (by decide)) rfl ?_
  let h := C.fall 4 (write g 10 (modulus + read g 13 - read g 14))
  refine onward h (fun _ => C.advance 0x42010026 h rfl rfl (by decide) (by exact congrArg (C.data 4 g) (sub_step g 10 (read g 13) (read g 14))) (by decide)) rfl ?_
  let t := {h with pc := 0x42010006}
  refine onward t (fun _ => C.advance 0x4201002a t rfl rfl (by decide) (by change C.jumpTo h 2 0 (unsigned (Int.ofNat h.pc + (-36))) = _; rw [show h.pc = 0x4201002a from rfl]; rfl) (by decide)) rfl ?_
  refine post h ?_ rfl rfl rfl rfl
  change mask (mask (modulus + read seed 13 - read seed 14)) = _
  rw [mask_mask, neg, Nat.add_comm modulus, sub_neg_index _ j small, carry]

private theorem again (seed : State) (out : Nat) (ne : read seed 17 ≠ read seed 16)
    (post : Total (C.dispatch image.base blocks) (resume seed 0x42010012) out seed.memory seed.events) :
    Total (C.dispatch image.base blocks) (resume seed 0x42010022) out seed.memory seed.events := by
  let f := resume seed 0x42010022
  have yes : read f 17 ≠ read f 16 := ne
  let t := {f with pc := 0x42010012}
  refine onward t (fun _ => C.advance 0x42010022 t rfl rfl (by decide) (by change some (if read f 17 ≠ read f 16 then branch f (-16) else C.fall 4 f) = _; rw [ite_eq_left yes, C.taken f 0x42010022 (-16) 0x42010012 rfl rfl]) (by decide)) rfl ?_
  exact post

private theorem scan (k j : Nat) (seed : State) (out : Nat)
    (hj : read seed 15 = j) (hk : read seed 14 = mask (modulus+1-j))
    (hm : read seed 12 = j+(k+1)) (one : read seed 16 = 1)
    (post : ∀ t : State, read t 10 = inner (read seed 10) j (k+1) →
      read t 1 = read seed 1 → read t 11 = read seed 11 → read t 12 = read seed 12 →
      read t 16 = 1 → Total (C.dispatch image.base blocks) (resume t 0x42010006) out t.memory t.events) :
    Total (C.dispatch image.base blocks) (resume seed 0x42010012) out seed.memory seed.events := by
  induction k using Nat.strongRecOn generalizing j seed with
  | ind k ih =>
    have bound : j+(k+1) < modulus := hm ▸ read_lt seed 12
    let a := resume seed 0x42010012
    let b := C.fall 4 (write a 13 (read a 10 * read a 10))
    let c := C.fall 4 (write b 10 (read b 15 + read b 13))
    let d := C.fall 2 (write c 14 (addImm (read c 14) (-1)))
    let e := C.fall 4 (write d 17 (read d 12 + read d 14))
    let f := C.fall 2 (write e 15 (addImm (read e 15) 1))
    refine onward b (fun _ => C.advance 0x42010012 b rfl rfl (by decide) (by rfl) (by decide)) rfl ?_
    refine onward c (fun _ => C.advance 0x42010016 c rfl rfl (by decide) (by rfl) (by decide)) rfl ?_
    refine onward d (fun _ => C.advance 0x4201001a d rfl rfl (by decide) (by rfl) (by decide)) rfl ?_
    refine onward e (fun _ => C.advance 0x4201001c e rfl rfl (by decide) (by rfl) (by decide)) rfl ?_
    refine onward f (fun _ => C.advance 0x42010020 f rfl rfl (by decide) (by rfl) (by decide)) rfl ?_
    have prod : read f 13 = mask (read seed 10 * read seed 10) := mask_mask _
    have carry : read f 10 = mask (j + mask (read seed 10 * read seed 10)) := by
      change mask (mask (read seed 15 + read f 13)) = _
      rw [mask_mask, hj, prod]
    have neg : read f 14 = mask (modulus-j) := by
      change mask (mask (addImm (read seed 14) (-1))) = _
      rw [mask_mask, hk, neg_index j (by omega), mask_mask]
    have test : read f 17 = k+1 := by
      change mask (mask (read seed 12 + read f 14)) = _
      rw [mask_mask, hm, neg, remaining j (k+1) bound]
    have base : read f 16 = 1 := one
    rw [inner, ← carry] at post
    cases k with
    | zero =>
      have eq : ¬ read f 17 ≠ read f 16 := fun h => h (test.trans base.symm)
      refine exitInner f j out (by omega) eq neg (by rw [prod, carry]) ?_
      intro t hx hr hn hm' hu
      exact post t hx hr hn hm' (hu.trans base)
    | succ l =>
      have ne : read f 17 ≠ read f 16 := by rw [test, base]; exact fun h => Nat.succ_ne_zero _ (Nat.succ.inj h)
      apply again f out ne
      have inc : read f 15 = j+1 := by
        change mask (mask (addImm (read seed 15) 1)) = _
        rw [mask_mask, hj, add_one, mask_mask]
        exact Nat.mod_eq_of_lt (by omega)
      have hk' : read f 14 = mask (modulus+1-(j+1)) := by rw [neg, Nat.add_sub_add_right]
      have hm' : read f 12 = j+1+(l+1) := by
        change read seed 12 = _
        rw [hm, Nat.add_assoc j 1, Nat.add_comm 1 (l+1)]
      exact ih l (by omega) (j+1) f inc hk' hm' base post

private theorem rounds (n : Nat) (seed : State) (hr : read seed 1 = 0)
    (hn : read seed 11 = n+1) (one : read seed 16 = 1) :
    Total (C.dispatch image.base blocks) (resume seed 0x4201000c)
      (outer (read seed 12) (read seed 10) (n+1)) seed.memory seed.events := by
  induction n using Nat.strongRecOn generalizing seed with
  | ind n ih =>
    let out := outer (read seed 12) (read seed 10) (n+1)
    have post (t : State) (hx : read t 10 = inner (read seed 10) 0 (read seed 12))
        (ret : read t 1 = read seed 1) (cnt : read t 11 = read seed 11)
        (size : read t 12 = read seed 12) (unit : read t 16 = 1) :
        Total (C.dispatch image.base blocks) (resume t 0x42010006) out t.memory t.events := by
      let a := resume t 0x42010006
      let b := C.fall 2 (write a 10 (read a 10 ^^^ read a 11))
      let c := C.fall 2 (write b 11 (addImm (read b 11) (-1)))
      refine onward b (fun _ => C.advance 0x42010006 b rfl rfl (by decide) (by rfl) (by decide)) rfl ?_
      refine onward c (fun _ => C.advance 0x42010008 c rfl rfl (by decide) (by rfl) (by decide)) rfl ?_
      have lt : n+1 < modulus := hn ▸ read_lt seed 11
      have dec : read c 11 = n := by
        change mask (mask (addImm (read t 11) (-1))) = n
        rw [mask_mask, cnt, hn, decrement lt]
        exact Nat.mod_eq_of_lt (by omega)
      have changed : out = outer (read c 12) (read c 10) n := by
        change outer (read seed 12) (read seed 10) (n+1) =
          outer (read t 12) (mask (mask (read t 10 ^^^ read t 11))) n
        rw [outer, size, hx, cnt, hn, mask_mask]
      rw [changed]
      cases n with
      | zero =>
        let u := {c with pc := 0x4201002c}
        refine onward u (fun _ => C.advance 0x4201000a u rfl rfl (by decide) (by change some (if read c 11 = 0 then branch c 34 else C.fall 2 c) = _; rw [ite_eq_left dec, C.taken c 0x4201000a 34 0x4201002c rfl rfl]) (by decide)) rfl ?_
        exact finish c (ret.trans hr)
      | succ l =>
        have ne : ¬ read c 11 = 0 := fun h => Nat.succ_ne_zero _ (dec.symm.trans h)
        let u := C.fall 2 c
        refine onward u (fun _ => C.advance 0x4201000a u rfl rfl (by decide) (by change some (if read c 11 = 0 then branch c 34 else C.fall 2 c) = _; rw [ite_eq_right ne]) (by decide)) rfl ?_
        exact ih l (by omega) c (ret.trans hr) dec unit
    let a := resume seed 0x4201000c
    change Total (C.dispatch image.base blocks) (resume seed 0x4201000c) out seed.memory seed.events
    cases hm : read seed 12 with
    | zero =>
      have eq : read a 12 = 0 := hm
      let t := {a with pc := 0x42010006}
      refine onward t (fun _ => C.advance 0x4201000c t rfl rfl (by decide) (by change some (if read a 12 = 0 then branch a (-6) else C.fall 2 a) = _; rw [ite_eq_left eq, C.taken a 0x4201000c (-6) 0x42010006 rfl rfl]) (by decide)) rfl ?_
      exact post seed (by rw [hm, inner]) rfl rfl rfl one
    | succ k =>
      have ne : ¬ read a 12 = 0 := fun h => Nat.succ_ne_zero _ (hm.symm.trans h)
      let b := C.fall 2 a
      let c := C.fall 2 (write b 15 0)
      let d := C.fall 2 (write c 14 1)
      refine onward b (fun _ => C.advance 0x4201000c b rfl rfl (by decide) (by change some (if read a 12 = 0 then branch a (-6) else C.fall 2 a) = _; rw [ite_eq_right ne]) (by decide)) rfl ?_
      refine onward c (fun _ => C.advance 0x4201000e c rfl rfl (by decide) (by rfl) (by decide)) rfl ?_
      refine onward d (fun _ => C.advance 0x42010010 d rfl rfl (by decide) (by rfl) (by decide)) rfl ?_
      have init : read d 14 = mask (modulus + 1 - 0) := by
        change mask (mask 1) = _
        decide +kernel
      refine scan k 0 d out rfl init (by rw [Nat.zero_add]; exact hm) one ?_
      intro u hx hu hy hz h1
      exact post u (by rw [hm]; exact hx) hu hy hz h1

theorem scalar_correct (x y z : Nat) (s : State) :
    C.Correct image (enter image.entry x y z s) (scalar x y z) := by
  change Total (C.machine image) (enter image.entry x y z s) (scalar x y z) s.memory s.events
  rw [C.specialize checked]
  let a := enter image.entry x y z s
  unfold scalar
  have hy : read a 11 = mask y := rfl
  cases hn : mask y with
  | zero =>
    have eq := hy.trans hn
    let t := {a with pc := 0x4201002c}
    refine onward t (fun _ => C.advance 0x42010000 t rfl rfl (by decide) (by change some (if read a 11 = 0 then branch a 44 else C.fall 2 a) = _; rw [ite_eq_left eq, C.taken a 0x42010000 44 0x4201002c rfl rfl]) (by decide)) rfl ?_
    exact finish a rfl
  | succ n =>
    have eq := hy.trans hn
    have ne : ¬ read a 11 = 0 := fun h => Nat.succ_ne_zero _ (eq.symm.trans h)
    let b := C.fall 2 a
    let c := C.fall 2 (write b 16 1)
    let d := {c with pc := 0x4201000c}
    refine onward b (fun _ => C.advance 0x42010000 b rfl rfl (by decide) (by change some (if read a 11 = 0 then branch a 44 else C.fall 2 a) = _; rw [ite_eq_right ne]) (by decide)) rfl ?_
    refine onward c (fun _ => C.advance 0x42010002 c rfl rfl (by decide) (by rfl) (by decide)) rfl ?_
    refine onward d (fun _ => C.advance 0x42010004 d rfl rfl (by decide) (by change C.jumpTo c 2 0 (unsigned (Int.ofNat c.pc + (8))) = _; rw [show c.pc = 0x42010004 from rfl]; rfl) (by decide)) rfl ?_
    exact rounds n c rfl eq rfl

end IMCCNested
