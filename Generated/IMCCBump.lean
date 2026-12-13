-- RV32IMC. ELF SHA-256 f6c78de5624d8b70fd9367ccb272c017e0d1f718e792ba55ff24f72cc50a4b79  file offset 4096
import RV2Lean.Total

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

/-- A byte slice is updated in place. The running sum wraps at 32 bits. -/
def array (xs : List Byte) : Nat × List Byte :=
  (mask (bumpSum xs), xs.map incByte)

private theorem finishArray (seed : State) (hr : read seed 1 = 0) :
    Total (C.dispatch image.base blocks) (resume seed 0x4201001c) (read seed 12) seed.memory seed.events := by
  let s := resume seed 0x4201001c
  let a := C.fall 2 (write s 10 (0 + read s 12))
  let b := {a with pc := 0}
  refine onward a (fun _ => C.advance 0x4201001c a rfl rfl (by decide) (by rfl) (by decide)) rfl ?_
  refine onward b (fun _ => C.advance 0x4201001e b rfl rfl (by decide) (by exact C.ret_zero a 2 hr) (by decide)) rfl ?_
  have h : read b 10 = read seed 12 := by
    change mask (mask (0 + read s 12)) = read s 12
    rw [Nat.zero_add, mask_mask, read_mask]
  exact ⟨0, by rw [← h]; rfl⟩

private theorem scan (left : List Byte) (x : Byte) (xs right : List Byte)
    (seed : State) (hr : read seed 1 = 0)
    (mem : seed.memory = left ++ x :: (xs ++ right))
    (ptr : read seed 10 = left.length)
    (stop : read seed 11 = left.length + 1 + xs.length)
    (small : left.length + 1 + xs.length < modulus) :
    Total (C.dispatch image.base blocks) (resume seed 0x42010006)
      (mask (read seed 12 + bumpSum (x::xs)))
      (left ++ ((x::xs).map incByte ++ right))
      (seed.events ++ bumpLog left.length (x::xs)) := by
  induction len : xs.length using Nat.strongRecOn generalizing left x seed xs with
  | ind n ih =>
    let a := resume seed 0x42010006
    let b := {C.fall 4 (write a 13 x.val) with events := seed.events ++ [Event.load left.length 1]}
    have pa : read a 10 = left.length := ptr
    have ld : loadLE a left.length 1 = some x.val := load_head (s := a) mem (by omega)
    refine onward b (fun _ => C.advance 0x42010006 b rfl rfl (by decide) (by change loadResult a (addr a 10 0) 1 (fun v => next (write a 13 v)) = _; rw [addr_zero, pa]; unfold loadResult; rw [ld]; rfl) (by decide)) rfl ?_
    let c := C.fall 2 (write b 13 (addImm (read b 13) 1))
    refine onward c (fun _ => C.advance 0x4201000a c rfl rfl (by decide) (by rfl) (by decide)) rfl ?_
    have bx : read b 13 = x.val := by
      change mask (mask x.val) = _
      rw [mask_mask]
      exact Nat.mod_eq_of_lt (by unfold modulus; omega)
    have cx : read c 13 = x.val+1 := by
      change mask (mask (addImm (read b 13) 1)) = _
      rw [bx, byte_inc]
    have pc10 : read c 10 = left.length := ptr
    let d := {C.fall 4 c with memory := left ++ incByte x :: (xs ++ right), events := b.events ++ [Event.store left.length 1 (x.val+1)]}
    have st := store_head (s := next c) (left := left) (x := x) (tail := xs ++ right) mem (by omega)
    refine onward d (fun _ => C.advance 0x4201000c d rfl rfl (by decide) (by change storeResult c (addr c 10 0) 1 (read c 13) = _; rw [addr_zero, pc10, cx]; unfold storeResult; rw [st]; rfl) (by decide)) rfl ?_
    let e := C.fall 4 (write d 13 (read d 13 &&& unsigned 255))
    refine onward e (fun _ => C.advance 0x42010010 e rfl rfl (by decide) (by rfl) (by decide)) rfl ?_
    let f := C.fall 2 (write e 10 (addImm (read e 10) 1))
    refine onward f (fun _ => C.advance 0x42010014 f rfl rfl (by decide) (by rfl) (by decide)) rfl ?_
    let g := C.fall 2 (write f 12 (read f 12 + read f 13))
    refine onward g (fun _ => C.advance 0x42010016 g rfl rfl (by decide) (by rfl) (by decide)) rfl ?_
    have px : read g 10 = left.length+1 := by
      change mask (mask (addImm (read c 10) 1)) = _
      rw [pc10, add_one, mask_mask, mask_mask]
      exact Nat.mod_eq_of_lt (by omega)
    have value : read g 12 = mask (read seed 12 + (incByte x).val) := by
      have hx : read f 13 = (incByte x).val := by
        change mask (mask (read c 13 &&& unsigned 255)) = _
        rw [cx, narrow]
      change mask (mask (read seed 12 + read f 13)) = _
      rw [mask_mask, hx]
    have he : read g 11 = read seed 11 := rfl
    have ev : g.events = seed.events ++ [Event.load left.length 1, Event.store left.length 1 (x.val+1)] := by
      change (seed.events ++ [Event.load left.length 1]) ++ [Event.store left.length 1 (x.val+1)] = _
      rw [List.append_assoc]
      rfl
    cases xs with
    | nil =>
      have eq : ¬ read g 10 ≠ read g 11 := by rw [px, he, stop]; simp
      let t := C.fall 4 g
      refine onward t (fun _ => C.advance 0x42010018 t rfl rfl (by decide) (by change some (if read g 10 ≠ read g 11 then branch g (-18) else C.fall 4 g) = _; rw [ite_eq_right eq]) (by decide)) rfl ?_
      have done := finishArray g hr
      rw [value, ev] at done
      simp only [bumpSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, List.cons_append, List.nil_append, bumpLog] at done ⊢
      exact done
    | cons y ys =>
      have ne : read g 10 ≠ read g 11 := by rw [px, he, stop]; simp
      let t := {g with pc := 0x42010006}
      refine onward t (fun _ => C.advance 0x42010018 t rfl rfl (by decide) (by change some (if read g 10 ≠ read g 11 then branch g (-18) else C.fall 4 g) = _; rw [ite_eq_left ne, C.taken g 0x42010018 (-18) 0x42010006 rfl rfl]) (by decide)) rfl ?_
      let pre := left ++ [incByte x]
      have plen : pre.length = left.length + 1 := by simp [pre]
      have gm : g.memory = pre ++ y :: (ys ++ right) := by
        unfold pre
        rw [List.append_assoc]
        rfl
      have done := ih ys.length (by simp at len; omega) pre y ys g hr gm
        (px.trans plen.symm) (by rw [he, stop, plen, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm (left.length+1) ys.length 1])
        (by rw [plen]; simp at small; omega) rfl
      rw [value, ev, plen] at done
      simp only [bumpSum, List.map_cons, List.sum_cons, bumpLog, pre,
        List.append_assoc, List.cons_append, List.nil_append, mask,
        Nat.mod_add_mod, Nat.add_assoc] at done ⊢
      exact done

/-- Total for every non-wrapping slice, with arbitrary bytes on either side.
    Besides the returned sum, this fixes every byte and the full access log. -/
theorem array_correct (left xs right : List Byte) (s : State) (z : Nat)
    (mem : s.memory = left ++ (xs ++ right))
    (bound : left.length + xs.length < modulus) :
    Total (C.machine image) (enter image.entry left.length xs.length z s)
      (array xs).1 (left ++ ((array xs).2 ++ right)) (s.events ++ bumpLog left.length xs) := by
  rw [C.specialize checked]
  let a := enter image.entry left.length xs.length z s
  let b := C.fall 2 (write a 12 0)
  refine onward b (fun _ => C.advance 0x42010000 b rfl rfl (by decide) (by rfl) (by decide)) rfl ?_
  have hx : read b 10 = left.length := Nat.mod_eq_of_lt (show left.length < modulus by omega)
  have hy : read b 11 = xs.length := Nat.mod_eq_of_lt (show xs.length < modulus by omega)
  cases xs with
  | nil =>
    have eq : read b 11 = 0 := hy
    let t := {b with pc := 0x4201001c}
    refine onward t (fun _ => C.advance 0x42010002 t rfl rfl (by decide) (by change some (if read b 11 = 0 then branch b 26 else C.fall 2 b) = _; rw [ite_eq_left eq, C.taken b 0x42010002 26 0x4201001c rfl rfl]) (by decide)) rfl ?_
    rw [show bumpLog left.length [] = [] from rfl, List.append_nil]
    have done := finishArray b rfl
    rw [show b.memory = left ++ ([] ++ right) from mem] at done
    exact done
  | cons x xs =>
    have hn : read b 11 = xs.length+1 := hy
    have ne : ¬ read b 11 = 0 := fun bad => Nat.succ_ne_zero _ (hn.symm.trans bad)
    let c := C.fall 2 b
    refine onward c (fun _ => C.advance 0x42010002 c rfl rfl (by decide) (by change some (if read b 11 = 0 then branch b 26 else C.fall 2 b) = _; rw [ite_eq_right ne]) (by decide)) rfl ?_
    let d := C.fall 2 (write c 11 (read b 11 + read b 10))
    refine onward d (fun _ => C.advance 0x42010004 d rfl rfl (by decide) (by rfl) (by decide)) rfl ?_
    have endp : read d 11 = left.length+1+xs.length := by
      change mask (mask (read b 11 + read b 10)) = _
      rw [hx, hn, Nat.add_comm (xs.length+1), mask_mask]
      rw [show mask (left.length+(xs.length+1)) = left.length+(xs.length+1) from
        Nat.mod_eq_of_lt bound]
      omega
    have done := scan left x xs right d rfl mem hx endp (by simp at bound; omega)
    rw [show read d 12 = 0 from rfl, Nat.zero_add] at done
    exact done

end IMCCBump
