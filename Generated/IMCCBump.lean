-- RV32IMC. ELF SHA-256 f6c78de5624d8b70fd9367ccb272c017e0d1f718e792ba55ff24f72cc50a4b79  file offset 4096
import RV2Lean.Rules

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

private def byteSum (xs : List Byte) : Nat := (xs.map Fin.val).sum
def visits (p : Nat) : List Byte → List Event
  | [] => []
  | x::xs => .load p 1 :: .store p 1 (x.val+1) :: visits (p+1) xs

/-- Return value and final contents of the selected byte slice. -/
def array (xs : List Byte) : Nat × List Byte :=
  (mask (bumpSum xs), xs.map incByte)

private theorem finishArray (seed : State) (hr : read seed 1 = 0) :
    Total (C.dispatch image.base blocks) (resume seed 0x4201001c) (read seed 12) seed.memory seed.events := by
  let s := resume seed 0x4201001c
  let q10 := C.fall 2 (write s 10 (0 + read s 12))
  refine onward q10 (fun _ => C.advance 0x4201001c q10 rfl rfl (by decide) (by rfl) (by decide)) (volatile_write s 10 _ (by decide)) ?_
  have qeq10 : read q10 10 = read s 12 := by
    change mask (mask (0 + read s 12)) = _
    rw [Nat.zero_add, mask_mask, read_mask]
  let done := {q10 with pc := 0}
  refine onward done (fun _ => C.advance 0x4201001e done rfl rfl (by decide) (by exact C.ret_zero q10 2 hr) (by decide)) rfl ?_
  have out : read done 10 = read seed 12 := (qeq10.trans rfl)
  exact ⟨0, by rw [← out]; rfl⟩

private theorem scan (left : List Byte) (x : Byte) (xs right : List Byte)
    (seed : State) (hr : read seed 1 = 0)
    (mem : seed.memory = left ++ x :: (xs ++ right))
    (pointer : read seed 10 = left.length)
    (stop : read seed 11 = left.length + 1 + xs.length)
    (small : left.length + 1 + xs.length < modulus) :
    Total (C.dispatch image.base blocks) (resume seed 0x42010006)
      (mask (read seed 12 + bumpSum (x::xs)))
      (left ++ ((x::xs).map incByte ++ right))
      (seed.events ++ visits left.length (x::xs)) := by
  induction len : xs.length using Nat.strongRecOn generalizing left x seed xs with
  | ind n ih =>
    let a := resume seed 0x42010006
    let q3 := {C.fall 4 (write a 13 x.val) with events := seed.events ++ [Event.load left.length 1]}
    have ld : loadLE a left.length 1 = some x.val := load_head (s := a) mem (by omega)
    refine onward q3 (fun _ => C.advance 0x42010006 q3 rfl rfl (by decide) (by change loadResult a (addr a 10 0) 1 (fun v => next (write a 13 v)) = _; rw [addr_zero, show read a 10 = _ from pointer]; unfold loadResult; rw [ld]; rfl) (by decide)) rfl ?_
    have val3 : read q3 13 = x.val := by
      change mask (mask x.val) = _
      rw [mask_mask]
      exact Nat.mod_eq_of_lt (by unfold modulus; omega)
    let q4 := C.fall 2 (write q3 13 (addImm (read q3 13) 1))
    refine onward q4 (fun _ => C.advance 0x4201000a q4 rfl rfl (by decide) (by rfl) (by decide)) (volatile_write q3 13 _ (by decide)) ?_
    have val4 : read q4 13 = x.val+1 := by
      change mask (mask (addImm (read q3 13) 1)) = _
      rw [show read q3 13 = _ from val3, byte_inc]
    let q5 := {C.fall 4 q4 with memory := left ++ incByte x :: (xs ++ right), events := q4.events ++ [Event.store left.length 1 (x.val+1)]}
    have st := store_head (s := next q4) (left := left) (x := x) (tail := xs ++ right) mem (by omega)
    refine onward q5 (fun _ => C.advance 0x4201000c q5 rfl rfl (by decide) (by exact congrArg (C.data 4 q4) (store_step q4 10 13 0 left.length (x.val+1) _ ((addr_zero q4 10).trans pointer) val4 st)) (by decide)) (frame_regs _ _ rfl) ?_
    let q6 := C.fall 4 (write q5 13 (read q5 13 &&& unsigned 255))
    refine onward q6 (fun _ => C.advance 0x42010010 q6 rfl rfl (by decide) (by rfl) (by decide)) (volatile_write q5 13 _ (by decide)) ?_
    have val6 : read q6 13 = (incByte x).val := by
      change mask (mask (read q5 13 &&& unsigned 255)) = _
      rw [show read q5 13 = _ from val4, narrow]
    let q7 := C.fall 2 (write q6 10 (addImm (read q6 10) 1))
    refine onward q7 (fun _ => C.advance 0x42010014 q7 rfl rfl (by decide) (by rfl) (by decide)) (volatile_write q6 10 _ (by decide)) ?_
    have val7 : read q7 10 = left.length+1 := by
      change mask (mask (addImm (read q6 10) 1)) = _
      rw [show read q6 10 = _ from pointer, add_one, mask_mask, mask_mask]
      exact Nat.mod_eq_of_lt (by omega)
    let q8 := C.fall 2 (write q7 12 (read q7 12 + read q7 13))
    refine onward q8 (fun _ => C.advance 0x42010016 q8 rfl rfl (by decide) (by rfl) (by decide)) (volatile_write q7 12 _ (by decide)) ?_
    have val8 : read q8 12 = mask (read seed 12 + (incByte x).val) := by
      change mask (mask (read seed 12 + read q7 13)) = _
      rw [mask_mask, show read q7 13 = _ from val6]
    have px : read q8 10 = left.length+1 := val7
    have cmp : read q8 10 = left.length+1 := val7
    have value : read q8 12 = mask (read seed 12 + (incByte x).val) := val8
    have he : read q8 11 = read seed 11 := rfl
    have ev : q8.events = seed.events ++ [Event.load left.length 1, Event.store left.length 1 (x.val+1)] := by
      change (seed.events ++ [Event.load left.length 1]) ++ [Event.store left.length 1 (x.val+1)] = _
      rw [List.append_assoc]
      rfl
    cases xs with
    | nil =>
      have eq : ¬ read q8 10 ≠ read q8 11 := by rw [cmp, he, stop]; simp
      let t := C.fall 4 q8
      refine onward t (fun _ => C.advance 0x42010018 t rfl rfl (by decide) (by change some (if read q8 10 ≠ read q8 11 then branch q8 (-18) else C.fall 4 q8) = _; rw [ite_eq_right eq]) (by decide)) rfl ?_
      have done := finishArray q8 hr
      rw [value, ev] at done

      simp only [bumpSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, List.cons_append, List.nil_append, visits] at done ⊢
      exact done
    | cons y ys =>
      have ne : read q8 10 ≠ read q8 11 := by rw [cmp, he, stop]; simp
      let t := {q8 with pc := 0x42010006}
      refine onward t (fun _ => C.advance 0x42010018 t rfl rfl (by decide) (by change some (if read q8 10 ≠ read q8 11 then branch q8 (-18) else C.fall 4 q8) = _; rw [ite_eq_left ne, C.taken q8 0x42010018 (-18) 0x42010006 rfl rfl]) (by decide)) rfl ?_
      let pre := left ++ [incByte x]
      have plen : pre.length = left.length + 1 := by simp [pre]
      have gm : q8.memory = pre ++ y :: (ys ++ right) := by
        unfold pre
        rw [List.append_assoc]
        rfl
      have done := ih ys.length (by simp at len; omega) pre y ys q8 hr gm
        (px.trans plen.symm) (by rw [he, stop, plen, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm (left.length+1) ys.length 1])
        (by rw [plen]; simp at small; omega) rfl
      rw [value, ev, plen] at done
      simp only [bumpSum, List.map_cons, List.sum_cons, visits, pre,
        List.append_assoc, List.cons_append, List.nil_append, mask,
        Nat.mod_add_mod, Nat.add_assoc] at done ⊢

      exact done

/-- All non-wrapping slices, including empty inputs, with a memory frame and exact trace. -/
theorem array_correct (left xs right : List Byte) (s : State) (z : Nat)
    (mem : s.memory = left ++ (xs ++ right))
    (bound : left.length + xs.length < modulus) :
    Total (C.machine image) (enter image.entry left.length xs.length z s)
      (array xs).1 (left ++ ((array xs).2 ++ right)) (s.events ++ visits left.length xs) := by
  rw [C.specialize checked]
  let a := enter image.entry left.length xs.length z s
  have hx : read a 10 = left.length := Nat.mod_eq_of_lt (show left.length < modulus by omega)
  have hy : read a 11 = xs.length := Nat.mod_eq_of_lt (show xs.length < modulus by omega)
  cases xs with
  | nil =>
    let q0 := C.fall 2 (write a 12 (addImm (read a 0) 0))
    refine onward q0 (fun _ => C.advance 0x42010000 q0 rfl rfl (by decide) (by rfl) (by decide)) (volatile_write a 12 _ (by decide)) ?_
    have qeq0 : read q0 12 = read a 0 := by
      change mask (mask (addImm (read a 0) 0)) = _
      rw [add_zero, mask_mask, mask_mask, read_mask]
    have eq : read q0 11 = 0 := hy
    let q1 := {q0 with pc := 0x4201001c}
    refine onward q1 (fun _ => C.advance 0x42010002 q1 rfl rfl (by decide) (by change some (if read q0 11 = 0 then branch q0 26 else C.fall 2 q0) = _; rw [ite_eq_left eq, C.taken q0 0x42010002 26 0x4201001c rfl rfl]) (by decide)) rfl ?_
    have hr : read q1 1 = 0 := rfl
    let q10 := C.fall 2 (write q1 10 (0 + read q1 12))
    refine onward q10 (fun _ => C.advance 0x4201001c q10 rfl rfl (by decide) (by rfl) (by decide)) (volatile_write q1 10 _ (by decide)) ?_
    have qeq10 : read q10 10 = read q1 12 := by
      change mask (mask (0 + read q1 12)) = _
      rw [Nat.zero_add, mask_mask, read_mask]
    let done := {q10 with pc := 0}
    refine onward done (fun _ => C.advance 0x4201001e done rfl rfl (by decide) (by exact C.ret_zero q10 2 hr) (by decide)) rfl ?_
    refine ⟨0, ?_⟩
    simp only [visits, List.append_nil]
    rw [show (array []).2 = [] from rfl, ← mem]
    rfl
  | cons x xs =>
    simp only [List.length_cons] at bound hy
    let q0 := C.fall 2 (write a 12 (addImm (read a 0) 0))
    refine onward q0 (fun _ => C.advance 0x42010000 q0 rfl rfl (by decide) (by rfl) (by decide)) (volatile_write a 12 _ (by decide)) ?_
    have qeq0 : read q0 12 = read a 0 := by
      change mask (mask (addImm (read a 0) 0)) = _
      rw [add_zero, mask_mask, mask_mask, read_mask]
    have ne : ¬ read q0 11 = 0 := fun bad => Nat.succ_ne_zero _ (hy.symm.trans bad)
    let q1 := C.fall 2 q0
    refine onward q1 (fun _ => C.advance 0x42010002 q1 rfl rfl (by decide) (by change some (if read q0 11 = 0 then branch q0 26 else C.fall 2 q0) = _; rw [ite_eq_right ne]) (by decide)) rfl ?_
    let q2 := C.fall 2 (write q1 11 (read q1 11 + read q1 10))
    refine onward q2 (fun _ => C.advance 0x42010004 q2 rfl rfl (by decide) (by rfl) (by decide)) (volatile_write q1 11 _ (by decide)) ?_
    have endp2 : read q2 11 = left.length+1+xs.length := by
      change mask (mask (read q1 11 + read q1 10)) = _
      rw [mask_mask, show read q1 11 = _ from hy, show read q1 10 = _ from hx]
      apply Eq.trans (Nat.mod_eq_of_lt (by omega))
      omega
    have done := scan left x xs right q2 rfl mem hx endp2 (by omega)
    rw [show read q2 12 = 0 from (qeq0.trans rfl), Nat.zero_add] at done
    exact done

end IMCCBump
