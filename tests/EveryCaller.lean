import RV2Lean.Caller
import Generated.CMix
import Generated.CCaller

/-! `Correct` accepts two programs that jump to a null pointer. `EveryCaller`
    rejects both and still holds for compiled C, including a function that
    spills its return address. -/
open Machine.RiscV RV2Lean RV2Lean.Stride
namespace EveryCallerTests
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def blank : State := ⟨0, fun _ => 0, [], [], false, none⟩

/-- `jr t1` with t1 = 0. -/
def nullJump : Image := ⟨0x20000, 0x20000, [(0x67, 0x00, 0x03, 0x00)]⟩

/-- `mv ra, a1; ret` with a1 = 0. It ends in an ordinary `ret`. -/
def nullLink : Image := ⟨0x20000, 0x20000, [(0x93, 0x80, 0x05, 0x00), (0x67, 0x80, 0x00, 0x00)]⟩

def start : State := enter 0x20000 1 0 3 blank

theorem nullJump_correct : Correct nullJump start 1 := spec_of_observe (n := 1) (by decide +kernel)
theorem nullLink_correct : Correct nullLink start 1 := spec_of_observe (n := 2) (by decide +kernel)

theorem nullJump_rejected (v m log) : ¬ EveryCaller (machine nullJump) 4 start v m log := fun h =>
  strays (n := 2) (by decide +kernel) v _ _
    (h 4 (.of_image _ (by decide) (by decide) (by decide)))

theorem nullLink_rejected (v m log) : ¬ EveryCaller (machine nullLink) 4 start v m log := fun h =>
  strays (n := 3) (by decide +kernel) v _ _
    (h 4 (.of_image _ (by decide) (by decide) (by decide)))

/-- Compiled multiply-add returns to every caller with the same value. -/
theorem mix_every_caller (x y z : Nat) (s : State) :
    EveryCaller (machine CMix.image) 4 (enter CMix.image.entry x y z s) (CMix.scalar x y z)
      (fun _ => s.memory) (fun _ => s.events) := by
  rw [specialize CMix.checked]
  intro back env
  have expansion : CMix.scalar x y z = (
    let a0 := mask (mask ((mask y) * (mask x)))
    let a0 := mask (mask (a0 + (mask z)))
    a0) := by
    simp only [CMix.scalar, mask_mask]
  rw [expansion]
  refine ⟨3, ?_⟩
  let s0 := calledFrom back (enter CMix.image.entry x y z s)
  let s1 : State := next (write s0 10 ((mask y) * (mask x)))
  rw [advanceAt env 0x80010000 0 s1 rfl rfl (by decide) (by rfl)]
  let s2 : State := next (write s1 10 ((mask (mask ((mask y) * (mask x)))) + (mask z)))
  rw [advanceAt env 0x80010004 1 s2 rfl rfl (by decide) (by rfl)]
  let s3 : State := {s2 with pc := back}
  have ra : read s2 1 = back := Nat.mod_eq_of_lt env.small
  rw [advanceAt env 0x80010008 2 s3 rfl rfl (by decide) (by exact ret_to ra env.small env.aligned)]
  exact arrived rfl rfl

/-- Nothing is lost: the published contract follows. -/
theorem mix_correct_again (x y z : Nat) (s : State) :
    Correct CMix.image (enter CMix.image.entry x y z s) (CMix.scalar x y z) :=
  (mix_every_caller x y z s).correct (.of_image _ (by decide) (by decide) (by decide))

/-- Compiled code with a call. It stores the caller's address, calls a helper,
    reloads the address and returns there. RAM and events name that address. -/
theorem call_every_caller (x y z p : Nat) (s : State)
    (sp : read s 2 = p+16) (bound : p+16 < modulus) (fits : p+16 ≤ s.memory.length) :
    EveryCaller (machine CCaller.image) 4 (enter CCaller.image.entry x y z s) (CCaller.call x)
      (fun back => put s.memory (p+12) 4 back)
      (fun back => (s.events ++ [Event.store (p+12) 4 back]) ++ [Event.load (p+12) 4]) := by
  rw [specialize CCaller.checked]
  intro back env
  have ok : Fits s.memory.length 4 (p+12) := by unfold Fits; omega
  let m := put s.memory (p+12) 4 back
  have okm : Fits m.length 4 (p+12) := by rw [length_put]; exact ok
  let a := calledFrom back (enter CCaller.image.entry x y z s)
  have ra : read a 1 = back := Nat.mod_eq_of_lt env.small
  let b := next (write a 2 (addImm (read a 2) (-16)))
  have low : read b 2 = p := by
    change mask (mask (addImm (read s 2) (-Int.ofNat 16))) = p
    rw [sp, shiftSP _ 16 (by omega) bound, Nat.add_sub_cancel]
  refine ⟨9, ?_⟩
  rw [advanceAt env 0x80010008 2 b rfl rfl (by decide) (by rfl)]
  let t3 := {next b with memory := m, events := s.events ++ [Event.store (p+12) 4 back]}
  rw [advanceAt env 0x8001000c 3 t3 rfl rfl (by decide) (by
    change storeResult b (addr b 2 (Int.ofNat 12)) 4 (read b 1) = _
    rw [stackAddr b p 12 low (by omega), show read b 1 = back from ra]
    unfold storeResult
    rw [put_ok (next b) s.memory (p+12) 4 back rfl ok]
    rfl)]
  let t4 := {write t3 1 0x80010014 with pc := 0x80010000}
  rw [advanceAt env 0x80010010 4 t4 rfl rfl (by decide) (by
    change jump t3 1 (unsigned (Int.ofNat t3.pc + (-16))) = _
    rw [show t3.pc = 2147549200 from rfl]; rfl)]
  let t5 := next (write t4 10 ((read t4 10) * (read t4 10)))
  rw [advanceAt env 0x80010000 0 t5 rfl rfl (by decide) (by rfl)]
  let t6 := {t5 with pc := 0x80010014}
  rw [advanceAt env 0x80010004 1 t6 rfl rfl (by decide) (by
    exact ret_to (s := t5) (back := 0x80010014) rfl (by decide) (by decide))]
  let t7 := next (write t6 10 (addImm (read t6 10) 1))
  rw [advanceAt env 0x80010014 5 t7 rfl rfl (by decide) (by rfl)]
  let t8 := {next (write t7 1 back) with events := t7.events ++ [Event.load (p+12) 4]}
  rw [advanceAt env 0x80010018 6 t8 rfl rfl (by decide) (by
    change loadResult t7 (addr t7 2 (Int.ofNat 12)) 4 (fun v => next (write t7 1 v)) = _
    rw [stackAddr t7 p 12 low (by omega)]
    unfold loadResult
    rw [fetch_ok t7 m (p+12) 4 rfl okm, StackSlot.restore _ _ _ ok, mask, Nat.mod_eq_of_lt env.small]
    rfl)]
  let t9 := next (write t8 2 (addImm (read t8 2) 16))
  rw [advanceAt env 0x8001001c 7 t9 rfl rfl (by decide) (by rfl)]
  let u := {t9 with pc := back}
  have ra9 : read t9 1 = back := by
    change mask (mask back) = back
    rw [mask_mask]; exact Nat.mod_eq_of_lt env.small
  rw [advanceAt env 0x80010020 8 u rfl rfl (by decide) (by exact ret_to ra9 env.small env.aligned)]
  have hx : read u 10 = CCaller.call x := by
    change mask (mask (addImm (mask (mask (mask x * mask x))) 1)) = _
    simp only [CCaller.call, CCaller.leaf, mask_mask]
  have hs : read u 2 = read a 2 := by
    change mask (mask (addImm (read b 2) (Int.ofNat 16))) = read s 2
    rw [low, raiseSP p 16 bound, sp]
  have fr : RV2Lean.frame u = RV2Lean.frame a := by
    unfold RV2Lean.frame; rw [List.map_cons, List.map_cons, hs]; rfl
  rw [← hx, show RV2Lean.frame (calledFrom back (enter CCaller.image.entry x y z s)) = RV2Lean.frame u from fr.symm]
  exact arrived rfl rfl

end EveryCallerTests
