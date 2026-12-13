import Examples

/-! Additional application proofs. These distinguish a universal input contract
from closed examples of changing RAM, bounds faults and nested control flow. -/
open Machine.RiscV RV2Lean
namespace Application
set_option maxRecDepth 8192

def fresh (pc x n m : Nat) (ram : List Byte) : State :=
  enter pc x n m {pc := 0, regs := fun r => if r = 2 then 16 else 0, memory := ram}

def Finished (rom : Image) (s : State) (v : Nat) (ram : List Byte) (trace : List Event) :=
  ∃ t, Returns rom 0 s t ∧ read t 10 = v ∧ frame t = frame s ∧ t.memory = ram ∧ t.events = trace

theorem finish {rom : Image} {n : Nat} {s : State} {v : Nat}
    {ram : List Byte} {trace : List Event}
    (h : observe (drive (machine rom) 0 n s) = some (v, frame s, ram, trace)) :
    Finished rom s v ram trace := by
  cases he : drive (machine rom) 0 n s with
  | returned t =>
    simp only [he, observe, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨t, returns_of_drive he, h⟩
  | _ => simp [he, observe] at h

theorem bump_slice :
    Finished CBump.image (fresh CBump.image.entry 1 2 0 [42,255,6,99])
      7 [42,0,7,99] [.load 1 1, .store 1 1 256, .load 2 1, .store 2 1 7] := by
  apply finish (n := 19)
  rw [CBump.correspondence]
  decide +kernel

def faultCode : Outcome → Option Nat
  | .fault s => s.trap
  | _ => none

theorem bump_invalid :
    faultCode (drive (machine CBump.image) 0 32
      (fresh CBump.image.entry 1 2 0 [42,255])) = some 1 := by
  rw [CBump.correspondence]
  decide +kernel

theorem nested_example :
    Correct CNested.image (fresh CNested.image.entry 2 2 2 []) 130323 := by
  apply spec_of_observe (n := 96)
  rw [CNested.correspondence]
  decide +kernel

/-- A direct JAL, nested return, stack spill and reload. Fixed aligned stack.
    The input ranges over all unsigned words. -/
theorem call_square (x : Spec.U32) :
    Finished CCaller.image (fresh CCaller.image.entry x 0 0 (List.replicate 16 0))
      ((x.val^2+1) % 2^32) (List.replicate 16 0) [.store 12 4 0, .load 12 4] := by
  let s0 := fresh CCaller.image.entry x 0 0 (List.replicate 16 0)
  let s1 := next (write s0 2 0)
  let s2 := {next s1 with events := [.store 12 4 0]}
  let s3 := {write s2 1 0x80010014 with pc := 0x80010000}
  let s4 := next (write s3 10 (mask x.val * mask x.val))
  let s5 := {s4 with pc := 0x80010014}
  let s6 := next (write s5 10 (addImm (read s5 10) 1))
  let s7 := {next (write s6 1 0) with events := [.store 12 4 0, .load 12 4]}
  let s8 := next (write s7 2 16)
  let s9 := {s8 with pc := 0}
  apply finish (n := 9)
  rw [CCaller.correspondence]
  unfold CCaller.lifted
  rw [advance 0x80010008 2 s1 rfl rfl (by decide) (by rfl) (by rfl)]
  rw [advance 0x8001000c 3 s2 rfl rfl (by decide) (by rfl) (by
    change storeResult s1 (addr s1 2 12) 4 (read s1 1) = _
    rw [show addr s1 2 12 = 12 from rfl, show read s1 1 = 0 from rfl]
    rfl)]
  rw [advance 0x80010010 4 s3 rfl rfl (by decide) (by rfl) (by
    change jump s2 1 (unsigned (Int.ofNat s2.pc + (-16))) = _
    rw [show s2.pc = 0x80010010 from rfl]
    rfl)]
  rw [advance 0x80010000 0 s4 rfl rfl (by decide) (by rfl) (by rfl)]
  rw [advance 0x80010004 1 s5 rfl rfl (by decide) (by rfl) (by
    change jump s4 0 (addr s4 1 0 &&& 0xfffffffe) = _
    unfold addr
    rw [show read s4 1 = 0x80010014 from rfl]
    rfl)]
  rw [advance 0x80010014 5 s6 rfl rfl (by decide) (by rfl) (by rfl)]
  rw [advance 0x80010018 6 s7 rfl rfl (by decide) (by rfl) (by
    change loadResult s6 (addr s6 2 12) 4 (fun v => next (write s6 1 v)) = _
    rw [show addr s6 2 12 = 12 from rfl]
    unfold loadResult
    rw [show loadLE s6 12 4 = some 0 from by
      unfold loadLE
      rw [show s6.memory = List.replicate 16 0 from rfl]
      rfl]
    rfl)]
  rw [advance 0x8001001c 7 s8 rfl rfl (by decide) (by rfl) (by rfl)]
  rw [advance 0x80010020 8 s9 rfl rfl (by decide) (by rfl) (by exact ret_zero s8 rfl)]
  have hx : read s9 10 = (x.val^2+1) % 2^32 := by
    change mask (mask (addImm (mask (mask (mask x.val * mask x.val))) 1)) = _
    rw [mask_mask, mask_mask, bounded, Nat.pow_two]
    unfold addImm signed32 unsigned sext mask modulus
    simp only [Nat.mod_mod, Int.ofNat_eq_natCast, Int.natCast_pow]
    split <;> omega
  rw [← hx]
  rfl

end Application
