import Lean
import Esp32_gcc_dsp_is_power_of_two
import Esp32_clang_dsp_is_power_of_two

open Machine.RiscV RV2Lean

namespace Espressif

/-- Lean's predicate is defined as the existence of a natural k with n = 2^k. -/
def power (n : Nat) := if n.isPowerOfTwo then 1 else 0

theorem both_scalars (n y z : Nat) (hn : n < modulus) :
    Esp32_gcc_dsp_is_power_of_two.scalar n y z = power n ∧
    Esp32_clang_dsp_is_power_of_two.scalar n y z = power n := by
  have hm : mask n = n := Nat.mod_eq_of_lt hn
  simp only [Esp32_gcc_dsp_is_power_of_two.scalar, Esp32_clang_dsp_is_power_of_two.scalar,
    hm, power]
  cases n with
  | zero => constructor <;> rfl
  | succ m =>
    have hl : m < modulus := Nat.lt_of_succ_lt hn
    have hm' : mask m = m := Nat.mod_eq_of_lt hl
    have ha : mask ((m + 1) &&& m) = ((m + 1) &&& m) :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right hl)
    have pow := Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (Nat.succ_ne_zero m)
    simp only [Nat.succ_sub_one] at pow
    simp only [Nat.succ_ne_zero, ite_false, decrement hn, hm', ha, show unsigned 1 = 1 by rfl,
      Nat.lt_one_iff, pow]
    split <;> constructor <;> rfl

open Esp32_gcc_dsp_is_power_of_two in
theorem both_binaries (n : Fin modulus) (y z : Nat) (s : State) :
    C.Correct image (enter image.entry n.val y z s) (power n.val) ∧
    C.Correct Esp32_clang_dsp_is_power_of_two.image
      (enter Esp32_clang_dsp_is_power_of_two.image.entry n.val y z s) (power n.val) := by
  obtain ⟨g, c⟩ := both_scalars n.val y z n.isLt
  constructor
  · rw [← g]; exact scalar_correct _ _ _ _
  · rw [← c]; exact Esp32_clang_dsp_is_power_of_two.scalar_correct _ _ _ _

open Lean in
run_meta do
  for ax in ← collectAxioms ``both_binaries do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in both_binaries"
end Espressif
