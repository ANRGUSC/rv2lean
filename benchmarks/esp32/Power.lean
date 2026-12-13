import Lean
import Esp32_gcc_dsp_power_of_two
import Esp32_clang_dsp_power_of_two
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

/-- Signed input. Arithmetic right shift never reaches zero for negative
    words, so the implementation's bounded search returns its default. -/
def exponent (n : Nat) : Nat :=
  if n < 2^31 then Nat.log2 n else 0

open Esp32_gcc_dsp_power_of_two in
theorem shift (n : Nat) (hn : n < modulus) :
    update n = if n < 2^31 then n / 2 else n / 2 + 2^31 := by
  change mask (unsigned (signed32 n / 2^1)) = _
  unfold mask unsigned signed32 sext modulus at *
  simp only [Int.ofNat_eq_natCast, Int.natCast_pow]
  split <;> split <;> omega

open Esp32_gcc_dsp_power_of_two in
theorem shifted (k n j : Nat) :
    search n j k = Esp32_clang_dsp_power_of_two.search n j k := by
  induction k generalizing n j with
  | zero => rfl
  | succ k ih =>
    rw [search,Esp32_clang_dsp_power_of_two.search]
    change (if update n = 0 then j else _) =
      (if update n = 0 then j else Esp32_clang_dsp_power_of_two.search (update n) (j+1) k)
    rw [ih]

open Esp32_gcc_dsp_power_of_two in
theorem negative (k n j : Nat) (hn : n < modulus) (hi : n ≥ 2^31) :
    search n j k = 0 := by
  induction k generalizing n j with
  | zero => rfl
  | succ k ih =>
    rw [search,shift n hn,ite_eq_right (Nat.not_lt_of_ge hi),ite_eq_right (by omega)]
    apply ih <;> unfold modulus at * <;> omega

open Esp32_gcc_dsp_power_of_two in
theorem positive (k n j : Nat) (hn : n < 2^31) (small : n.log2 < k) :
    search n j k = j+n.log2 := by
  induction k generalizing n j with
  | zero => omega
  | succ k ih =>
    rw [search,shift n (by unfold modulus; omega), ite_eq_left hn]
    by_cases h : 2 ≤ n
    · have eq := Nat.log2_def n
      rw [ite_eq_left h] at eq
      rw [ite_eq_right (by omega),ih (n/2) (j+1) (by omega) (by omega)]
      omega
    · rw [ite_eq_left (by omega),Nat.log2_def,ite_eq_right h,Nat.add_zero]

open Esp32_gcc_dsp_power_of_two in
theorem exponent_binaries (n : Fin modulus) (y z : Nat) (s : State) :
    C.Correct image (enter image.entry n.val y z s) (exponent n.val) ∧
    C.Correct Esp32_clang_dsp_power_of_two.image
      (enter Esp32_clang_dsp_power_of_two.image.entry n.val y z s) (exponent n.val) := by
  have eq : scalar n.val y z = exponent n.val := by
    unfold scalar exponent
    rw [show mask n.val = n.val from Nat.mod_eq_of_lt n.isLt]
    split
    next small =>
      have le : n.val.log2 < 32 := by
        by_cases hn : n.val = 0
        · rw [hn]; decide
        · exact (Nat.log2_lt hn).mpr n.isLt
      rw [positive 32 n.val 0 small le, Nat.zero_add]
    next big => exact negative 32 n.val 0 n.isLt (Nat.le_of_not_lt big)
  have same : scalar n.val y z = Esp32_clang_dsp_power_of_two.scalar n.val y z :=
    shifted 32 (mask n.val) 0
  rw [← eq]
  exact ⟨scalar_correct _ _ _ _, same.symm ▸ Esp32_clang_dsp_power_of_two.scalar_correct n.val y z s⟩

open Lean in
run_meta do
  for ax in (← collectAxioms ``both_binaries) ++ (← collectAxioms ``exponent_binaries) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in both_binaries"
end Espressif
