import Generated.IMCCBigger
import Generated.IMCCBump
import Generated.IMCCCaller
import Generated.IMCCMix
import Generated.IMCCNested
import Generated.IMCCSquareN
import Generated.IMCRustBigger
import Generated.IMCRustMix
import Generated.IMCRustSquareN
import Spec
import Generated.CMix
import Generated.RustMix
import Generated.CBigger
import Generated.RustBigger
import Generated.CSquareN
import Generated.RustSquareN
import Generated.CBump
import Generated.CCaller
import Generated.CNested

open Machine.RiscV RV2Lean Spec
namespace Application

theorem bounded (x : U32) : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt

theorem mix_eq (x y z : U32) :
    CMix.scalar x y z = Spec.mix x y z := by
  simp only [CMix.scalar, bounded, Spec.mix]
  unfold mask modulus
  rw [Nat.mul_comm y.val x.val, Nat.mod_add_mod]

theorem both_mix (x y z : U32) (s : State) :
    Correct CMix.image (enter CMix.image.entry x y z s) (Spec.mix x y z) ∧
    Correct RustMix.image (enter RustMix.image.entry x y z s) (Spec.mix x y z) := by
  have hr : RustMix.scalar x y z = Spec.mix x y z := mix_eq x y z
  constructor
  · rw [← mix_eq]; exact CMix.scalar_correct _ _ _ _
  · rw [← hr]; exact RustMix.scalar_correct _ _ _ _

theorem both_bigger (x y : U32) (z : Nat) (s : State) :
    Correct CBigger.image (enter CBigger.image.entry x y z s) (Spec.bigger x y) ∧
    Correct RustBigger.image (enter RustBigger.image.entry x y z s) (Spec.bigger x y) := by
  have hc : CBigger.scalar x y z = Spec.bigger x y := by
    unfold CBigger.scalar
    simp only [bounded, Spec.bigger]
    split <;> omega
  have hr : RustBigger.scalar x y z = Spec.bigger x y := by
    unfold RustBigger.scalar
    simp only [bounded, Spec.bigger]
    split <;> omega
  constructor
  · rw [← hc]; exact CBigger.scalar_correct _ _ _ _
  · rw [← hr]; exact RustBigger.scalar_correct _ _ _ _

theorem square_eq (x n : Nat) :
    repeatWord CSquareN.update x n = Spec.squareN x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [repeatWord, Spec.squareN, Nat.pow_two]; exact ih _

theorem both_square (x n : U32) (z : Nat) (s : State) :
    Correct CSquareN.image (enter CSquareN.image.entry x n z s) (Spec.squareN x n) ∧
    Correct RustSquareN.image (enter RustSquareN.image.entry x n z s) (Spec.squareN x n) := by
  have hc : CSquareN.scalar x n z = Spec.squareN x n := by
    rw [CSquareN.scalar, bounded, bounded]; exact square_eq _ _
  have hr : RustSquareN.scalar x n z = Spec.squareN x n := hc
  constructor
  · rw [← hc]; exact CSquareN.scalar_correct _ _ _ _
  · rw [← hr]; exact RustSquareN.scalar_correct _ _ _ _

end Application

namespace Application
/-- The same independent specs hold at ESP32-C3 IROM addresses. -/
theorem imc_mix (x y z : U32) (s : State) :
    C.Correct IMCCMix.image (enter IMCCMix.image.entry x y z s) (Spec.mix x y z) ∧
    C.Correct IMCRustMix.image (enter IMCRustMix.image.entry x y z s) (Spec.mix x y z) := by
  have hc : IMCCMix.scalar x y z = Spec.mix x y z := mix_eq x y z
  have hr : IMCRustMix.scalar x y z = Spec.mix x y z := mix_eq x y z
  constructor
  · rw [← hc]; exact IMCCMix.scalar_correct _ _ _ _
  · rw [← hr]; exact IMCRustMix.scalar_correct _ _ _ _

theorem imc_bigger (x y : U32) (z : Nat) (s : State) :
    C.Correct IMCCBigger.image (enter IMCCBigger.image.entry x y z s) (Spec.bigger x y) ∧
    C.Correct IMCRustBigger.image (enter IMCRustBigger.image.entry x y z s) (Spec.bigger x y) := by
  have hc : IMCCBigger.scalar x y z = Spec.bigger x y := by
    simp only [IMCCBigger.scalar, Nat.zero_add, bounded, Spec.bigger]
    split <;> omega
  have hr : IMCRustBigger.scalar x y z = Spec.bigger x y := by
    simp only [IMCRustBigger.scalar, Nat.zero_add, bounded, Spec.bigger]
    split <;> omega
  constructor
  · rw [← hc]; exact IMCCBigger.scalar_correct _ _ _ _
  · rw [← hr]; exact IMCRustBigger.scalar_correct _ _ _ _
end Application

namespace Application
theorem imc_square (x n : U32) (z : Nat) (s : State) :
    C.Correct IMCCSquareN.image (enter IMCCSquareN.image.entry x n z s) (Spec.squareN x n) ∧
    C.Correct IMCRustSquareN.image (enter IMCRustSquareN.image.entry x n z s) (Spec.squareN x n) := by
  have h (v k : Nat) : repeatWord (IMCCSquareN.update (mask z)) v k = Spec.squareN v k := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      rw [repeatWord, IMCCSquareN.update, mask_mask, Spec.squareN, Nat.pow_two]
      exact ih _
  have hc : IMCCSquareN.scalar x n z = Spec.squareN x n := by
    rw [IMCCSquareN.scalar, bounded, bounded, h]
  have hr : IMCRustSquareN.scalar x n z = Spec.squareN x n := hc
  constructor
  · rw [← hc]; exact IMCCSquareN.scalar_correct _ _ _ _
  · rw [← hr]; exact IMCRustSquareN.scalar_correct _ _ _ _
end Application
