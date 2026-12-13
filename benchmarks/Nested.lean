import Lean
import Spec
import Probeclang_nested
import Probegcc_nested
import Proberustc_nested

namespace Probes
open Machine.RiscV RV2Lean Spec

theorem inner (x j k : Nat) :
    Probeclang_nested.inner x j k = indexedSquares x j k ∧
    Probegcc_nested.inner x j k = indexedSquares x j k ∧
    Proberustc_nested.inner x j k = indexedSquares x j k := by
  induction k generalizing x j with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    rw [Probeclang_nested.inner,Probegcc_nested.inner,Proberustc_nested.inner,indexedSquares]
    have eq : mask (mask (x*x) + j) = (x^2+j)%2^32 := by
      unfold mask modulus
      rw [Nat.pow_two,Nat.mod_add_mod]
    rw [Nat.add_comm j,eq]
    exact ih _ _

theorem outer (m x n : Nat) :
    Probeclang_nested.outer m x n = Spec.nested m x n ∧
    Probegcc_nested.outer m x n = Spec.nested m x n ∧
    Proberustc_nested.outer m x n = Spec.nested m x n := by
  induction n generalizing x with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b,c⟩ := inner x 0 m
    rw [Probeclang_nested.outer,Probegcc_nested.outer,Proberustc_nested.outer,Spec.nested,a,b,c]
    exact ih _

def Satisfies (image : Image) (x n m : U32) (s : State) :=
  Correct image (enter image.entry x n m s) (Spec.nested m x n)

theorem all_compilers (x n m : U32) (s : State) :
    Satisfies Probeclang_nested.image x n m s ∧
    Satisfies Probegcc_nested.image x n m s ∧
    Satisfies Proberustc_nested.image x n m s := by
  obtain ⟨a,b,c⟩ := outer m x n
  have bounded (v : U32) : mask v = v.val := Nat.mod_eq_of_lt v.isLt
  have clang := Probeclang_nested.scalar_correct x n m s
  have gcc := Probegcc_nested.scalar_correct x n m s
  have rust := Proberustc_nested.scalar_correct x n m s
  rw [Probeclang_nested.scalar,bounded,bounded,bounded,a] at clang
  rw [Probegcc_nested.scalar,bounded,bounded,bounded,b] at gcc
  rw [Proberustc_nested.scalar,bounded,bounded,bounded,c] at rust
  exact ⟨clang,gcc,rust⟩

open Lean in
run_meta do
  for ax in ← collectAxioms ``all_compilers do
    unless [``propext,``Quot.sound,``Classical.choice].contains ax do
      throwError "Unexpected axiom {ax} in nested loop proof"

end Probes
