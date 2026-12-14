import Lean
import Shared

open Machine.RiscV RV2Lean

/-- Both the argument and the first square stay live across later calls. -/
def expected (x : Nat) : Nat :=
  let square := fun a : Nat => mask (a*a)
  let a := mask x
  let y := square a
  let z := mask (mask (y+1) * y)
  mask (square (mask (z ^^^ a)) + y + a)

attribute [local simp] RV2Lean.add_zero RV2Lean.add_one RV2Lean.mask_mask Nat.xor_comm

private theorem bits_mask (x : Nat) : BitVec.ofNat 32 (mask x) = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp [mask,modulus]

private theorem by_bits {x y : Nat} (h : BitVec.ofNat 32 x = BitVec.ofNat 32 y) :
    mask x = mask y := congrArg BitVec.toNat h

theorem shared_result (x : Nat) : Shared.call x = expected x := by
  simp [Shared.call, Shared.leaf, Shared.leaf2, expected]
  apply by_bits
  simp only [BitVec.ofNat_add, bits_mask]
  all_goals ac_rfl

open Lean in
run_meta do
  for root in [``shared_result, ``Shared.call_in_bounds, ``Shared.correspondence] do
    let axs ← collectAxioms root
    unless axs.all (fun ax => [``propext,``Quot.sound,``Classical.choice].contains ax) do
      throwError "Unexpected dependency {root} in {axs}"
