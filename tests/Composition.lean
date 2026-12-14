import Lean
import Pipeline

open Machine.RiscV RV2Lean

/-- The four compiler and ISA builds must implement this same composition,
    including the repeated call to the first callee. -/
def composition (x : Nat) : Nat :=
  let square := fun a : Nat => mask (a*a)
  let a := square (mask (addImm (mask x) 3))
  let b := mask (mask (addImm a 1) * a)
  mask (addImm (square (mask (b ^^^ 7))) 9)

theorem pipeline_result (x : Nat) : Pipeline.call x = composition x := by rfl

open Lean in
run_meta do
  for root in [``pipeline_result,``Pipeline.leaf_segment,``Pipeline.leaf2_segment,
      ``Pipeline.call_in_bounds,``Pipeline.correspondence] do
    let axs ← collectAxioms root
    unless axs.all (fun ax => [``propext,``Quot.sound,``Classical.choice].contains ax) do
      throwError "Unexpected dependency {root} in {axs}"
