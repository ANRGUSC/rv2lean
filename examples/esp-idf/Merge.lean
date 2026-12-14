import Lean
import IdFMerge

open RV2Lean Machine.RiscV

/-- Independent of the four concrete vectors run by the FreeRTOS task. -/
theorem merge_component_all (localWord remote scratch : Nat) (s : State) :
    C.Correct IdFMerge.image (enter IdFMerge.image.entry localWord remote scratch s)
      (max (mask localWord) (mask remote)) := by
  have eq : IdFMerge.scalar localWord remote scratch = max (mask localWord) (mask remote) := by
    simp only [IdFMerge.scalar, Nat.zero_add, mask_mask]
    split <;> omega
  rw [← eq]
  exact IdFMerge.scalar_correct _ _ _ _

open Lean in
run_meta do
  for thm in [``merge_component_all, ``IdFMerge.correspondence] do
    let axs ← collectAxioms thm
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {thm}"
    logInfo m!"{thm} uses {axs}"
