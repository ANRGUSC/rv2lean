import RV2Lean.Total
open Machine.RiscV RV2Lean

/-! The return sentinel is PC 0. A tail call through a zero pointer reaches
    the same PC, so `Correct` also holds for a program that never executes
    `ret`. On a target that does not map address 0 this program crashes. -/
namespace NullReturn

/-- One instruction, `jr t1`. -/
def image : Image := ⟨0x20000, 0x20000, [(0x67, 0x00, 0x03, 0x00)]⟩

theorem decoded : decode (word (0x67, 0x00, 0x03, 0x00)) = some (.jalr 0 6 0) := by
  decide +kernel

def start : State := enter 0x20000 1 2 3 ⟨0, fun _ => 0, [], [], false, none⟩

theorem counted_as_correct : Correct image start 1 :=
  spec_of_observe (n := 1) (by decide +kernel)

end NullReturn
