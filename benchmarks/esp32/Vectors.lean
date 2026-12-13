import Lean
import Esp32_gcc_dsps_add_s8_ansi
import Esp32_clang_dsps_add_s8_ansi
import Esp32_gcc_dsps_add_s16_ansi
import Esp32_clang_dsps_add_s16_ansi
import Esp32_gcc_dsps_sub_s8_ansi
import Esp32_clang_dsps_sub_s8_ansi
import Esp32_gcc_dsps_sub_s16_ansi
import Esp32_clang_dsps_sub_s16_ansi
import Esp32_gcc_dsps_mul_s8_ansi
import Esp32_clang_dsps_mul_s8_ansi
import Esp32_gcc_dsps_mul_s16_ansi
import Esp32_clang_dsps_mul_s16_ansi

open Machine.RiscV RV2Lean RV2Lean.Stride
namespace Espressif.Vector

/-- Machine-level fixed-point arithmetic. Sign extend each input first,
    wrap the binary operation and shift right arithmetically. -/
def sample (bits : Nat) (op : Nat → Nat → Nat) (shift x y : Nat) :=
  let left := mask (unsigned (sext bits x))
  let right := mask (unsigned (sext bits y))
  let combined := mask (op left right)
  mask (unsigned (signed32 combined / 2^(shift % 32)))

def difference (x y : Nat) := modulus + x - y

def layout (width x y z dx dy dz : Nat) : Cursor :=
  let bytes := fun d => if width = 1 then mask d else mask (mask d * 2)
  ⟨mask x, mask y, mask z, bytes dx, bytes dy, bytes dz⟩

/-- For each allowed input, both compilers must satisfy the very same
    specification, down to the order, address and value of memory accesses. -/
def Implements (rom : C.Image) (width : Nat) (op : Nat → Nat → Nat) : Prop :=
  ∀ (x y z count dx dy dz shift : Nat) (s : State),
    mask x ≠ 0 → mask y ≠ 0 → mask z ≠ 0 → 0 < count → count < 2^31 →
    Safe s.memory.length width (layout width x y z dx dy dz) count →
    let result := walk width (sample (8*width) op (mask shift))
      (layout width x y z dx dy dz) ⟨s.memory, s.events⟩ count
    Total (C.machine rom) (enter8 rom.entry x y z count dx dy dz shift s)
      0 result.ram result.log

theorem add8 :
    Implements Esp32_gcc_dsps_add_s8_ansi.image 1 Nat.add ∧
    Implements Esp32_clang_dsps_add_s8_ansi.image 1 Nat.add := by
  constructor
  · exact Esp32_gcc_dsps_add_s8_ansi.array_correct
  · exact Esp32_clang_dsps_add_s8_ansi.array_correct

theorem add16 :
    Implements Esp32_gcc_dsps_add_s16_ansi.image 2 Nat.add ∧
    Implements Esp32_clang_dsps_add_s16_ansi.image 2 Nat.add := by
  constructor
  · exact Esp32_gcc_dsps_add_s16_ansi.array_correct
  · have order : Esp32_clang_dsps_add_s16_ansi.element = sample 16 Nat.add := by
      funext shift x y
      unfold Esp32_clang_dsps_add_s16_ansi.element sample
      dsimp only
      rw [Nat.add_comm (mask (unsigned (sext 16 y)))]
      rfl
    intro x y z count dx dy dz shift s nx ny nz pos small safe
    have proof := Esp32_clang_dsps_add_s16_ansi.array_correct
      x y z count dx dy dz shift s nx ny nz pos small safe
    unfold Esp32_clang_dsps_add_s16_ansi.array at proof
    rw [order] at proof
    exact proof

theorem sub8 :
    Implements Esp32_gcc_dsps_sub_s8_ansi.image 1 difference ∧
    Implements Esp32_clang_dsps_sub_s8_ansi.image 1 difference := by
  constructor
  · exact Esp32_gcc_dsps_sub_s8_ansi.array_correct
  · exact Esp32_clang_dsps_sub_s8_ansi.array_correct

theorem sub16 :
    Implements Esp32_gcc_dsps_sub_s16_ansi.image 2 difference ∧
    Implements Esp32_clang_dsps_sub_s16_ansi.image 2 difference := by
  constructor
  · exact Esp32_gcc_dsps_sub_s16_ansi.array_correct
  · exact Esp32_clang_dsps_sub_s16_ansi.array_correct

theorem mul8 :
    Implements Esp32_gcc_dsps_mul_s8_ansi.image 1 Nat.mul ∧
    Implements Esp32_clang_dsps_mul_s8_ansi.image 1 Nat.mul := by
  constructor
  · exact Esp32_gcc_dsps_mul_s8_ansi.array_correct
  · have order : Esp32_clang_dsps_mul_s8_ansi.element = sample 8 Nat.mul := by
      funext shift x y
      unfold Esp32_clang_dsps_mul_s8_ansi.element sample
      dsimp only
      rw [Nat.mul_comm (mask (unsigned (sext 8 y)))]
      rfl
    intro x y z count dx dy dz shift s nx ny nz pos small safe
    have proof := Esp32_clang_dsps_mul_s8_ansi.array_correct
      x y z count dx dy dz shift s nx ny nz pos small safe
    unfold Esp32_clang_dsps_mul_s8_ansi.array at proof
    rw [order] at proof
    exact proof

theorem mul16 :
    Implements Esp32_gcc_dsps_mul_s16_ansi.image 2 Nat.mul ∧
    Implements Esp32_clang_dsps_mul_s16_ansi.image 2 Nat.mul := by
  constructor
  · exact Esp32_gcc_dsps_mul_s16_ansi.array_correct
  · have order : Esp32_clang_dsps_mul_s16_ansi.element = sample 16 Nat.mul := by
      funext shift x y
      unfold Esp32_clang_dsps_mul_s16_ansi.element sample
      dsimp only
      rw [Nat.mul_comm (mask (unsigned (sext 16 y)))]
      rfl
    intro x y z count dx dy dz shift s nx ny nz pos small safe
    have proof := Esp32_clang_dsps_mul_s16_ansi.array_correct
      x y z count dx dy dz shift s nx ny nz pos small safe
    unfold Esp32_clang_dsps_mul_s16_ansi.array at proof
    rw [order] at proof
    exact proof


/-- In-place overlap matters. Writing the first sum overwrites the second
    iteration's left input. The second result is (2+3)+3, not 7+3. -/
example :
    (walk 1 (sample 8 Nat.add 0) ⟨1, 3, 2, 1, 0, 1⟩ ⟨[0,2,7,3], []⟩ 2).ram =
      [0,2,5,8] := by decide +kernel

open Lean in
run_meta do
  for thm in [``add8, ``add16, ``sub8, ``sub16, ``mul8, ``mul16] do
    for ax in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {thm}"

end Espressif.Vector
