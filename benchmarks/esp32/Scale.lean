import Lean
import Esp32_gcc_dsps_mulc_s16_ansi
import Esp32_clang_dsps_mulc_s16_ansi

open Machine.RiscV RV2Lean RV2Lean.Stride
namespace Espressif.Scale

/-- Fixed-point multiplication, arithmetic right shift by 15. The store
    truncates to the low 16 bits. -/
def sample (factor x : Nat) :=
  let a := mask (unsigned (sext 16 x))
  let v := mask (a * factor)
  mask (unsigned (signed32 v / 2^15))

def layout (x z dx dz : Nat) : Pair :=
  ⟨mask x, mask z, mask (mask dx * 2), mask (mask dz * 2)⟩

theorem narrow (v : Nat) :
    let a := mask (unsigned (signed32 (mask v) / 2^15))
    let b := mask (mask v / 2^15)
    a % 256 = b % 256 ∧ a / 256 % 256 = b / 256 % 256 := by
  simp [mask,modulus,unsigned,signed32,sext]
  split <;> omega

theorem stored (factor : Nat) (ram : List Byte) (p x : Nat) :
    put ram p 2 (Esp32_clang_dsps_mulc_s16_ansi.element factor x) =
      put ram p 2 (sample factor x) := by
  let v := mask (unsigned (sext 16 x)) * factor
  have low : (sample factor x) % 256 =
      (Esp32_clang_dsps_mulc_s16_ansi.element factor x) % 256 := (narrow v).1
  have high : (sample factor x) / 256 % 256 =
      (Esp32_clang_dsps_mulc_s16_ansi.element factor x) / 256 % 256 := (narrow v).2
  simp only [put, show List.range 2 = [0,1] from rfl, List.foldl_cons, List.foldl_nil,
    Nat.pow_zero, Nat.pow_one, Nat.div_one, low, high]

def Implements (rom : C.Image) : Prop :=
  ∀ (x z count factor dx dz : Nat) (s : State),
    mask x ≠ 0 → mask z ≠ 0 → 0 < count → count < 2^31 →
    Pair.Safe s.memory.length 2 (layout x z dx dz) count →
    let expected := mapWalk 2 (sample (mask factor)) (layout x z dx dz)
      ⟨s.memory,s.events⟩ count
    ∃ log, Total (C.machine rom) (enter8 rom.entry x z count factor dx dz 0 0 s)
      0 expected.ram log

/-- Same final memory for both compilers, even with overlapping slices.
    GCC emits SRAI. Clang emits SRLI. The full store events can differ. -/
theorem both :
    Implements Esp32_gcc_dsps_mulc_s16_ansi.image ∧
    Implements Esp32_clang_dsps_mulc_s16_ansi.image := by
  constructor
  · intro x z n f dx dz s nx nz pos small safe
    exact ⟨_, Esp32_gcc_dsps_mulc_s16_ansi.array_correct x z n f dx dz s nx nz pos small safe⟩
  · intro x z n f dx dz s nx nz pos small safe
    dsimp only
    rw [← map_agreement _ _ (stored (mask f)) _ _ s.events]
    exact ⟨_, Esp32_clang_dsps_mulc_s16_ansi.array_correct x z n f dx dz s nx nz pos small safe⟩

open Lean in
run_meta do
  for root in [``both,``Esp32_clang_dsps_mulc_s16_ansi.correspondence,
               ``Esp32_gcc_dsps_mulc_s16_ansi.correspondence] do
    let axs ← collectAxioms root
    unless axs.all (fun ax => [``propext,``Quot.sound,``Classical.choice].contains ax) do
      throwError "Unexpected dependency {root} uses {axs}"
    logInfo m!"{root} uses {axs}"

end Espressif.Scale
