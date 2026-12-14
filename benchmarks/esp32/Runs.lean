import Lean
import Esp32_gcc_dspm_mult_mxn_1xm_int8_ansi
import Esp32_clang_dspm_mult_mxn_1xm_int8_ansi
import Esp32_gcc_dsps_dotprod_s16_ansi
import Esp32_clang_dsps_dotprod_s16_ansi
import Esp32_gcc_dspm_mult_s16_ansi
import Esp32_clang_dspm_mult_s16_ansi
import Esp32_gcc_dspi_dotprod_u8_ansi
import Esp32_clang_dspi_dotprod_u8_ansi

open RV2Lean Machine.RiscV
namespace Espressif.Runs
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

/-- Check the status, callee-saved registers and output slice on the
    same inputs as smoke.c. Use nonzero sentinels in the saved registers. -/
def check (f : Flow.Fn) (v : Flow.Values) (ptr : Nat) (want : List Byte) : Bool :=
  match f v with
  | none => false
  | some (w,b) => !b && w.get 10 == 0 && (w.ram.drop ptr).take want.length == want &&
      frame (w.atPC 0) == frame (v.atPC 0)

theorem checked_return {f : Flow.Fn} {v : Flow.Values} {ptr : Nat} {want : List Byte}
    {tick : Action} {pc : Nat} (cert : Flow.Sound tick pc 0 0 f)
    (h : check f v ptr want = true) :
    ∃ m log, Total tick (v.atPC pc) 0 m log ∧ (m.drop ptr).take want.length = want := by
  unfold check at h
  cases run : f v with
  | none => simp [run] at h
  | some pair =>
    obtain ⟨w,b⟩ := pair
    simp only [run,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at h
    obtain ⟨⟨⟨rfl,zero⟩,res⟩,fr⟩ := h
    refine ⟨w.ram,w.log,?_,res⟩
    have returned := cert.total run fr
    rw [zero] at returned
    exact returned

def matrix : Flow.Values where
  regs := fun r => match r.val with
    | 1 => 0 | 2 => 176
    | 10 => 1 | 11 => 7 | 12 => 12 | 13 => 2 | 14 => 3
    | _ => 123
  ram := [0, 2, 4, 254, 6, 8, 252, 3, 2, 4] ++ List.replicate 166 0
  log := []

theorem gcc_matrix :
    ∃ m log, Total (C.machine Esp32_gcc_dspm_mult_mxn_1xm_int8_ansi.image)
      (matrix.atPC Esp32_gcc_dspm_mult_mxn_1xm_int8_ansi.image.entry) 0 m log ∧
      (m.drop 12).take 8 = [6, 0, 0, 0, 18, 0, 0, 0] :=
  checked_return (ptr := 12) (want := [6, 0, 0, 0, 18, 0, 0, 0])
    Esp32_gcc_dspm_mult_mxn_1xm_int8_ansi.structured_sound (by decide +kernel)

theorem clang_matrix :
    ∃ m log, Total (C.machine Esp32_clang_dspm_mult_mxn_1xm_int8_ansi.image)
      (matrix.atPC Esp32_clang_dspm_mult_mxn_1xm_int8_ansi.image.entry) 0 m log ∧
      (m.drop 12).take 8 = [6, 0, 0, 0, 18, 0, 0, 0] :=
  checked_return (ptr := 12) (want := [6, 0, 0, 0, 18, 0, 0, 0])
    Esp32_clang_dspm_mult_mxn_1xm_int8_ansi.structured_sound (by decide +kernel)

def wide : Flow.Values where
  regs := fun r => match r.val with
    | 1 => 0 | 2 => 176
    | 10 => 2 | 11 => 10 | 12 => 18 | 13 => 4 | 14 => 15
    | _ => 123
  ram := [0, 0, 2, 0, 4, 0, 6, 0, 8, 0, 1, 0, 2, 0, 3, 0, 4, 0] ++ List.replicate 158 0
  log := []

theorem gcc_wide :
    ∃ m log, Total (C.machine Esp32_gcc_dsps_dotprod_s16_ansi.image)
      (wide.atPC Esp32_gcc_dsps_dotprod_s16_ansi.image.entry) 0 m log ∧
      (m.drop 18).take 2 = [60, 0] :=
  checked_return (ptr := 18) (want := [60, 0])
    Esp32_gcc_dsps_dotprod_s16_ansi.structured_sound (by decide +kernel)

theorem clang_wide :
    ∃ m log, Total (C.machine Esp32_clang_dsps_dotprod_s16_ansi.image)
      (wide.atPC Esp32_clang_dsps_dotprod_s16_ansi.image.entry) 0 m log ∧
      (m.drop 18).take 2 = [60, 0] :=
  checked_return (ptr := 18) (want := [60, 0])
    Esp32_clang_dsps_dotprod_s16_ansi.structured_sound (by decide +kernel)

def product : Flow.Values where
  regs := fun r => match r.val with
    | 1 => 0 | 2 => 176
    | 10 => 2 | 11 => 10 | 12 => 18 | 13 => 2 | 14 => 2 | 15 => 2 | 16 => 15
    | _ => 123
  ram := [0, 0, 2, 0, 4, 0, 6, 0, 8, 0, 1, 0, 2, 0, 3, 0, 4, 0] ++ List.replicate 158 0
  log := []

theorem gcc_product :
    ∃ m log, Total (C.machine Esp32_gcc_dspm_mult_s16_ansi.image)
      (product.atPC Esp32_gcc_dspm_mult_s16_ansi.image.entry) 0 m log ∧
      (m.drop 18).take 8 = [14, 0, 20, 0, 30, 0, 44, 0] :=
  checked_return (ptr := 18) (want := [14, 0, 20, 0, 30, 0, 44, 0])
    Esp32_gcc_dspm_mult_s16_ansi.structured_sound (by decide +kernel)

theorem clang_product :
    ∃ m log, Total (C.machine Esp32_clang_dspm_mult_s16_ansi.image)
      (product.atPC Esp32_clang_dspm_mult_s16_ansi.image.entry) 0 m log ∧
      (m.drop 18).take 8 = [14, 0, 20, 0, 30, 0, 44, 0] :=
  checked_return (ptr := 18) (want := [14, 0, 20, 0, 30, 0, 44, 0])
    Esp32_clang_dspm_mult_s16_ansi.structured_sound (by decide +kernel)

def image2d : Flow.Values where
  regs := fun r => match r.val with
    | 1 => 0 | 2 => 176
    | 10 => 4 | 11 => 32 | 12 => 68 | 13 => 2 | 14 => 2 | 15 => 1
    | _ => 123
  ram := [0, 0, 0, 0, 60, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 64, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 5, 7, 1, 1, 1, 1, 1] ++ List.replicate 108 0
  log := []

theorem gcc_image2d :
    ∃ m log, Total (C.machine Esp32_gcc_dspi_dotprod_u8_ansi.image)
      (image2d.atPC Esp32_gcc_dspi_dotprod_u8_ansi.image.entry) 0 m log ∧
      (m.drop 68).take 1 = [8] :=
  checked_return (ptr := 68) (want := [8])
    Esp32_gcc_dspi_dotprod_u8_ansi.structured_sound (by decide +kernel)

theorem clang_image2d :
    ∃ m log, Total (C.machine Esp32_clang_dspi_dotprod_u8_ansi.image)
      (image2d.atPC Esp32_clang_dspi_dotprod_u8_ansi.image.entry) 0 m log ∧
      (m.drop 68).take 1 = [8] :=
  checked_return (ptr := 68) (want := [8])
    Esp32_clang_dspi_dotprod_u8_ansi.structured_sound (by decide +kernel)

open Lean in
run_meta do
  for name in [``gcc_matrix, ``clang_matrix, ``gcc_wide, ``clang_wide, ``gcc_product, ``clang_product, ``gcc_image2d, ``clang_image2d] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {name}"
end Espressif.Runs
