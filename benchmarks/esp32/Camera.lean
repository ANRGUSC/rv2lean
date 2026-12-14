import Lean
import Esp32_gcc_yuv2rgb
import Esp32_clang_yuv2rgb

namespace Espressif.Camera
open Machine.RiscV RV2Lean Flow

/-- The original ABI has three byte inputs followed by three output pointers.
    Return to zero. Leave all unrelated registers unconstrained. -/
def sample (rest : Reg → Nat) (y u v r g b : Nat) (i : Reg) :=
  if i = 10 then y else if i = 11 then u else if i = 12 then v else
  if i = 13 then r else if i = 14 then g else if i = 15 then b else if i = 1 then 0 else rest i

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

theorem gcc_domain (rest : Reg → Nat) (y u v : Byte) (r g b size : Nat)
    (ram : 0x3c010a1c ≤ size) (hr : Stride.Fits size 1 r)
    (hg : Stride.Fits size 1 g) (hb : Stride.Fits size 1 b) :
    Esp32_gcc_yuv2rgb.entryConditions (sample rest y.val u.val v.val r g b) size := by
  unfold Stride.Fits modulus at hr hg hb
  rv_domain_bounds sample

theorem clang_domain (rest : Reg → Nat) (y u v : Byte) (r g b size : Nat)
    (ram : 0x3c010a1a ≤ size) (hr : Stride.Fits size 1 r)
    (hg : Stride.Fits size 1 g) (hb : Stride.Fits size 1 b) :
    Esp32_clang_yuv2rgb.entryConditions (sample rest y.val u.val v.val r g b) size := by
  unfold Stride.Fits modulus at hr hg hb
  rv_domain_bounds sample

def BothTotal (s : Values) : Prop :=
  ∃ (hg : Esp32_gcc_yuv2rgb.entryConditions s.regs s.ram.length)
    (hc : Esp32_clang_yuv2rgb.entryConditions s.regs s.ram.length),
    let gw := Esp32_gcc_yuv2rgb.transform s hg
    let cw := Esp32_clang_yuv2rgb.transform s hc
    Total (C.machine Esp32_gcc_yuv2rgb.image) (s.atPC Esp32_gcc_yuv2rgb.image.entry)
      (gw.get 10) gw.ram gw.log ∧
    Total (C.machine Esp32_clang_yuv2rgb.image) (s.atPC Esp32_clang_yuv2rgb.image.entry)
      (cw.get 10) cw.ram cw.log

theorem of_conditions (s : Values)
    (hg : Esp32_gcc_yuv2rgb.entryConditions s.regs s.ram.length)
    (hc : Esp32_clang_yuv2rgb.entryConditions s.regs s.ram.length) :
    BothTotal s :=
  ⟨hg, hc, Esp32_gcc_yuv2rgb.transform_correct s hg, Esp32_clang_yuv2rgb.transform_correct s hc⟩

/-- Each compiler returns according to its own certified transformer on
    every pixel. No table contents or separation of outputs are needed for
    this termination and ABI frame claim. -/
theorem both_binaries (rest : Reg → Nat) (y u v : Byte) (r g b : Nat)
    (mem : List Byte) (log : List Event) (ram : 0x3c010a1c ≤ mem.length)
    (hr : Stride.Fits mem.length 1 r) (hg : Stride.Fits mem.length 1 g)
    (hb : Stride.Fits mem.length 1 b) :
    BothTotal ⟨sample rest y.val u.val v.val r g b, mem, log⟩ :=
  of_conditions _ (gcc_domain rest y u v r g b _ ram hr hg hb)
    (clang_domain rest y u v r g b mem.length (by omega) hr hg hb)

open Lean in
run_meta do
  for ax in ← collectAxioms ``both_binaries do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected dependency {ax} in the camera proof"

end Espressif.Camera
