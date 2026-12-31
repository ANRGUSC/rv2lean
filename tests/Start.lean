import RV2Lean.ContractStart
/-! The class of a theorem, by the kernel, on small targets: `(base, loaded)` for each data segment. -/
open RV2Lean.Contract
def small (ds : List (Nat × Bool)) : Target := ⟨⟨0, 0, 0⟩, 0, ds.map fun (b, l) => ⟨⟨b, 4, 0⟩, l, true⟩, ⟨[], none⟩, 0⟩
example : classOf [] (small [(16, true)]) = .unconditional := by decide +kernel                      -- constants only
example : classOf [16] (small []) = .unconditional := by decide +kernel
example : classOf [16] (small [(16, false), (32, true)]) = .unconditional := by decide +kernel
example : classOf [16] (small [(16, true)]) = .startData := by decide +kernel
example : classOf [16, 32] (small [(32, true), (48, true), (16, true)]) = .startData := by decide +kernel
example : classOf [16, 32] (small [(16, true)]) = .conditional := by decide +kernel                 -- one of two, the other not listed
example : classOf [16, 32] (small [(16, true), (32, false)]) = .conditional := by decide +kernel   -- one of two, the other listed
example (T : Target) (c : CC2Lean.Contract) (h : Meets (T.free [16]) c) : Meets T c := h.startData
example (T : Target) : classOf [16] T ≠ .conditional := classOf_one
