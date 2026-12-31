import RV2Lean.ContractStart
/-! The class of a theorem, by the kernel, on small targets: `(base, size, loaded)` for each part of the file. -/
open RV2Lean.Contract
def small (ds : List (Nat × Nat × Bool)) : Target := ⟨⟨0, 0, 0⟩, 0, ds.map fun (b, n, l) => ⟨⟨b, n, 0⟩, l, true⟩, ⟨[], none⟩, 0⟩
-- one writable segment from 16 to 48 with two sections and 4 bytes between them; constants from 64 on
def W := [(16, 32)]
def S := [(16, 4), (24, 24)]
example : classOf [] [] (small [(16, 4, true)]) = .unconditional := by decide +kernel
example : classOf W S (small []) = .unconditional := by decide +kernel
example : classOf W S (small [(16, 32, false), (64, 8, true)]) = .unconditional := by decide +kernel
example : classOf W S (small [(16, 4, true), (24, 24, true), (64, 8, true)]) = .startData := by decide +kernel
example : classOf W S (small [(24, 24, true), (16, 4, true)]) = .startData := by decide +kernel
example : classOf W S (small [(16, 4, true)]) = .conditional := by decide +kernel                      -- one section of two, the other not listed
example : classOf W S (small [(16, 4, true), (24, 24, false)]) = .conditional := by decide +kernel    -- the other one listed only
example : classOf W S (small [(16, 32, true)]) = .conditional := by decide +kernel                     -- the segment, with the padding
example : classOf W S (small [(16, 3, true), (24, 24, true)]) = .conditional := by decide +kernel     -- a part of a section
example : classOf W S (small [(20, 4, true)]) = .conditional := by decide +kernel                      -- the padding alone
example : classOf W [] (small [(16, 32, true)]) = .conditional := by decide +kernel                    -- a file whose sections don't say it
example (T : Target) (c : CC2Lean.Contract) (h : Meets (T.free (W ++ S)) c) : Meets T c := h.startData
