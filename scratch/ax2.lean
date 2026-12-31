import RV2Lean.ContractStart
open RV2Lean.Contract
def big : Target := ⟨⟨0, 0, 0⟩, 0, [⟨⟨16, 8, (0x5 ||| 0x7 <<< 32)⟩, true, false⟩], ⟨[], none⟩, 0⟩
theorem k : classOf [] big = .unconditional := by decide +kernel
#print axioms big
#print axioms k
