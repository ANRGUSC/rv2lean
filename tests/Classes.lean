import RV2Lean.ContractLeaf
/-!
`contract_classes` on ends of paths that mix several bytes, each of which only matters by the grade it gets on a scale.

The code side computes a grade without a branch, as a sum of comparisons, and packs grades by shifts and ORs. The contract
side states a grade by cases and the packed word as a sum with weights. Four unknown bytes are 2^32 cases, their grades 5^4.
-/
open RV2Lean.Contract RV2Lean.Contract.Auto
set_option linter.unusedVariables false

/-- The grade of a level, by cases. -/
def grade (b : BitVec 8) : Nat := if b.toNat < 12 then 0 else if b.toNat < 60 then 1 else if b.toNat < 133 then 2 else if b.toNat < 201 then 3 else 4

section
variable (p q r s : BitVec 8) (x y : Nat)

-- a word packed by shifts and ORs is the sum with weights
example (hx : x = V.or (V.or
      (V.add (V.add (V.add (V.sltu 11 p.toNat) (V.sltu 59 p.toNat)) (V.sltu 132 p.toNat)) (V.sltu 200 p.toNat))
      (V.shl (V.add (V.add (V.add (V.sltu 11 q.toNat) (V.sltu 59 q.toNat)) (V.sltu 132 q.toNat)) (V.sltu 200 q.toNat)) 3))
      (V.shl (V.add (V.add (V.add (V.sltu 11 r.toNat) (V.sltu 59 r.toNat)) (V.sltu 132 r.toNat)) (V.sltu 200 r.toNat)) 6)) :
    x = grade p + 8 * (grade q + 8 * grade r) := by
  unfold grade; contract_classes

-- one byte of that word mixes two grades, and the sum that it is a byte of mixes three
example (hx : x = V.byte (V.or
      (V.shl (V.add (V.add (V.add (V.sltu 11 p.toNat) (V.sltu 59 p.toNat)) (V.sltu 132 p.toNat)) (V.sltu 200 p.toNat)) 6)
      (V.shr (V.shl (V.add (V.add (V.add (V.sltu 11 q.toNat) (V.sltu 59 q.toNat)) (V.sltu 132 q.toNat)) (V.sltu 200 q.toNat)) 8) 5)) 0) :
    x = ((grade q + 8 * (grade p + 8 * grade r)) % 64 * 8) % 256 := by
  unfold grade; contract_classes

-- a flag gathered from four bytes, as the sign bit of an OR of differences
example (hx : x = V.shr (V.or (V.or (V.sub 200 p.toNat) (V.sub 200 q.toNat)) (V.or (V.sub 200 r.toNat) (V.sub 200 s.toNat))) 31) :
    x = if grade p = 4 ∨ grade q = 4 ∨ grade r = 4 ∨ grade s = 4 then 1 else 0 := by
  unfold grade; contract_classes

-- the same flag does not say that all four are at the top
example (hx : x = V.shr (V.or (V.or (V.sub 200 p.toNat) (V.sub 200 q.toNat)) (V.or (V.sub 200 r.toNat) (V.sub 200 s.toNat))) 31) : True := by
  fail_if_success
    have : x = if grade p = 4 ∧ grade q = 4 ∧ grade r = 4 ∧ grade s = 4 then 1 else 0 := by unfold grade; contract_classes
  trivial

-- a fact about a byte leaves fewer grades
example (h : 60 ≤ p.toNat) (hx : x = V.or (V.shl (V.sltu 11 p.toNat) 1) (V.sltu 11 q.toNat)) :
    x = 2 + if grade q = 0 then 0 else 1 := by
  unfold grade; contract_classes

-- all 256 values of each byte matter: the rule says no
example (hx : x = V.add p.toNat q.toNat) : True := by
  fail_if_success
    have : x = V.add q.toNat p.toNat := by contract_classes
  trivial

-- the same packing, compared as bytes of the output
example (hx : x = V.byte (V.or (V.sltu 59 p.toNat) (V.shl (V.sltu 132 q.toNat) 2)) 0) :
    x = (BitVec.ofNat 8 ((if p.toNat < 60 then 0 else 1) + 4 * ((if q.toNat < 133 then 0 else 1) + 64 * r.toNat))).toNat := by
  contract_classes

-- values that code without branches selects by a mask, at the end of a leaf as a whole
example (hx : x = V.or (V.and (V.shr p.toNat 5) (V.sra (V.sub p.toNat 100) 31))
      (V.shl (V.and (V.shr q.toNat 5) (V.sra (V.sub q.toNat 100) 31)) 4)) :
    x = (if p.toNat < 100 then p.toNat / 32 else 0) + 16 * (if q.toNat < 100 then q.toNat / 32 else 0) := by
  contract_end
end
