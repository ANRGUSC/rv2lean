import RV2Lean.ContractLeaf
/-!
`contract_classes` on ends of paths that mix several bytes, each of which only matters by the step of a scale it is in.

The code side computes a step without a branch, as a sum of comparisons, and packs steps by shifts and ORs. The contract
side states a step by cases and the packed word as a sum with weights. Four unknown bytes are 2^32 cases, their steps 5^4.
-/
open RV2Lean.Contract RV2Lean.Contract.Auto
set_option linter.unusedVariables false

/-- The step of a level, by cases. -/
def step (b : BitVec 8) : Nat := if b.toNat < 12 then 0 else if b.toNat < 60 then 1 else if b.toNat < 133 then 2 else if b.toNat < 201 then 3 else 4

section
variable (p q r s : BitVec 8) (x y : Nat)

-- a word packed by shifts and ORs is the sum with weights
example (hx : x = V.or (V.or
      (V.add (V.add (V.add (V.sltu 11 p.toNat) (V.sltu 59 p.toNat)) (V.sltu 132 p.toNat)) (V.sltu 200 p.toNat))
      (V.shl (V.add (V.add (V.add (V.sltu 11 q.toNat) (V.sltu 59 q.toNat)) (V.sltu 132 q.toNat)) (V.sltu 200 q.toNat)) 3))
      (V.shl (V.add (V.add (V.add (V.sltu 11 r.toNat) (V.sltu 59 r.toNat)) (V.sltu 132 r.toNat)) (V.sltu 200 r.toNat)) 6)) :
    x = step p + 8 * (step q + 8 * step r) := by
  unfold step; contract_classes

-- one byte of that word mixes two steps, and the sum that it is a byte of mixes three
example (hx : x = V.byte (V.or
      (V.shl (V.add (V.add (V.add (V.sltu 11 p.toNat) (V.sltu 59 p.toNat)) (V.sltu 132 p.toNat)) (V.sltu 200 p.toNat)) 6)
      (V.shr (V.shl (V.add (V.add (V.add (V.sltu 11 q.toNat) (V.sltu 59 q.toNat)) (V.sltu 132 q.toNat)) (V.sltu 200 q.toNat)) 8) 5)) 0) :
    x = ((step q + 8 * (step p + 8 * step r)) % 64 * 8) % 256 := by
  unfold step; contract_classes

-- a flag gathered from four bytes, as the sign bit of an OR of differences
example (hx : x = V.shr (V.or (V.or (V.sub 200 p.toNat) (V.sub 200 q.toNat)) (V.or (V.sub 200 r.toNat) (V.sub 200 s.toNat))) 31) :
    x = if step p = 4 ∨ step q = 4 ∨ step r = 4 ∨ step s = 4 then 1 else 0 := by
  unfold step; contract_classes

-- the same flag does not say that all four are at the top
example (hx : x = V.shr (V.or (V.or (V.sub 200 p.toNat) (V.sub 200 q.toNat)) (V.or (V.sub 200 r.toNat) (V.sub 200 s.toNat))) 31) : True := by
  fail_if_success
    have : x = if step p = 4 ∧ step q = 4 ∧ step r = 4 ∧ step s = 4 then 1 else 0 := by unfold step; contract_classes
  trivial

-- a fact about a byte leaves fewer steps
example (h : 60 ≤ p.toNat) (hx : x = V.or (V.shl (V.sltu 11 p.toNat) 1) (V.sltu 11 q.toNat)) :
    x = 2 + if step q = 0 then 0 else 1 := by
  unfold step; contract_classes

-- all 256 values of each byte matter: the rule says no
example (hx : x = V.add p.toNat q.toNat) : True := by
  fail_if_success
    have : x = V.add q.toNat p.toNat := by contract_classes
  trivial
end
