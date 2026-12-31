import RV2Lean.ContractLeaf
open RV2Lean.Contract RV2Lean.Contract.Auto
section
variable (p q r : BitVec 8) (x : Nat)
-- 1 overlap with carries is not an OR
example (hx : x = V.add (V.shr p.toNat 3) (V.shl (V.shr q.toNat 5) 4)) : True := by
  fail_if_success have : x = (p.toNat / 8 ||| (q.toNat / 32 * 16)) := by contract_classes
  fail_if_success have : x = (p.toNat / 8 ||| (q.toNat / 32 * 16)) := by contract_end
  trivial
-- 2 wrong at one value of one byte
example (hx : x = V.or (V.shr p.toNat 7) (V.shl (V.sltu 76 r.toNat) 6)) : True := by
  fail_if_success have : x = (if p.toNat < 128 then 0 else 1) + (if 78 ≤ r.toNat then 64 else 0) := by contract_classes
  fail_if_success have : x = (if p.toNat < 128 then 0 else 1) + (if 78 ≤ r.toNat then 64 else 0) := by contract_end
  trivial
example (hx : x = V.or (V.shr p.toNat 7) (V.shl (V.sltu 76 r.toNat) 6)) : x = (if p.toNat < 128 then 0 else 1) + (if 77 ≤ r.toNat then 64 else 0) := by contract_classes
-- 3 the relation between two bytes must be a hypothesis to be used
example : True := by
  fail_if_success have : p.toNat / 64 ≤ q.toNat / 64 := by contract_classes
  trivial
-- 4 a word parameter: refused at once
example (w : Nat) (hw : w < 256) (hx : x = V.or (V.shr p.toNat 7) (V.shl (V.shr q.toNat 7) 1)) : True := by
  fail_if_success have : x + w = p.toNat / 128 + 2 * (q.toNat / 128) + w := by contract_classes
  trivial
end
theorem T (p q : BitVec 8) (x : Nat) (hx : x = V.byte (V.or (V.shl (V.shr p.toNat 6) 6) (V.shr q.toNat 5)) 0) : x = p.toNat / 64 * 64 + q.toNat / 32 := by contract_classes
#print axioms T
-- what the docs call out of scope, with few values: does it close?
example (p q : BitVec 8) (x : Nat) (hx : x = V.add (V.shr p.toNat 3) (V.shl (V.shr q.toNat 5) 4)) : x = p.toNat / 8 + q.toNat / 32 * 16 := by contract_classes
example (p q : BitVec 8) : p.toNat / 64 * (q.toNat / 64) ≤ 9 := by contract_classes
-- the whole goal list goes on together: a true goal beside a false one must not make the false one pass, and its error must show
example (p q : BitVec 8) : True := by
  fail_if_success
    have : V.shr p.toNat 7 + 2 * V.shr q.toNat 7 = p.toNat / 128 + 2 * (q.toNat / 128) ∧ p.toNat ≤ q.toNat := by (apply And.intro); contract_end
  trivial
-- a product that mixes two bytes is not for classes
example (p q : BitVec 8) (x : Nat) (hx : x = V.mul p.toNat q.toNat) : True := by
  fail_if_success have : x ≤ 65024 := by contract_classes
  trivial
#print axioms T
