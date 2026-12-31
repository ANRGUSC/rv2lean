import RV2Lean.ContractLeaf
open RV2Lean.Contract
set_option maxRecDepth 100000
-- one step of a multiplicative generator modulo 2^64, as a 64-bit word against two 32-bit names; then one round later over names
theorem word (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (n1 n2 : Nat) (h1 : n1 < 4294967296)
    (e1 : n1 = V.mul (V.cat b0.toNat b1.toNat b2.toNat b3.toNat) 1284865837) (h2 : n2 < 4294967296)
    (e2 : n2 = V.add (V.mul (V.cat b4.toNat b5.toNat b6.toNat b7.toNat) 1284865837)
          (V.add (V.mul (V.cat b0.toNat b1.toNat b2.toNat b3.toNat) 1481765933)
            (V.mulhu (V.cat b0.toNat b1.toNat b2.toNat b3.toNat) 1284865837))) :
    ((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))))))) *
        6364136223846793005) % 18446744073709551616 = n1 + 4294967296 * n2 := by
  set_option trace.RV2Lean.floor true in
  contract_floor
  done
theorem next (m1 m2 n1 n2 : Nat) (g1 : m1 < 4294967296) (g2 : m2 < 4294967296) (h1 : n1 < 4294967296)
    (e1 : n1 = V.mul m1 1284865837) (h2 : n2 < 4294967296)
    (e2 : n2 = V.add (V.mul m2 1284865837) (V.add (V.mul m1 1481765933) (V.mulhu m1 1284865837))) :
    ((m1 + 4294967296 * m2) * 6364136223846793005) % 18446744073709551616 = n1 + 4294967296 * n2 := by
  set_option trace.RV2Lean.floor true in
  contract_floor
  done
