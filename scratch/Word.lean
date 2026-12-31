import RV2Lean.ContractLeaf
open RV2Lean.Contract
set_option maxRecDepth 100000
-- the match that the leaf of the own example found by value: one step of the generator, as a 64-bit word, against two names
theorem word (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (n1 n2 : Nat) (h1 : n1 < 4294967296)
    (e1 : n1 = V.add (V.mul (V.cat b0.toNat b1.toNat b2.toNat b3.toNat) 1284865837) 4150755663) (h2 : n2 < 4294967296)
    (e2 : n2 = V.add (V.add (V.add (V.mul (V.cat b4.toNat b5.toNat b6.toNat b7.toNat) 1284865837)
          (V.add (V.mul (V.cat b0.toNat b1.toNat b2.toNat b3.toNat) 1481765933)
            (V.mulhu (V.cat b0.toNat b1.toNat b2.toNat b3.toNat) 1284865837)))
        (V.sltu (V.add (V.mul (V.cat b0.toNat b1.toNat b2.toNat b3.toNat) 1284865837) 4150755663)
          (V.mul (V.cat b0.toNat b1.toNat b2.toNat b3.toNat) 1284865837))) 335903614) :
    ((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))))))) *
        6364136223846793005 + 1442695040888963407) % 18446744073709551616 = n1 + 4294967296 * n2 := by
  set_option trace.RV2Lean.floor true in
  contract_floor
  done
-- the same word, byte 5: the form that the leaf of one round has today
theorem byte5 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (n1 n2 : Nat) (h1 : n1 < 4294967296)
    (e1 : n1 = V.add (V.mul (V.cat b0.toNat b1.toNat b2.toNat b3.toNat) 1284865837) 4150755663) (h2 : n2 < 4294967296)
    (e2 : n2 = V.add (V.add (V.add (V.mul (V.cat b4.toNat b5.toNat b6.toNat b7.toNat) 1284865837)
          (V.add (V.mul (V.cat b0.toNat b1.toNat b2.toNat b3.toNat) 1481765933)
            (V.mulhu (V.cat b0.toNat b1.toNat b2.toNat b3.toNat) 1284865837)))
        (V.sltu (V.add (V.mul (V.cat b0.toNat b1.toNat b2.toNat b3.toNat) 1284865837) 4150755663)
          (V.mul (V.cat b0.toNat b1.toNat b2.toNat b3.toNat) 1284865837))) 335903614) :
    V.byte n2 1 = ((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))))))) *
        6364136223846793005 + 1442695040888963407) % 18446744073709551616 / 1099511627776 % 256 := by
  set_option trace.RV2Lean.floor true in
  contract_floor
  done
