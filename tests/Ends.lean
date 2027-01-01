import RV2Lean.ContractLeaf
/-! Two rules for the end of a path, each on goals of its own, with no function around them. -/
open RV2Lean.Contract RV2Lean.Contract.Auto

/-! Compilers test two words for being equal by their xor. -/
example (a b x : Nat) (_ : a < 4294967296) (_ : b < 4294967296) (_ : x = V.sltu (V.xor a b) 1) (_ : a = b) : x = 1 := by contract_arith
example (a b x : Nat) (_ : a < 4294967296) (_ : b < 4294967296) (_ : x = V.sltu (V.xor a b) 1) (_ : ¬ a = b) : x = 0 := by contract_arith
example (a b : Nat) (_ : a < 4294967296) (_ : b < 4294967296) (_ : ¬ V.xor a b = 0) (_ : a ≤ b) : a < b := by contract_arith
-- nothing more than that: different words say nothing about the value of the xor
example (a b : Nat) (_ : a < 4294967296) (_ : b < 4294967296) (_ : ¬ a = b) : V.xor a b = 1 ∨ True := by
  fail_if_success (left; contract_arith)
  exact .inr trivial

/-! A region that a loop has filled, against a list that gives each byte by a formula in its index. -/
example (r : List (BitVec 8)) (n c : Nat) (_ : n ≤ 300) (_ : r.length = n) (_ : c < 4294967296) :
    mout r.length (fill 0 n (fun i => V.byte (V.add c i) 0) (fun j => (r.getD j 0#8).toNat)) = (List.range n).map fun i => BitVec.ofNat 8 (c + i) := by
  contract_filled
-- one byte too many
example (r : List (BitVec 8)) (n c : Nat) (_ : n ≤ 300) (_ : r.length = n + 1) (_ : c < 4294967296) : True := by
  fail_if_success
    have : mout r.length (fill 0 n (fun i => V.byte (V.add c i) 0) (fun j => (r.getD j 0#8).toNat)) = (List.range (n + 1)).map fun i => BitVec.ofNat 8 (c + i) := by contract_filled
  trivial
