import RV2Lean.ContractLeaf
open RV2Lean.Contract RV2Lean.Contract.Auto Lean Meta Elab Tactic
elab "q" n:num : tactic => do
  let g ← getMainGoal
  g.withContext do
    let qs ← roundTool.questions
    match ← (qs[n.getNat]!) (← instantiateMVars (← g.getType)) with
    | some h => g.assign h
    | none => throwError "open {n.getNat}"
  replaceMainGoal []
variable (n1 n2 n4 n5 w w3 : Nat)
example (h1 : n1 < 4294967296) (h2 : n2 < 4294967296) (t : V.add (V.shl (V.shr n2 31) 31) ((n1 + 4294967296 * n2) % 2) = 0) :
    ¬ ((n1 + 4294967296 * n2) % 2 = 1) := by q 0
example (h1 : n1 < 4294967296) (h2 : n2 < 4294967296) (t : V.add (V.shl (V.shr n2 31) 31) ((n1 + 4294967296 * n2) % 2) = 0) :
    ¬ ((n1 + 4294967296 * n2) / 9223372036854775808 = 1) := by q 0
example (h1 : n1 < 4294967296) (h2 : n2 < 4294967296) (t : V.add (V.shl (V.shr n2 31) 31) ((n1 + 4294967296 * n2) % 2) = 0) :
    ¬ ((n1 + 4294967296 * n2) % 2 = 1) := by contract_arith
example (h1 : n1 < 4294967296) (hw : w < 4294967296) (h4 : n4 < 4294967296) (e : n4 = V.shl n1 1) (h5 : n5 < 4294967296)
    (t : V.add (V.shl (V.shr n5 31) 31) (V.xor (w % 2) (n4 % 2)) = 0) : ¬ ((w + 4294967296 * w3) % 2 = 1) := by q 1
example (h1 : n1 < 4294967296) (hw : w < 4294967296) (h4 : n4 < 4294967296) (e : n4 = V.shl n1 1) (h5 : n5 < 4294967296)
    (t : V.add (V.shl (V.shr n5 31) 31) (V.xor (w % 2) (n4 % 2)) = 0) : ¬ ((n1 + 4294967296 * n5) / 9223372036854775808 = 1) := by q 1
example (h1 : n1 < 4294967296) (hw : w < 4294967296) (h4 : n4 < 4294967296) (e : n4 = V.shl n1 1) (h5 : n5 < 4294967296)
    (t : V.add (V.shl (V.shr n5 31) 31) (V.xor (w % 2) (n4 % 2)) = 0) : ¬ ((n1 + 4294967296 * n5) / 9223372036854775808 = 1) := by q 0
example (h1 : n1 < 4294967296) (hw : w < 4294967296) (h4 : n4 < 4294967296) (e : n4 = V.shl n1 1) (h5 : n5 < 4294967296)
    (b : V.xor (w % 2) (n4 % 2) = (w % 2 + n4 % 2) % 2)
    (t : V.add (V.shl (V.shr n5 31) 31) (V.xor (w % 2) (n4 % 2)) = 0) : ¬ ((w + 4294967296 * w3) % 2 = 1) := by contract_arith
