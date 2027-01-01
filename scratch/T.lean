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
variable (n1 n2 n4 n5 n6 w w' : Nat)
example (h1 : n1 < 4294967296) (h2 : n2 < 4294967296) (h4 : n4 < 4294967296) (e : n4 = V.shl n1 1) (h5 : n5 < 4294967296) (h6 : n6 < 4294967296)
    (e6 : n6 = V.xor (V.add (V.shl n2 31) (V.shr n1 1)) n4) (hw : w < 4294967296) (ew : w = V.add (V.shl n2 31) (V.shr n1 1))
    (t : V.add (V.shl (V.shr n5 31) 31) (V.xor (w % 2) (n4 % 2)) = 0) : ¬ ((n6 + 4294967296 * n5) % 2 = 1) := by q 1
example (h1 : n1 < 4294967296) (h2 : n2 < 4294967296) (h4 : n4 < 4294967296) (e : n4 = V.shl n1 1) (h5 : n5 < 4294967296) (h6 : n6 < 4294967296)
    (e6 : n6 = V.xor (V.add (V.shl n2 31) (V.shr n1 1)) n4) (hw : w < 4294967296) (ew : w = V.add (V.shl n2 31) (V.shr n1 1))
    (t : V.add (V.shl (V.shr n5 31) 31) (V.xor (w % 2) (n4 % 2)) = 0) : ¬ ((w + 4294967296 * w') % 2 = 1) := by q 1
-- a test that failed: one of the two bits is set
example (h1 : n1 < 4294967296) (h2 : n2 < 4294967296) (h4 : n4 < 4294967296) (e : n4 = V.shl n1 1) (h5 : n5 < 4294967296) (h6 : n6 < 4294967296)
    (e6 : n6 = V.xor (V.add (V.shl n2 31) (V.shr n1 1)) n4) (hw : w < 4294967296) (ew : w = V.add (V.shl n2 31) (V.shr n1 1))
    (t : ¬ V.add (V.shl (V.shr n5 31) 31) (V.xor (w % 2) (n4 % 2)) = 0) :
    (n6 + 4294967296 * n5) % 2 = 1 ∨ (n6 + 4294967296 * n5) / 9223372036854775808 = 1 := by q 1
example (h1 : n1 < 4294967296) (h2 : n2 < 4294967296) (h4 : n4 < 4294967296) (e : n4 = V.shl n1 1) (h5 : n5 < 4294967296) (h6 : n6 < 4294967296)
    (e6 : n6 = V.xor (V.add (V.shl n2 31) (V.shr n1 1)) n4)
    (t : ¬ V.add (V.shl (V.shr n5 31) 31) (V.xor (V.add (V.shl n2 31) (V.shr n1 1) % 2) (n4 % 2)) = 0) :
    (n6 + 4294967296 * n5) % 2 = 1 ∨ (n6 + 4294967296 * n5) / 9223372036854775808 = 1 := by q 1
example (h5 : n5 < 4294967296) (h6 : n6 < 4294967296)
    (t : ¬ V.add (V.shl (V.shr n5 31) 31) (n6 % 2) = 0) :
    (n6 + 4294967296 * n5) % 2 = 1 ∨ (n6 + 4294967296 * n5) / 9223372036854775808 = 1 := by q 0
example (h5 : n5 < 4294967296) (h6 : n6 < 4294967296)
    (t : ¬ V.add (V.shl (V.shr n5 31) 31) (n6 % 2) = 0) (u : ¬ (n6 + 4294967296 * n5) % 2 = 1) :
    (n6 + 4294967296 * n5) / 9223372036854775808 = 1 := by q 0
