import RV2Lean.ContractTactic

/-! What remains at the end of a path is a statement about numbers and byte lists. These
tactics unfold the contract and close it. Nothing here names a function. -/
open Lean Meta Elab Tactic
namespace RV2Lean.Contract.Auto

/-- `omega` after the word operations are written out, on the hypotheses of the goal. -/
elab "contract_arith" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let mut facts : Array (Expr × Expr) := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ← isProp ty then facts := facts ++ (← parts ty d.toExpr)
    let fetches ← IO.mkRef {}
    let e := lit 0
    let cx : Cx := { T := e, target := ⟨⟨0, 0, 0⟩, 0, [], ⟨[], none⟩, 0⟩, contract := e, input := e, ptrsE := e, s := e, entry := e, E := e, ok := e
                     back := e, backEven := e, sp := e, room := e, top := e, size := e, above := 0, memLen := e, ptrs := #[], roomR := #[]
                     regions := #[], scalars := #[], blocks := #[], hpre := e, facts := #[], bounds := {}, fetches := fetches, leaf := .missing }
    let (r, _) ← ((linear facts t).run cx).run {}
    match r with
    | some h => g.assign h
    | none => throwError "contract_arith: open\n{g}"
  replaceMainGoal []

syntax "contract_facts" "[" ident,* "]" "at" ident : tactic
macro_rules
  | `(tactic| contract_facts [$xs,*] at $h) => `(tactic|
      try simp [$[$xs:ident],*, BitVec.toNat_eq] at $h:ident)

syntax "contract_leaf" "[" ident,* "]" : tactic
macro_rules
  | `(tactic| contract_leaf [$xs,*]) => `(tactic| (
      intros
      simp [$[$xs:ident],*, BitVec.toNat_eq] at *
      all_goals (repeat' split)
      all_goals contract_arith))
end RV2Lean.Contract.Auto
