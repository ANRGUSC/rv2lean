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
    let mut bounds : Std.HashMap Expr (Nat × Expr) := {}
    for (t, h) in facts do
      if let some (x, n, h) := boundOf t h then
        match bounds[x]? with
        | some (m, _) => if n < m then bounds := bounds.insert x (n, h)
        | none => bounds := bounds.insert x (n, h)
    let e := lit 0
    let cx : Cx := { T := e, target := ⟨⟨0, 0, 0⟩, 0, [], ⟨[], none⟩, 0⟩, contract := e, input := e, ptrsE := e, s := e, entry := e, E := e, ok := e
                     back := e, backEven := e, sp := e, room := e, top := e, size := e, above := 0, memLen := e, ptrs := #[], roomR := #[]
                     regions := #[], scalars := #[], blocks := #[], hpre := e, facts := #[], bounds := bounds, fetches := fetches, leaf := .missing }
    let (r, _) ← ((linear facts t).run cx).run {}
    match r with
    | some h => g.assign h
    | none => throwError "contract_arith: open\n{g}"
  replaceMainGoal []

/-- Replace each input whose value is known by that value. -/
elab "contract_pin" : tactic => do
  let mut again := true
  while again do
    again := false
    let g ← getMainGoal
    let next ← g.withContext do
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let some (_, a, b) := (← instantiateMVars d.type).app3? ``Eq | continue
        let some n := litOf? b | continue
        let some (w, v) := a.app2? ``BitVec.toNat | continue
        unless v.isFVar do continue
        let h ← mkAppM ``N.pin #[d.toExpr]
        let _ := (w, n)
        let g ← g.assert `pin (← inferType h) h
        let (f, g) ← g.intro1P
        return some (← subst g f)
      return none
    if let some g := next then
      replaceMainGoal [g]
      again := true

/-- Turn a hypothesis about the input into linear facts, splitting it where the contract matches
on the shape of a region. -/
syntax "contract_facts" "[" ident,* "]" "at" ident : tactic
macro_rules
  | `(tactic| contract_facts [$xs,*] at $h) => `(tactic| (
      simp only [$[$xs:ident],*, BitVec.truncate_eq_setWidth, N.toInt32] at $h:ident
      repeat' (first | split at $h:ident | (exfalso; exact Bool.noConfusion $h:ident))
      all_goals (try simp [$[$xs:ident],*, BitVec.toNat_eq, N.toInt32, -List.getD_eq_getElem?_getD] at $h:ident)))

syntax "contract_leaf" "[" ident,* "]" : tactic
macro_rules
  | `(tactic| contract_leaf [$xs,*]) => `(tactic| (
      intros
      contract_pin
      try simp only [$[$xs:ident],*, BitVec.truncate_eq_setWidth, N.toInt32] at *
      simp [$[$xs:ident],*, BitVec.toNat_eq, N.toInt32, CC2Lean.slice, CC2Lean.splice, CC2Lean.bytes, CC2Lean.le] at *
      all_goals (repeat' split)
      all_goals (repeat' apply And.intro)
      all_goals contract_arith))
end RV2Lean.Contract.Auto
