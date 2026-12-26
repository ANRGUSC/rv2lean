import RV2Lean.ContractTactic

/-! What remains at the end of a path is a statement about numbers and byte lists. These
tactics unfold the contract and close it. Nothing here names a function. -/
open Lean Meta Elab Tactic
namespace RV2Lean.Contract.Auto

/-- The facts of a goal, and a context that knows the bounds among them. -/
def leafCx : MetaM (Cx × Array (Expr × Expr)) := do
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
  -- a named value is as small as the term it names
  for (t, h) in facts do
    if let some (_, x, v) := t.app3? ``Eq then
      if x.isFVar && (← inferType x) == nat && !bounds.contains x then
        let (r, _) ← ((do try pure (some (← ub v)) catch _ => pure none : M _).run (small bounds fetches)).run {}
        if let some (m, k) := r then bounds := bounds.insert x (m, lem "lt_eq" #[x, v, lit m, h, k])
  return (small bounds fetches, facts)
where
  small (bounds : Std.HashMap Expr (Nat × Expr)) (fetches : IO.Ref (Std.HashMap Nat (Nat × Machine.RiscV.Instr × Expr × Expr))) : Cx :=
  let e := lit 0
  {
    T := e, target := ⟨⟨0, 0, 0⟩, 0, [], ⟨[], none⟩, 0⟩, contract := e, input := e, ptrsE := e, s := e, entry := e, E := e, ok := e
    back := e, backEven := e, sp := e, room := e, top := e, size := e, above := 0, memLen := e, ptrs := #[], roomR := #[]
    regions := #[], scalars := #[], blocks := #[], hpre := e, facts := #[], bounds := bounds, fetches := fetches, leaf := .missing }

/-- `omega` after the word operations are written out, on the hypotheses of the goal. -/
elab "contract_arith" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let (cx, facts) ← leafCx
    let (r, st) ← ((do linear (← relevant facts t) t (noisy := true)).run cx).run {}
    let (r, st) ← if r.isSome then pure (r, st) else ((do linear (← relevant facts t) t (noisy := true) (split := true)).run cx).run {}
    match r with
    | some h => g.assign h
    | none => throwError "contract_arith: open\n{g}\n{st.note}"
  replaceMainGoal []

partial def modTerms (e : Expr) (acc : Std.HashSet Expr) : Std.HashSet Expr := Id.run do
  let mut acc := acc
  match e with
  | .app f a =>
    if e.isAppOfArity ``HMod.hMod 6 && !e.hasLooseBVars && e.getArg! 0 == nat && (numOf? (e.getArg! 5)).isSome then acc := acc.insert e
    return modTerms a (modTerms f acc)
  | .lam _ t b _ | .forallE _ t b _ => return modTerms b (modTerms t acc)
  | .mdata _ e | .proj _ _ e => return modTerms e acc
  | _ => return acc

/-- Drop `% m` from numbers that are known to be below `m`. -/
elab "contract_mod" : tactic => do
  for _ in [0:4] do
    let g ← getMainGoal
    let again ← g.withContext do
      let mut ts := modTerms (← instantiateMVars (← g.getType)) {}
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if ← isProp d.type then ts := modTerms (← instantiateMVars d.type) ts
      let (cx, _) ← leafCx
      let mut hs : Array Expr := #[]
      for t in ts do
        let some m := numOf? (t.getArg! 5) | continue
        let (r, _) ← ((below (t.getArg! 4) m).run cx).run {}
        if let some h := r then
          hs := hs.push (mkApp2 (.const ``id [0]) (eqNat t (t.getArg! 4)) (lem "mod_id" #[t.getArg! 4, lit m, h]))
      if hs.isEmpty then return false
      let mut thms : SimpTheorems := {}
      for h in hs, i in [0:hs.size] do
        thms ← thms.add (.other (.mkSimple s!"mod{i}")) #[] h
      let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
      let fvs ← g.getNondepPropHyps
      let (r, _) ← simpGoal g ctx (fvarIdsToSimp := fvs)
      match r with
      | some (_, g') => replaceMainGoal [g']; return true
      | none => replaceMainGoal []; return false
    unless again do break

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
      simp only [↓decide_eq_true_eq, ↓Bool.and_eq_true, ↓Bool.or_eq_true, $[$xs:ident],*, BitVec.truncate_eq_setWidth, N.toInt32] at $h:ident
      repeat' (first | split at $h:ident | (exfalso; exact Bool.noConfusion $h:ident))
      all_goals (try simp [$[$xs:ident],*, BitVec.toNat_eq, N.toInt32, -List.getD_eq_getElem?_getD] at $h:ident)))

syntax "contract_leaf" "[" ident,* "]" : tactic
macro_rules
  | `(tactic| contract_leaf [$xs,*]) => `(tactic| (
      intros
      contract_pin
      try simp only [↓decide_eq_true_eq, ↓Bool.and_eq_true, ↓Bool.or_eq_true, $[$xs:ident],*, BitVec.truncate_eq_setWidth, N.toInt32] at *
      simp [$[$xs:ident],*, BitVec.toNat_eq, N.toInt32, CC2Lean.slice, CC2Lean.splice, CC2Lean.bytes, CC2Lean.le,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] at *
      all_goals contract_mod
      all_goals (repeat' split)
      all_goals (try simp only [List.cons_append, List.nil_append, List.append_nil, List.cons.injEq, true_and, and_true])
      all_goals (repeat' apply And.intro)
      all_goals (try (refine BitVec.eq_of_toNat_eq ?_; try simp only [BitVec.toNat_ofNat]))
      all_goals contract_arith))
end RV2Lean.Contract.Auto
