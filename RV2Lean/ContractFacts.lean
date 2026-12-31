import RV2Lean.ContractTactic

/-! What the rules for the end of a path share: the facts of the goal, their use for a side condition, and named values. -/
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
  let shapes ← IO.mkRef {}
  let saw ← IO.mkRef false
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
        let (r, _) ← ((do try pure (some (← ub v)) catch _ => pure none : M _).run (small bounds fetches shapes saw)).run {}
        if let some (m, k) := r then bounds := bounds.insert x (m, lem "lt_eq" #[x, v, lit m, h, k])
  return (small bounds fetches shapes saw, facts)
where
  small (bounds : Std.HashMap Expr (Nat × Expr)) (fetches : IO.Ref (Std.HashMap Nat (Nat × Machine.RiscV.Instr × Expr × Expr))) (shapes : IO.Ref (Std.HashMap Nat Expr)) (saw : IO.Ref Bool) : Cx :=
  let e := lit 0
  {
    T := e, target := ⟨⟨0, 0, 0⟩, 0, [], ⟨[], none⟩, 0⟩, contract := e, input := e, ptrsE := e, s := e, entry := e, E := e, ok := e
    back := e, backEven := e, sp := e, room := e, top := e, size := e, above := 0, memLen := e, ptrs := #[], roomR := #[]
    regions := #[], scalars := #[], blocks := #[], hpre := e, facts := #[], bounds := bounds, fetches := fetches, shapes := shapes, leaf := .missing, saw }

/-- Drop the equations that only name a value the goal doesn't speak about. They say nothing about anything else. -/
def useful (facts : Array (Expr × Expr)) (goal : Expr) : Array (Expr × Expr) := Id.run do
  let mut want := goal
  let mut out := facts
  let mut rest : Array (Expr × Expr) := #[]
  for (t, h) in facts do
    if let some (_, x, v) := t.app3? ``Eq then
      if x.isFVar && !v.containsFVar x.fvarId! && !(facts.any fun (u, _) => u != t && !u.isAppOf ``Eq && u.containsFVar x.fvarId!) then
        rest := rest.push (t, h)
  -- names that the goal or a wanted name is made of
  let mut keep : Std.HashSet Expr := {}
  let mut grew := true
  while grew do
    grew := false
    for (t, _) in rest do
      let some (_, x, v) := t.app3? ``Eq | continue
      if !keep.contains t && want.containsFVar x.fvarId! then
        keep := keep.insert t
        want := mkApp2 (.const ``Eq []) want v
        grew := true
  out := out.filter fun (t, _) => !(rest.any (·.1 == t)) || keep.contains t
  return out

/-- A proof of a side condition, from the facts about its own inputs or from all that share an input with it. -/
def settle (cx : Cx) (facts : Array (Expr × Expr)) (goal : Expr) : MetaM (Option Expr) := do
  let facts := useful facts goal
  let ask (fs : Array (Expr × Expr)) : MetaM (Option Expr) := do return (← ((linear fs goal).run cx).run {}).1
  let (near, _) ← ((direct facts goal).run cx).run {}
  if let some h ← ask near then return some h
  let (all, _) ← ((relevant facts goal).run cx).run {}
  if all.size == near.size then return none
  ask all

/-- Replace named values in the goal by their terms. -/
def writeOut (g : MVarId) : MetaM MVarId := do
  let mut g := g
  let mut again := true
  while again do
    again := false
    let next ← g.withContext do
      let t ← instantiateMVars (← g.getType)
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let some (_, x, v) := (← instantiateMVars d.type).app3? ``Eq | continue
        if x.isFVar && t.containsFVar x.fvarId! && !v.containsFVar x.fvarId! then
          let r ← g.rewrite t d.toExpr
          if r.mvarIds.isEmpty then return some (← g.replaceTargetEq r.eNew r.eqProof)
      return none
    if let some g' := next then
      g := g'
      again := true
  return g

end RV2Lean.Contract.Auto
