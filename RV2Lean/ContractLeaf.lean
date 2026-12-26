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
    let (r, st) ← ((do linear (← direct facts t) t (noisy := true)).run cx).run {}
    let done := r.isSome
    let (r, st) ← if done then pure (r, st) else ((do linear (← relevant facts t) t (noisy := true)).run cx).run {}
    let done := r.isSome
    let (r, st) ← if done then pure (r, st) else ((do linear (← relevant facts t) t (noisy := true) (split := true)).run cx).run {}
    let done := r.isSome
    -- the facts may contradict each other without the goal
    let r ← if done then pure r else do
      let (r, _) ← ((linear facts (.const ``False [])).run cx).run {}
      pure (r.map fun h => mkApp2 (.const ``False.elim [0]) t h)
    match r with
    | some h => g.assign h
    | none => throwError "contract_arith: open\n{g}\n{st.note}"
  replaceMainGoal []

/-- The elements `l[i]?.getD d` in a term. -/
partial def elemTerms (e : Expr) (acc : Std.HashSet Expr) : Std.HashSet Expr := Id.run do
  match e with
  | .app f a =>
    let acc := if e.isAppOfArity ``Option.getD 3 && !e.hasLooseBVars && (e.getArg! 1).isAppOf ``GetElem?.getElem? then acc.insert e else acc
    return elemTerms a (elemTerms f acc)
  | .lam _ t b _ | .forallE _ t b _ => return elemTerms b (elemTerms t acc)
  | .mdata _ e | .proj _ _ e => return elemTerms e acc
  | _ => return acc

partial def sliceTerms (e : Expr) (acc : Std.HashSet Expr) : Std.HashSet Expr := Id.run do
  match e with
  | .app f a =>
    let acc := if e.isAppOfArity ``List.take 3 && !e.hasLooseBVars && (e.getArg! 2).isAppOfArity ``List.drop 3
        && (numOf? (e.getArg! 1)).isSome then acc.insert e else acc
    return sliceTerms a (sliceTerms f acc)
  | .lam _ t b _ | .forallE _ t b _ => return sliceTerms b (sliceTerms t acc)
  | .mdata _ e | .proj _ _ e => return sliceTerms e acc
  | _ => return acc

/-- Rewrite the goal with proved equations. -/
def rewriteAll (g : MVarId) (hs : Array Expr) : MetaM (Option MVarId) := do
  let mut thms : SimpTheorems := {}
  for h in hs, i in [0:hs.size] do thms ← thms.add (.other (.mkSimple s!"eq{i}")) #[] h
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  return (← simpTarget g ctx).1

partial def minTerms (e : Expr) (acc : Std.HashSet Expr) : Std.HashSet Expr := Id.run do
  match e with
  | .app f a =>
    let acc := if e.isAppOfArity ``Min.min 4 && !e.hasLooseBVars && e.getArg! 0 == nat then acc.insert e else acc
    return minTerms a (minTerms f acc)
  | .lam _ t b _ | .forallE _ t b _ => return minTerms b (minTerms t acc)
  | .mdata _ e | .proj _ _ e => return minTerms e acc
  | _ => return acc

/-- Replace a minimum by the side that is known to be the smaller one. -/
elab "contract_min" : tactic => do
  let g ← getMainGoal
  let hs ← g.withContext do
    let ts := minTerms (← instantiateMVars (← g.getType)) {}
    if ts.isEmpty then return #[]
    let (cx, facts) ← leafCx
    let mut out : Array Expr := #[]
    for t in ts do
      let a := t.getArg! 2
      let b := t.getArg! 3
      for (p, q, l) in [(a, b, ``Nat.min_eq_left), (b, a, ``Nat.min_eq_right)] do
        let le := leN p q
        let (r, _) ← ((do linear (← relevant facts le) le).run cx).run {}
        if let some h := r then
          out := out.push (← mkAppM l #[h])
          break
    return out
  unless hs.isEmpty do
    match ← g.withContext (rewriteAll g hs) with
    | some g => replaceMainGoal [g]
    | none => replaceMainGoal []

partial def iteTerms (e : Expr) (acc : Std.HashSet Expr) : Std.HashSet Expr := Id.run do
  match e with
  | .app f a =>
    let acc := if e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars && !(e.getArg! 2).hasLooseBVars
      then acc.insert (mkApp2 (.const ``And []) (e.getArg! 1) (e.getArg! 2)) else acc
    return iteTerms a (iteTerms f acc)
  | .lam _ t b _ | .forallE _ t b _ => return iteTerms b (iteTerms t acc)
  | .mdata _ e | .proj _ _ e => return iteTerms e acc
  | _ => return acc

/-- Take the branch of a conditional that the facts decide. -/
elab "contract_ite" : tactic => do
  let g ← getMainGoal
  let hs ← g.withContext do
    let ts := iteTerms (← instantiateMVars (← g.getType)) {}
    if ts.isEmpty then return #[]
    let (cx, facts) ← leafCx
    let mut out : Array Expr := #[]
    for t in ts do
      let c := t.getArg! 0
      let no := mkApp (.const ``Not []) c
      for (p, l) in [(c, ``eq_true), (no, ``eq_false)] do
        let (r, _) ← ((do linear (← relevant facts p) p).run cx).run {}
        if let some h := r then
          out := out.push (← mkAppM l #[h])
          break
    return out
  unless hs.isEmpty do
    match ← g.withContext (rewriteAll g hs) with
    | some g => replaceMainGoal [g]
    | none => replaceMainGoal []
    evalTactic (← `(tactic| all_goals (try simp only [↓reduceIte, not_true_eq_false, not_false_eq_true, true_and, and_true,
      false_and, and_false, true_or, or_true, false_or, or_false, false_implies, true_implies, implies_true])))

partial def rangeTerms (e : Expr) (acc : Std.HashSet Expr) : Std.HashSet Expr := Id.run do
  match e with
  | .app f a =>
    let acc := if e.isAppOfArity ``List.range 1 && ((numOf? a).any (· ≤ 64)) then acc.insert e else acc
    return rangeTerms a (rangeTerms f acc)
  | .lam _ t b _ | .forallE _ t b _ => return rangeTerms b (rangeTerms t acc)
  | .mdata _ e | .proj _ _ e => return rangeTerms e acc
  | _ => return acc

/-- Write out `List.range n` for a numeral `n`. Fails if there is none. -/
elab "contract_range" : tactic => do
  let g ← getMainGoal
  let hs ← g.withContext do
    (rangeTerms (← instantiateMVars (← g.getType)) {}).toArray.mapM fun t => do
      let l ← mkListLit nat ((List.range ((numOf? t.appArg!).getD 0)).map numeral)
      mkDecideProof (← mkEq t l)
  if hs.isEmpty then throwError "contract_range: nothing to write out"
  match ← g.withContext (rewriteAll g hs) with
  | some g => replaceMainGoal [g]
  | none => replaceMainGoal []

/-- Spell out short pieces of a region that stays whole. -/
elab "contract_slices" : tactic => do
  let g ← getMainGoal
  let hs ← g.withContext do
    let ts := sliceTerms (← instantiateMVars (← g.getType)) {}
    if ts.isEmpty then return #[]
    let (cx, facts) ← leafCx
    let mut out : Array Expr := #[]
    for t in ts do
      let some n := numOf? (t.getArg! 1) | continue
      let i := (t.getArg! 2).getArg! 1
      let l := (t.getArg! 2).getArg! 2
      unless t.getArg! 0 == mkApp (.const ``BitVec []) (numeral 8) && n ≤ 64 do continue
      let le := leN (addN i (numeral n)) (mkApp2 (.const ``List.length [0]) (mkApp (.const ``BitVec []) (numeral 8)) l)
      let (r, _) ← ((do linear (← relevant facts le) le).run cx).run {}
      if let some h := r then
        let at' (k : Nat) : MetaM Expr := do
          let j := if k = 0 then i else match i.getAppFn.constName?, i.getAppArgs with
            | some ``HAdd.hAdd, #[_, _, _, _, a, b] => match numOf? b with
              | some c => addN a (numeral (c + k))
              | none => addN i (numeral k)
            | _, _ => addN i (numeral k)
          mkAppM ``Option.getD #[← mkAppM ``GetElem?.getElem? #[l, j], toExpr (0 : BitVec 8)]
        let es ← liftMetaM ((Array.range n).mapM at')
        let r ← mkListLit (mkApp (.const ``BitVec []) (numeral 8)) es.toList
        out := out.push (mkApp2 (.const ``id [0]) (← mkEq t r) (lem "slice_all" #[l, i, numeral n, h]))
    return out
  unless hs.isEmpty do
    match ← g.withContext (rewriteAll g hs) with
    | some g => replaceMainGoal [g]
    | none => replaceMainGoal []
    evalTactic (← `(tactic| all_goals (try simp only [List.foldr_cons, List.foldr_nil])))

/-- Use a fact about all bytes of a region at each byte that the goal or a hypothesis reads. -/
elab "contract_each" : tactic => do
  let g ← getMainGoal
  let mut g := g
  let new ← g.withContext do
    let mut ts := elemTerms (← instantiateMVars (← g.getType)) {}
    let mut alls : Array Expr := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if ← isProp t then
        ts := elemTerms t ts
        for (t, h) in ← parts t d.toExpr do
          if let .forallE _ x (.forallE _ m _ _) _ := t then
            if x.isAppOfArity ``BitVec 1 && m.isAppOf ``Membership.mem then alls := alls.push h
    let (cx, facts) ← leafCx
    let mut out : Array Expr := #[]
    if alls.isEmpty then return out
    for t in ts do
      let q := (t.getArg! 1).getAppArgs
      let l := q[5]!
      let i := q[6]!
      let lt := ltN i (mkApp2 (.const ``List.length [0]) (mkApp (.const ``BitVec []) (numeral 8)) l)
      let (r, _) ← ((do linear (← relevant facts lt) lt).run cx).run {}
      if let some hi := r then
        for h in alls do
          try out := out.push (← mkAppM ``N.all_at #[h, hi]) catch _ => pure ()
    return out
  for h in new do
    let t ← g.withContext do return (← instantiateMVars (← inferType h)).headBeta
    g ← g.assert `each t h
    let (_, g') ← g.intro1P
    g := g'
  replaceMainGoal [g]

partial def shifted (e : Expr) (acc : Std.HashSet Expr) : Std.HashSet Expr := Id.run do
  match e with
  | .app f a =>
    let acc := if e.isAppOfArity ``V.sra 2 && !e.hasLooseBVars && (numOf? (e.getArg! 0)).isNone then acc.insert (e.getArg! 0) else acc
    return shifted a (shifted f acc)
  | .lam _ t b _ | .forallE _ t b _ => return shifted b (shifted t acc)
  | .mdata _ e | .proj _ _ e => return shifted e acc
  | _ => return acc

/-- Note which words under an arithmetic shift are not negative. -/
elab "contract_sign" : tactic => do
  let mut g ← getMainGoal
  let news ← g.withContext do
    let (cx, facts) ← leafCx
    let mut ts : Std.HashSet Expr := {}
    for (t, _) in facts do ts := shifted t ts
    let mut out : Array (Expr × Expr) := #[]
    if ts.size > 8 then return out
    for t in ts do
      let lt := ltN t (numeral 2147483648)
      let (r, _) ← ((do linear (← direct facts lt) lt).run cx).run {}
      if let some h := r then out := out.push (lt, h)
    return out
  for (t, h) in news do
    g ← g.assert `sign t h
    let (_, g') ← g.intro1P
    g := g'
  replaceMainGoal [g]

/-- Put the word operations of named values in normal form again, now that more bounds are known. -/
elab "contract_norm" : tactic => do
  let mut g ← getMainGoal
  let news ← g.withContext do
    let (cx, facts) ← leafCx
    let mut out : Array (Expr × Expr × Expr) := #[]
    for (t, h) in facts do
      let some (_, x, v) := t.app3? ``Eq | continue
      unless x.isFVar && (v.getAppFn.constName?.map (·.getPrefix)) == some `RV2Lean.Contract.V do continue
      let ((v', p), _) ← ((reval { pc := 0, regs := .nil, mem := #[], P := .const ``True [] } v (force := true)).run cx).run {}
      if let some p := p then out := out.push (eqNat x v', lem "trans3" #[x, v, v', h, p], h)
    return out
  for (t, h, old) in news do
    g ← g.assert `norm t h
    let (_, g') ← g.intro1P
    -- the new equation says all that the old one did
    g ← if old.isFVar then g'.tryClear old.fvarId! else pure g'
  replaceMainGoal [g]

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

/-- Use the equations between lists that a case split on the shape of the input leaves behind. -/
elab "contract_shape" : tactic => do
  let mut again := true
  while again do
    again := false
    let g ← getMainGoal
    let found ← g.withContext do
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if let some (t, _, _) := (← instantiateMVars d.type).eq? then
          if t.isAppOf ``List then return some d.fvarId
      return none
    if let some f := found then
      match ← g.cases f with
      | #[s] => replaceMainGoal [s.mvarId]; again := true
      | #[] => replaceMainGoal []
      | _ => throwError "contract_shape: more than one case"

/-- Turn a hypothesis about the input into linear facts, splitting it where the contract matches
on the shape of a region. -/
syntax "contract_facts" "[" ident,* "]" "at" ident : tactic
macro_rules
  | `(tactic| contract_facts [$xs,*] at $h) => `(tactic| (
      simp only [↓decide_eq_true_eq, ↓Bool.and_eq_true, ↓Bool.or_eq_true, $[$xs:ident],*, BitVec.truncate_eq_setWidth, N.toInt32] at $h:ident
      repeat' (first | split at $h:ident | (exfalso; exact Bool.noConfusion $h:ident))
      all_goals contract_shape
      all_goals (try simp [$[$xs:ident],*, BitVec.toNat_eq, N.toInt32, -List.getD_eq_getElem?_getD] at $h:ident)))

syntax "contract_leaf" "[" ident,* "]" : tactic
macro_rules
  | `(tactic| contract_leaf [$xs,*]) => `(tactic| (
      intros
      contract_pin
      try simp only [↓decide_eq_true_eq, ↓Bool.and_eq_true, ↓Bool.or_eq_true, $[$xs:ident],*, BitVec.truncate_eq_setWidth, N.toInt32] at *
      simp [$[$xs:ident],*, BitVec.toNat_eq, N.toInt32, CC2Lean.slice, CC2Lean.splice, CC2Lean.bytes, CC2Lean.le,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.div_div_eq_div_mul] at *
      all_goals (try (contract_range; simp [$[$xs:ident],*, BitVec.toNat_eq, N.toInt32, CC2Lean.slice, CC2Lean.splice, CC2Lean.bytes,
        CC2Lean.le, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.div_div_eq_div_mul]))
      all_goals contract_ite
      all_goals contract_min
      all_goals contract_slices
      all_goals contract_each
      all_goals contract_sign
      all_goals contract_norm
      all_goals contract_mod
      all_goals (repeat' split)
      all_goals (try simp only [List.cons_append, List.nil_append, List.append_nil, List.length_cons, List.length_nil,
        Nat.zero_add, Nat.reduceAdd, List.drop_succ_cons, List.drop_zero, List.cons.injEq, true_and, and_true])
      all_goals (repeat' apply And.intro)
      all_goals (try (refine BitVec.eq_of_toNat_eq ?_; try simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_add]))
      all_goals (first | with_reducible assumption | contract_arith)))
end RV2Lean.Contract.Auto
