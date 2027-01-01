import RV2Lean.ContractClass
import RV2Lean.ContractFloor
import RV2Lean.ContractRounds
import RV2Lean.ContractTruthTac

/-! What remains at the end of a path is a statement about numbers and byte lists. These
tactics unfold the contract and close it. Nothing here names a function. -/
open Lean Meta Elab Tactic
namespace RV2Lean.Contract.Auto

/-- The two sides of each `V.xor` in a term. -/
partial def xorTerms (e : Expr) (acc : Array (Expr × Expr)) : Array (Expr × Expr) := match e with
  | .app f a =>
    let acc := if e.isAppOfArity ``V.xor 2 && !e.hasLooseBVars && !acc.contains (f.appArg!, a) then acc.push (f.appArg!, a) else acc
    xorTerms a (xorTerms f acc)
  | .mdata _ b => xorTerms b acc
  | _ => acc

/-- `omega` after the word operations are written out, on the hypotheses of the goal. -/
elab "contract_arith" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let (cx, facts) ← leafCx
    let all := facts
    let facts := useful facts t
    let (r, st) ← ((do linear (← direct facts t) t (noisy := true)).run cx).run {}
    let done := r.isSome
    let (r, st) ← if done then pure (r, st) else ((do linear (← relevant facts t) t (noisy := true)).run cx).run {}
    let done := r.isSome
    let (r, st) ← if done then pure (r, st) else ((do linear (← relevant facts t) t (noisy := true) (split := true)).run cx).run {}
    let done := r.isSome
    -- the facts may contradict each other without the goal
    let r ← if done then pure r else do
      let (r, _) ← ((linear all (.const ``False [])).run cx).run {}
      pure (r.map fun h => mkApp2 (.const ``False.elim [0]) t h)
    -- last, what the xor of two words says about their being equal, for the first few of them
    let r ← if r.isSome then pure r else do
      let xs := (facts.foldl (fun acc (f, _) => xorTerms f acc) (xorTerms t #[])).extract 0 4
      if xs.isEmpty then pure none else
        let more := xs.map fun (a, b) => let x := mkApp2 (.const ``V.xor []) a b
          (orE (andE (eqNat a b) (eqNat x (lit 0))) (andE (notE (eqNat a b)) (notE (eqNat x (lit 0)))), lem "xor_same" #[a, b])
        let (r, _) ← ((do linear ((← relevant facts t) ++ more) t).run cx).run {}
        pure r
    match r with
    | some h => g.assign h
    | none => throwError "contract_arith: open\n{g}\n{st.note}"
  replaceMainGoal []

/-- `contract_arith` with the facts about nothing but the inputs of the goal. -/
elab "contract_near" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let (cx, facts) ← leafCx
    let (r, _) ← ((do linear (← direct facts t) t).run cx).run {}
    match r with
    | some h => g.assign h
    | none => throwError "contract_near: open"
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
        let r ← settle cx facts le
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
        let r ← settle cx facts p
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

partial def stringTerms (e : Expr) (acc : Std.HashSet Expr) : Std.HashSet Expr := Id.run do
  match e with
  | .app (.const ``String.toList _) (.lit (.strVal _)) => return acc.insert e
  | .app f a => return stringTerms a (stringTerms f acc)
  | .lam _ t b _ | .forallE _ t b _ => return stringTerms b (stringTerms t acc)
  | .mdata _ e | .proj _ _ e => return stringTerms e acc
  | _ => return acc

/-- Write out the characters of string literals. Fails if there is none. -/
elab "contract_strings" : tactic => do
  let g ← getMainGoal
  let hs ← g.withContext do
    (stringTerms (← instantiateMVars (← g.getType)) {}).toArray.mapM fun t => do
      let .lit (.strVal s) := t.appArg! | throwError "not a literal"
      let l ← mkListLit (.const ``Char []) (s.toList.map toExpr)
      return mkApp2 (.const ``id [0]) (← mkEq t l) (.app (.const ``String.toList_ofList []) l)
  if hs.isEmpty then throwError "contract_strings: nothing to write out"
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
      let r ← settle cx facts le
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
      let r ← settle cx facts lt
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

/-- `r` with a proof of `e % m = r % m`, where `r` is computed from remainders by `m = 2 ^ k`, at most a byte. Sums, products,
differences and bit operations of words pass a remainder on to their operands, and multiples of `m` go away. -/
partial def lowOf (k : Nat) (e : Expr) : M (Expr × Expr) := do
  let m := 2 ^ k
  let mE := numeral m
  if let some n := litOf? e then return (numeral (n % m), reflNat (modN (numeral (n % m)) mE))
  let cut := reflNat (numeral 0)
  let two (op : String) (a b : Expr) : M (Expr × Expr) := do
    let (r, ha) ← lowOf k a; let (s, hb) ← lowOf k b
    let h := lem s!"low_{op}" #[a, b, r, s, mE, numeral k, reflNat mE, ha, hb]
    -- one order of the operands, so that the same bits are the same term
    if s.lt r then return (v2 op s r, lem "low_swap" #[e, v2 op r s, v2 op s r, mE, h, lem s!"{op}_swap" #[r, s]])
    return (v2 op r s, h)
  -- the contract's own operations on numbers are these by definition
  for (op, h) in [("xor", ``HXor.hXor), ("and", ``HAnd.hAnd), ("or", ``HOr.hOr)] do
    if let some (a, b) := isV op e then return ← two op a b
    if e.isAppOfArity h 6 && e.getArg! 0 == nat then return ← two op (e.getArg! 4) (e.getArg! 5)
  if let some (a, b) := isV "shl" e then
    if let some n := litOf? b then
      let c := numeral (2 ^ (n % 32) % m)
      let (r, ha) ← lowOf k a
      return (mulN r c, lem "low_shl" #[a, b, r, c, mE, cut, ha, reflNat (modN c mE)])
  if let some (a, b, c, d) := isCat e then
    let (r, ha) ← lowOf k a
    return (r, lem "low_cat" #[a, b, c, d, r, mE, cut, ha])
  if let some (a, b) := isV "sub" e then
    let some hl ← below b two32 | return (modN e mE, lem "low_self" #[e, mE])
    let (r, ha) ← lowOf k a; let (s, hb) ← lowOf k b
    return (addN r (mulN (numeral (m - 1)) s), lem "low_sub" #[a, b, r, s, mE, cut, mkApp (.const ``Nat.two_pow_pos []) (numeral k), hl, ha, hb])
  for (op, f) in [("add", addN), ("mul", mulN)] do
    if let some (a, b) := isV op e then
      let (r, ha) ← lowOf k a; let (s, hb) ← lowOf k b
      return (f r s, lem s!"low_{op}" #[a, b, r, s, mE, cut, ha, hb])
  match e.getAppFn.constName?, e.getAppNumArgs with
  | some ``HAdd.hAdd, 6 =>
    let a := e.getArg! 4; let b := e.getArg! 5
    let (r, ha) ← lowOf k a; let (s, hb) ← lowOf k b
    -- `r + 0` is `r` by definition
    return (if litOf? s == some 0 then r else addN r s, lem "low_plus" #[a, b, r, s, mE, ha, hb])
  | some ``HMod.hMod, 6 =>
    let a := e.getArg! 4; let n := e.getArg! 5
    unless (litOf? n).any (fun n => n != 0 && n % m == 0) do return (modN e mE, lem "low_self" #[e, mE])
    let (r, ha) ← lowOf k a
    return (r, lem "low_low" #[a, r, n, mE, cut, ha])
  | some ``HMul.hMul, 6 =>
    let a := e.getArg! 4; let b := e.getArg! 5
    if (litOf? a).any (· % m == 0) then return (numeral 0, lem "low_zero" #[a, b, mE, cut])
    let (r, ha) ← lowOf k a; let (s, hb) ← lowOf k b
    return (mulN r s, lem "low_times" #[a, b, r, s, mE, ha, hb])
  | _, _ => return (modN e mE, lem "low_self" #[e, mE])

/-- Pass remainders by a power of two up to a byte on to the operands, in the goal and in the facts. What is left often depends on a few
bits only, and `contract_table` checks it. -/
elab "contract_low" : tactic => do
  let g ← getMainGoal
  let hs ← g.withContext do
    let mut ts := modTerms (← instantiateMVars (← g.getType)) {}
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if ← isProp d.type then ts := modTerms (← instantiateMVars d.type) ts
    let (cx, _) ← leafCx
    let mut hs : Array Expr := #[]
    for t in ts do
      let some m := numOf? (t.getArg! 5) | continue
      unless 1 < m && m ≤ 256 && 2 ^ m.log2 == m do continue
      let e := t.getArg! 4
      let ((r, h), _) ← ((lowOf m.log2 e).run cx).run {}
      if r == modN e (numeral m) then continue
      let h := hinted (eqNat t (modN r (numeral m))) h
      Meta.check h
      hs := hs.push h
    return hs
  if hs.isEmpty then throwError "contract_low: no remainder to pass on"
  let g' ← g.withContext do
    let mut thms : SimpTheorems := {}
    for h in hs, i in [0:hs.size] do thms ← thms.add (.other (.mkSimple s!"low{i}")) #[] h
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    return (← simpGoal g ctx (fvarIdsToSimp := ← g.getNondepPropHyps)).1
  replaceMainGoal (g'.toList.map (·.2))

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

/-- Bit operations of the contract on numbers, in the words of the run, with the reduction on the inside. -/
theorem N.as_xor (a b : Nat) : a ^^^ b = V.xor a b := rfl
theorem N.as_and (a b : Nat) : a &&& b = V.and a b := rfl
theorem N.as_or (a b : Nat) : a ||| b = V.or a b := rfl
theorem N.xor8 (a b : Nat) : V.xor a b % 256 = V.xor (a % 256) (b % 256) := N.mod_xor 8 rfl
theorem N.xor16 (a b : Nat) : V.xor a b % 65536 = V.xor (a % 65536) (b % 65536) := N.mod_xor 16 rfl
theorem N.xor32 (a b : Nat) : V.xor a b % 4294967296 = V.xor (a % 4294967296) (b % 4294967296) := N.mod_xor 32 rfl
theorem N.or32 (a b : Nat) : V.or a b % 4294967296 = V.or (a % 4294967296) (b % 4294967296) := Nat.or_mod_two_pow (n := 32)
theorem N.and32 (a b : Nat) : V.and a b % 4294967296 = V.and (a % 4294967296) (b % 4294967296) := Nat.and_mod_two_pow (n := 32)

/-! ## Values of a few small numbers

A goal that only depends on a byte, a six-bit digit or two such numbers is a finite table. The kernel checks every
entry. This closes arithmetic that no linear rule covers, such as a character computed without a branch. -/

/-- What a term is computed from: numbers and bytes with few values, and how many combinations there are. -/
structure Cut where
  size : Nat := 1
  atoms : Array (Expr × Nat) := #[]
  deriving Inhabited

def Cut.join (a b : Cut) : Cut := Id.run do
  let mut c := a
  for (x, n) in b.atoms do
    unless c.atoms.any (·.1 == x) do c := ⟨c.size * n, c.atoms.push (x, n)⟩
  return c

def tableLimit : Nat := 4096

/-- A way to compute `e` that needs few combinations. A number that was cut out of the input stays the unit. With
`whole`, an input that has few values itself is not cut. -/
partial def cutOf (cx : Cx) (whole : Bool) (e : Expr) : StateRefT (Std.HashMap Expr (Option Cut)) MetaM (Option Cut) := do
  if !e.hasFVar then return some {}
  if let some r := (← get)[e]? then return r
  let r ← go
  modify (·.insert e r)
  return r
where
  go : StateRefT (Std.HashMap Expr (Option Cut)) MetaM (Option Cut) := do
    match e with
    | .fvar _ =>
      let t ← inferType e
      if let some w := (t.app1? ``BitVec).bind numOf? then if w = 8 then return some ⟨2 ^ w, #[(e, 2 ^ w)]⟩
      let some n ← few | return none
      return some ⟨n, #[(e, n)]⟩
    | .lam _ t b _ | .forallE _ t b _ => return ← both t b
    | .mdata _ x | .proj _ _ x => return ← cutOf cx whole x
    | .app .. =>
      let mut deep : Option Cut := some {}
      for x in #[e.getAppFn] ++ e.getAppArgs do
        match deep, ← cutOf cx whole x with
        | some a, some b => let c := a.join b; deep := if c.size ≤ 16777216 then some c else none
        | _, _ => deep := none
      if e.isAppOfArity ``BitVec.toNat 2 && e.appArg!.isFVar && deep.isSome then return deep
      if e.hasLooseBVars then return deep
      if let some n ← few then
        let digit := deep.any fun d => d.size ≤ 256 && d.atoms.size == 1 && (whole || !(d.atoms.all fun (a, _) => a.isFVar || a.isAppOf ``BitVec.toNat))
        if !digit && deep.all fun d => n ≤ d.size then return some ⟨n, #[(e, n)]⟩
      return deep
    | _ => return none
  both (x y : Expr) : StateRefT (Std.HashMap Expr (Option Cut)) MetaM (Option Cut) := do
    match ← cutOf cx whole x, ← cutOf cx whole y with
    | some a, some b => return some (a.join b)
    | _, _ => return none
  few : MetaM (Option Nat) := do
    unless ← (do try return (← inferType e) == nat catch _ => return false) do return none
    let (r, _) ← ((do try pure (some (← ub e).1) catch _ => pure none : M _).run cx).run {}
    return r.filter (· ≤ 65536)

theorem N.byte_all {p : BitVec 8 → Prop} (h : ∀ i, i < 256 → p (BitVec.ofNat 8 i)) (b : BitVec 8) : p b := by
  have := h b.toNat b.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- Close a goal that is a finite table. -/
def table (g : MVarId) (whole : Bool) : MetaM Unit := do
  let mut g ← writeOut g
  let (atoms, facts, cx) ← g.withContext do
    let (cx, facts) ← leafCx
    let (some cut, _) ← (cutOf cx whole (← instantiateMVars (← g.getType))).run {} | throwError "contract_table: the goal is not a small table"
    return (cut.atoms, facts, cx)
  -- one name for equal numbers
  let mut kept : Array (Expr × Nat) := #[]
  for (a, n) in atoms do
    let isNat ← g.withContext do return (← inferType a) == nat
    let mut same := false
    if isNat then
      for (b, _) in kept do
        let r ← g.withContext do
          unless !same && (← inferType b) == nat do return none
          let goal := eqNat a b
          -- the bounds of bytes come by themselves, and more facts make it slow
          if let some h := (← ((linear #[] goal).run cx).run {}).1 then return some h
          let plain := facts.filter fun (t, _) => (compared t).isSome
          return (← ((do linear (← relevant plain goal) goal).run cx).run {}).1
        if let some h := r then
          same := true
          g ← g.withContext do
            let r ← g.rewrite (← instantiateMVars (← g.getType)) (hinted (eqNat a b) h)
            g.replaceTargetEq r.eNew r.eqProof
    unless same do kept := kept.push (a, n)
  unless kept.foldl (fun k (_, n) => k * n) 1 ≤ tableLimit do throwError "contract_table: too many combinations"
  g.withContext do
    let goal ← instantiateMVars (← g.getType)
    -- `S = ∀ i₁ < n₁, ∀ i₂ < n₂, .. goal`, from the inside out, with the proof of the goal from a proof of each `S`
    let swap (a x e : Expr) : Expr := e.replace fun y => if y == a then some x else none
    let mut stmt := goal
    let mut use : Expr → MetaM Expr := pure
    let used := facts.filter fun (t, _) => !t.isConstOf ``True &&
      !(kept.foldl (fun t (a, _) => swap a (lit 0) t) t).hasFVar && t.hasFVar
    for (t, h) in used do
      stmt := .forallE `f t stmt .default
      let old := use
      use := fun pf => old (.app pf h)
    for (a, n) in kept.reverse do
      let old := use
      let rest := stmt
      let bv := !((← inferType a) == nat)
      let ty ← inferType a
      stmt ← withLocalDeclD `i nat fun i => withLocalDeclD `h (ltN i (numeral n)) fun h => do
        let v := if bv then mkApp2 (.const ``BitVec.ofNat []) ty.appArg! i else i
        mkForallFVars #[i, h] (swap a v rest)
      use := fun pf => do
        if bv then
          let p ← withLocalDeclD `b ty fun b => mkLambdaFVars #[b] (swap a b rest)
          old (mkApp3 (.const ``N.byte_all []) p pf a)
        else
          let (r, _) ← ((do let (m, h) ← ub a; if m = n then return some h
                            return ← below a n : M _).run cx).run {}
          let some h := r | throwError "contract_table: lost a bound"
          old (mkApp2 pf a h)
    if stmt.hasFVar then throwError "contract_table: more than the small numbers matter"
    let inst ← synthInstance (.app (.const ``Decidable []) stmt)
    let pf := mkApp3 (.const ``of_decide_eq_true []) stmt inst reflTrue
    -- the kernel evaluates the table here
    let thm ← addTheorem stmt pf (now := true)
    g.assign (← use thm)

elab "contract_table" : tactic => do
  let g ← getMainGoal
  let s ← saveState
  try table g false catch _ =>
    s.restore
    table g true
  replaceMainGoal []

/-- The two-way choices in a term: comparisons, wraps, sign bits and conditionals, each counted once. Rules that split cases
may need one case for every way to make them all. -/
partial def choices (e : Expr) (seen : Std.HashSet Expr) (acc : Std.HashSet Expr) : Std.HashSet Expr × Std.HashSet Expr := Id.run do
  if seen.contains e then return (seen, acc)
  let seen := seen.insert e
  match e with
  | .app f a =>
    let two := [``V.sub, ``V.sra, ``V.sltu, ``V.slt, ``V.slti].any (e.isAppOfArity · 2)
    let acc := if e.hasLooseBVars || !e.hasFVar then acc else if two then acc.insert e
      else if e.isAppOfArity ``ite 5 then acc.insert (e.getArg! 1) else acc
    let (seen, acc) := choices f seen acc
    return choices a seen acc
  | .lam _ t b _ | .forallE _ t b _ =>
    let (seen, acc) := choices t seen acc
    return choices b seen acc
  | .mdata _ e | .proj _ _ e => return choices e seen acc
  | _ => return (seen, acc)

/-- A product of words that comes from several bytes, or from a named value. Classes can't take it apart. -/
def mixedProduct (bytes : Expr → Bool) (e : Expr) : Bool :=
  (e.find? fun x => [``V.mul, ``V.mulhu, ``V.mulh, ``V.mulhsu].any (x.isAppOfArity · 2) &&
    (let vars := (collectFVars {} x).fvarIds; vars.size ≥ 2 || vars.any fun v => !bytes (.fvar v))).isSome

/-- What a goal is made of, also behind the names in it: whether that is two or more input bytes and nothing else, without
products that mix them, and how many two-way choices there are. -/
def onlyBytes (g : MVarId) : MetaM (Bool × Nat) := g.withContext do
  let byte (x : Expr) : MetaM Bool := do return ((← instantiateMVars (← inferType x)).app1? ``BitVec).bind numOf? == some 8
  let mut defs : Std.HashMap FVarId Expr := {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some (_, x, v) := (← instantiateMVars d.type).app3? ``Eq then
      if x.isFVar && !v.containsFVar x.fvarId! then defs := defs.insert x.fvarId! v
  let goal ← instantiateMVars (← g.getType)
  let mut names : Std.HashSet FVarId := {}
  for d in ← getLCtx do unless ← byte d.toExpr do names := names.insert d.fvarId
  let product := mixedProduct fun x => !names.contains x.fvarId!
  if product goal then return (false, 0)
  let mut found := choices goal {} {}
  let mut seen : Std.HashSet FVarId := {}
  let mut todo := (collectFVars {} goal).fvarIds.toList
  let mut n := 0
  while !todo.isEmpty do
    let x :: rest := todo | break
    todo := rest
    if seen.contains x then continue
    seen := seen.insert x
    if ← byte (.fvar x) then n := n + 1
    else if let some v := defs[x]? then
      if product v then return (false, 0)
      found := choices v found.1 found.2
      todo := (collectFVars {} v).fvarIds.toList ++ todo
    else return (false, 0)
  return (n ≥ 2, found.2.size)

/-- Close a goal about two or more bytes by the few values that matter of each (`ContractClass.lean`). It says no at once
if the goal speaks of anything else. -/
elab "contract_classes" : tactic => do
  let g ← getMainGoal
  unless (← onlyBytes g).1 do throwError "contract_classes: not about two or more bytes"
  let g ← writeOut g
  g.withContext do
    let goal ← instantiateMVars (← g.getType)
    let ys := (collectFVars {} goal).fvarIds.map Expr.fvar
    let (cx, facts) ← leafCx
    let used := facts.filter fun (t, _) => t.hasFVar && !t.hasAnyFVar fun f => !ys.any (· == .fvar f)
    let P := used.foldr (fun (t, _) p => .forallE `f t p .default) goal
    let pf ← byClasses cx ys P tableLimit
    g.assign (mkAppN pf (used.map (·.2)))
  replaceMainGoal []

/-- Close equations about words that are computed from products, in the normal form of
[`ContractFloor`](ContractFloor.lean). Goals with the same names share their normal forms. The rest of the goals stay. -/
syntax "contract_floor" (&"carries")? : tactic
elab_rules : tactic | `(tactic| contract_floor $[carries%$carries]?) => do
  let mut st : Floor.FSt := {}
  let mut seen : Option (Array FVarId) := none
  let mut facts : Array (Expr × Expr) := #[]
  let mut left : List MVarId := []
  for g in ← getGoals do
    let (r, st', facts') ← g.withContext do
      let vars := (← getLCtx).getFVarIds
      let mut st := st
      let mut facts := facts
      if seen != some vars then
        let (cx, all) ← leafCx
        let mut names : Std.HashMap Expr (Expr × Expr) := {}
        for (t, h) in all do
          if let some (_, x, v) := t.app3? ``Eq then
            if x.isFVar && !v.containsFVar x.fvarId! && !names.contains x then names := names.insert x (v, h)
        facts := all.filter fun (t, _) => !((t.app3? ``Eq).any fun (_, x, _) => names.contains x) && Floor.wide {} t
        st := { names, upper := fun e => do
          let (r, _) ← ((do try pure (some (← ub e)) catch _ => pure none : M _).run cx).run {}
          let some (m, h) := r | return none
          if m = 0 then return none
          return some (m - 1, mkAppN (.const ``Floor.lt_hi []) #[e, lit m, lit (m - 1), h, reflTrue]) }
      let goal ← instantiateMVars (← g.getType)
      unless goal.isAppOfArity ``Eq 3 && goal.getArg! 0 == nat && Floor.wide st.names goal do return (false, st, facts)
      let again : MetaM Bool := do
        -- the second try, with `carries` only: the carry of a sum as a quotient, which the first reading leaves as a comparison
        if carries.isNone then return false
        try
          let (r, _) ← (Floor.close goal facts).run { names := st.names, upper := st.upper, carry := true }
          let some h := r | return false
          g.assign (← addTheorem goal h)
          trace[RV2Lean.contract] "a leaf closed with carries as quotients"
          return true
        catch _ => return false
      try
        let (r, st') ← (Floor.close goal facts).run st
        let some h := r | return (← again, st', facts)
        g.assign (← addTheorem goal h)
        return (true, st', facts)
      catch ex =>
        trace[RV2Lean.floor] "contract_floor: {ex.toMessageData}"
        return (← again, st, facts)
    seen := some (← g.withContext do return (← getLCtx).getFVarIds)
    st := st'
    facts := facts'
    unless r do left := g :: left
  setGoals left.reverse

/-! ## Short words of bit operations

A contract may hand a word of at most 32 bits to a function that no rule here opens, such as one step of a checksum.
If the word is built from XOR, AND, OR, shifts and cuts of the inputs, it is rewritten as four bytes. A path fact that
fixes one of these bytes, such as the index of a table that the run split on, puts a constant there. What is left
often depends on one byte only, and `contract_table` checks it. -/

/-- A `BitVec` term in the words of the run: a number `t` and a proof of `a.toNat = t`. XOR, AND, OR, shifts by a
constant, cuts and constants are followed; anything else is its own number. -/
partial def wordOf (a : Expr) : MetaM (Option (Expr × Expr)) := do
  let ty ← whnfR (← inferType a)
  let some wE := ty.app1? ``BitVec | return none
  let toNat := mkApp2 (.const ``BitVec.toNat []) wE a
  let leaf : Option (Expr × Expr) := some (toNat, reflNat toNat)
  let some w := numOf? wE | return leaf
  let two (op : String) : MetaM (Option (Expr × Expr)) := do
    let x := a.getArg! 4
    let y := a.getArg! 5
    let some (tx, hx) ← wordOf x | return none
    let some (ty, hy) ← wordOf y | return none
    return some (v2 op tx ty, lem s!"bv_{op}" #[wE, x, y, tx, ty, hx, hy])
  match a.getAppFn.constName?, a.getAppNumArgs with
  | some ``HXor.hXor, 6 => two "xor"
  | some ``HAnd.hAnd, 6 => two "and"
  | some ``HOr.hOr, 6 => two "or"
  | some ``HShiftLeft.hShiftLeft, 6 =>
    let some n := numOf? (a.getArg! 5) | return leaf
    unless n < 32 && w ≤ 32 && (← inferType (a.getArg! 5)) == nat do return leaf
    let some (tx, hx) ← wordOf (a.getArg! 4) | return none
    let m := lit (2 ^ w)
    return some (modN (v2 "shl" tx (lit n)) m, lem "bv_shl" #[wE, a.getArg! 4, a.getArg! 5, tx, m, hx, reflTrue])
  | some ``HShiftRight.hShiftRight, 6 =>
    let some n := numOf? (a.getArg! 5) | return leaf
    unless n < 32 && (← inferType (a.getArg! 5)) == nat do return leaf
    let some (tx, hx) ← wordOf (a.getArg! 4) | return none
    return some (v2 "shr" tx (lit n), lem "bv_shr" #[wE, a.getArg! 4, a.getArg! 5, tx, hx, reflTrue])
  | some ``BitVec.setWidth, 3 =>
    let some v := numOf? (a.getArg! 1) | return leaf
    let some (tx, hx) ← wordOf (a.getArg! 2) | return none
    let m := lit (2 ^ v)
    return some (modN tx m, lem "bv_width" #[a.getArg! 0, a.getArg! 1, a.getArg! 2, tx, m, hx, reflNat m])
  | some ``BitVec.ofNat, 2 =>
    let some n := numOf? (a.getArg! 1) | return leaf
    let m := lit (n % 2 ^ w)
    return some (m, lem "bv_lit" #[wE, a.getArg! 1, m, reflNat m])
  | some ``OfNat.ofNat, 3 =>
    let some n := numOf? (a.getArg! 1) | return leaf
    let m := lit (n % 2 ^ w)
    return some (m, hinted (eqNat toNat m) (reflNat m))
  | _, _ => return leaf

def trans (a b c h k : Expr) : Expr := lem "trans3" #[a, b, c, h, k]

/-- A number below `2 ^ 32` as four bytes, with a proof of `x = V.cat ..`. Bit operations go byte by byte, and the two
operands of each byte are put in one order, so that the same byte is the same term wherever it comes from. -/
partial def bytesOf (x : Expr) : M (Option (Array Expr × Expr)) := do
  let cat (b : Array Expr) := cat4 b[0]! b[1]! b[2]! b[3]!
  let z := lit 0
  if let some (a, b, c, d) := isCat x then return some (#[a, b, c, d], reflNat x)
  if let some n := litOf? x then
    unless n < two32 do return none
    let b := #[lit (n % 256), lit (n / 256 % 256), lit (n / 65536 % 256), lit (n / 16777216 % 256)]
    return some (b, hinted (eqNat x (cat b)) (reflNat x))
  for op in ["xor", "and", "or"] do
    if let some (p, q) := isV op x then
      let some (bp, hp) ← bytesOf p | return none
      let some (bq, hq) ← bytesOf q | return none
      let mut bs := #[]
      let mut hs := #[]
      for j in [0:4] do
        let u := v2 op bp[j]! bq[j]!
        let sw := bq[j]!.lt bp[j]!
        let (l, r) := if sw then (bq[j]!, bp[j]!) else (bp[j]!, bq[j]!)
        let (v, h) := chain u (v2 op l r) (if sw then some (lem s!"{op}_swap" #[bp[j]!, bq[j]!]) else none) (← norm op l r)
        bs := bs.push v
        hs := hs.push (h.getD (reflNat u))
      let f := Expr.const (vn op) []
      let m1 := mkApp2 f (cat bp) (cat bq)
      let m2 := cat4 (v2 op bp[0]! bq[0]!) (v2 op bp[1]! bq[1]!) (v2 op bp[2]! bq[2]!) (v2 op bp[3]! bq[3]!)
      let e1 := lem "two" #[f, p, q, cat bp, cat bq, hp, hq]
      let e2 := lem s!"{op}_cat" (bp ++ bq)
      let e3 := lem "four" (#[v2 op bp[0]! bq[0]!, v2 op bp[1]! bq[1]!, v2 op bp[2]! bq[2]!, v2 op bp[3]! bq[3]!] ++ bs ++ hs)
      return some (bs, trans x m1 (cat bs) e1 (trans m1 m2 (cat bs) e2 e3))
  for (op, l) in [("shl", "shl"), ("shr", "shr")] do
    if let some (p, ke) := isV op x then
      if let some k := litOf? ke then
        if k == 8 || k == 16 || k == 24 then
          let some (b, hp) ← bytesOf p | return none
          let s := if op == "shl" then (if k == 8 then #[z, b[0]!, b[1]!, b[2]!] else if k == 16 then #[z, z, b[0]!, b[1]!] else #[z, z, z, b[0]!])
            else (if k == 8 then #[b[1]!, b[2]!, b[3]!, z] else if k == 16 then #[b[2]!, b[3]!, z, z] else #[b[3]!, z, z, z])
          let f := Expr.const (vn op) []
          let m := mkApp2 f (cat b) ke
          return some (s, trans x m (cat s) (lem "two" #[f, p, ke, cat b, ke, hp, reflNat ke]) (lem s!"{l}{k}" b))
  -- one byte of a word, as the run writes the low byte of a value that it masks
  if let some (p, ke) := isV "byte" x then
    if let some k := litOf? ke then
      if k < 4 then
        let some (b, hp) ← bytesOf p | return none
        let s := #[b[k]!, z, z, z]
        let f := Expr.const (vn "byte") []
        let m := mkApp2 f (cat b) ke
        return some (s, trans x m (cat s) (lem "two" #[f, p, ke, cat b, ke, hp, reflNat ke]) (lem s!"byte_of_cat{k}" b))
  if x.isAppOfArity ``HMod.hMod 6 then
    if let some m := litOf? (x.getArg! 5) then
      let name := if m == 256 then some "cat_mod8" else if m == 65536 then some "cat_mod16" else if m == 16777216 then some "cat_mod24"
        else if m == two32 then some "cat_mod32" else none
      if let some name := name then
        let p := x.getArg! 4
        let some (b, hp) ← bytesOf p | return none
        let s := if m == 256 then #[b[0]!, z, z, z] else if m == 65536 then #[b[0]!, b[1]!, z, z] else if m == 16777216 then #[b[0]!, b[1]!, b[2]!, z] else b
        let mid := modN (cat b) (x.getArg! 5)
        return some (s, trans x mid (cat s) (lem "mod_congr" #[p, cat b, x.getArg! 5, hp]) (lem name b))
  -- any other number, by its bound
  if let some h ← below x 256 then return some (#[x, z, z, z], lem "to_cat" #[x, h])
  let some h ← below x two32 | return none
  let mut bs := #[]
  let mut hs := #[]
  for j in [0:4] do
    let (v, k) ← norm "byte" x (lit j)
    bs := bs.push v
    hs := hs.push (k.getD (reflNat (v2 "byte" x (lit j))))
  let raw := #[v2 "byte" x (lit 0), v2 "byte" x (lit 1), v2 "byte" x (lit 2), v2 "byte" x (lit 3)]
  return some (bs, trans x (cat raw) (cat bs) (symNat (cat raw) x (lem "cat_bytes" #[x, h])) (lem "four" (raw ++ bs ++ hs)))

/-- Short words built from bit operations that sit where no rule looks, such as the argument of a function of the contract. -/
partial def wordTerms (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  if e.hasLooseBVars then
    match e with
    | .app f a => return ← wordTerms a (← wordTerms f acc)
    | _ => return acc
  let op := match e.getAppFn.constName?, e.getAppNumArgs with
    | some ``HXor.hXor, 6 | some ``HAnd.hAnd, 6 | some ``HOr.hOr, 6 | some ``HShiftLeft.hShiftLeft, 6 | some ``HShiftRight.hShiftRight, 6 => true
    | _, _ => false
  if op && e.hasFVar then
    if let some w := ((← whnfR (← inferType e)).app1? ``BitVec).bind numOf? then
      if w ≤ 32 then return if acc.contains e then acc else acc.push e
  match e with
  | .app f a => wordTerms a (← wordTerms f acc)
  | .mdata _ b => wordTerms b acc
  | _ => return acc

/-- Rewrite short words of bit operations as four bytes each, and use the path facts that fix a byte. -/
elab "contract_words" : tactic => do
  let g ← getMainGoal
  let g' ← g.withContext do
    let goal ← instantiateMVars (← g.getType)
    let (cx, facts) ← leafCx
    let cat (b : Array Expr) := cat4 b[0]! b[1]! b[2]! b[3]!
    let mut eqs : Array Expr := #[]
    for a in ← wordTerms goal #[] do
      let some (t, ha) ← wordOf a | continue
      let (r, _) ← ((do
        let some (bs, hb) ← bytesOf t | do trace[RV2Lean.contract] "no bytes for {t}"; return none
        -- bytes that a fact fixes, modulo 256, which is all that a byte of a word shows
        let mut fixed : Array (Expr × Nat × Expr) := #[]
        for (ft, fh) in facts do
          let some (_, l, ke) := ft.app3? ``Eq | continue
          let some k := litOf? ke | continue
          unless l.hasFVar && (l.getAppFn.constName?.map (·.getPrefix)) == some `RV2Lean.Contract.V do continue
          let some (fb, hl) ← bytesOf l | continue
          let whole := trans (cat fb) l ke (symNat l (cat fb) hl) fh
          for j in [0:4] do
            if (litOf? fb[j]!).isNone then
              let v := k / 256 ^ j % 256
              fixed := fixed.push (fb[j]!, v, lem s!"fact_byte{j}" #[fb[0]!, fb[1]!, fb[2]!, fb[3]!, ke, lit v, whole, reflNat (lit v)])
        let mut out := #[]
        let mut hs := #[]
        let mut used := false
        for j in [0:4] do
          match fixed.find? (·.1 == bs[j]!) with
          | some (_, v, h) => out := out.push (lit v); hs := hs.push h; used := true
          | none => out := out.push bs[j]!; hs := hs.push (reflNat (modN bs[j]! (lit 256)))
        unless used do
          trace[RV2Lean.contract] "no fact fixes a byte of {bs}; facts fix {fixed.map (·.1)}"
          return none
        let (n, hn) ← normCat out[0]! out[1]! out[2]! out[3]!
        let e := chain (cat bs) (cat out) (some (lem "cat_fix" (bs ++ out ++ hs))) (n, hn)
        return some (e.1, trans t (cat bs) e.1 hb (e.2.getD (reflNat (cat bs)))) : M _).run cx).run {}
      let some (n, hn) := r | continue
      let wE := (← whnfR (← inferType a)).appArg!
      let toNat := mkApp2 (.const ``BitVec.toNat []) wE a
      let pf := lem "bv_named" #[wE, a, n, trans toNat t n ha hn]
      -- a mistake in the terms above must show here, not in the kernel at the end
      try Meta.check pf catch ex => trace[RV2Lean.contract] "a rewrite of {a} doesn't check: {ex.toMessageData}"; continue
      eqs := eqs.push pf
    if eqs.isEmpty then throwError "contract_words: no short word that a fact fixes a byte of"
    let some g' ← rewriteAll g eqs | throwError "contract_words: closed"
    return g'
  replaceMainGoal [g']

/-- The last rules of a leaf: `contract_arith`, and only if it leaves the goal open, the bytes of short words and then the
table. So a leaf that closed before this rule existed closes by the same rule as before. If both fail, the error is the
one of `contract_arith`, as it was. -/
elab "contract_last" : tactic => do
  let s ← saveState
  try evalTactic (← `(tactic| contract_arith))
  catch e =>
    s.restore
    try
      evalTactic (← `(tactic| (contract_words; contract_table)))
      trace[RV2Lean.contract] "a leaf closed by the bytes of a short word"
    catch _ =>
      s.restore
      throw e

/-! ## Regions that a loop has filled

Their length may be any number, so two lists are compared byte by byte, at an index that stands for all. -/

/-- Powers of 256 with an exponent that isn't a number, as in the bytes of a word stored at an unknown place. -/
partial def bytePowers (e : Expr) (acc : Std.HashSet Expr) : Std.HashSet Expr := Id.run do
  match e with
  | .app f a =>
    let acc := if e.isAppOfArity ``HPow.hPow 6 && !e.hasLooseBVars && numOf? (e.getArg! 4) == some 256 && (numOf? a).isNone then acc.insert e else acc
    return bytePowers a (bytePowers f acc)
  | .lam _ t b _ | .forallE _ t b _ => return bytePowers b (bytePowers t acc)
  | .mdata _ e | .proj _ _ e => return bytePowers e acc
  | _ => return acc

/-- Which byte of a word is meant, where the facts settle it. -/
elab "contract_power" : tactic => do
  let g ← getMainGoal
  let hs ← g.withContext do
    let ts := (bytePowers (← instantiateMVars (← g.getType)) {}).toArray
    if ts.isEmpty then return #[]
    let (cx, facts) ← leafCx
    let mut out : Array Expr := #[]
    for t in ts do
      for q in [0:4] do
        if let some h ← settle cx facts (eqNat t.appArg! (numeral q)) then
          out := out.push (← mkCongrArg t.appFn! (mkApp2 (.const ``id [0]) (eqNat t.appArg! (numeral q)) h))
          break
    return out
  unless hs.isEmpty do
    match ← g.withContext (rewriteAll g hs) with
    | some g => replaceMainGoal [g]
    | none => replaceMainGoal []

/-- The byte at the place of the first 0 is 0. -/
elab "contract_first" : tactic => do
  let g ← getMainGoal
  let hs ← g.withContext do
    let mut firsts : Array Expr := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if let some e := d.type.find? fun e => e.isAppOfArity ``List.idxOf 4 && !e.hasLooseBVars then
        unless firsts.contains e do firsts := firsts.push e
    if firsts.isEmpty then return #[]
    let (cx, facts) ← leafCx
    let mut out : Array Expr := #[]
    for t in elemTerms (← instantiateMVars (← g.getType)) {} do
      let q := (t.getArg! 1).getAppArgs
      let (l, i) := (q[5]!, q[6]!)
      let some idx := firsts.find? (·.appArg! == l) | continue
      let some h ← settle cx facts (eqNat i idx) | continue
      let len := mkApp2 (.const ``List.length [0]) (mkApp (.const ``BitVec []) (numeral 8)) l
      let some k ← settle cx facts (ltN i len) | continue
      let pf := mkAppN (.const ``idx_at []) #[l, i, h, k]
      out := out.push (mkApp2 (.const ``id [0]) (← mkEq t (toExpr (0 : BitVec 8))) pf)
    return out
  unless hs.isEmpty do
    match ← g.withContext (rewriteAll g hs) with
    | some g => replaceMainGoal [g]
    | none => replaceMainGoal []

/-- Write equal places of a list in one way. -/
elab "contract_index" : tactic => do
  let g ← getMainGoal
  let hs ← g.withContext do
    let ts := (elemTerms (← instantiateMVars (← g.getType)) {}).toArray
    if ts.size < 2 then return #[]
    let (cx, facts) ← leafCx
    let mut kept : Array (Expr × Expr) := #[]
    let mut out : Array Expr := #[]
    for t in ts do
      let q := (t.getArg! 1).getAppArgs
      let (l, i) := (q[5]!, q[6]!)
      let mut same := false
      for (l', i') in kept do
        if !same && l == l' && i != i' then
          if let some h ← settle cx facts (eqNat i i') then
            let at' ← withLocalDeclD `j nat fun j => do
              mkLambdaFVars #[j] (mkAppN t.getAppFn (t.getAppArgs.set! 1 (mkAppN (t.getArg! 1).getAppFn (q.set! 6 j))))
            let e ← mkCongrArg at' (mkApp2 (.const ``id [0]) (eqNat i i') h)
            out := out.push (mkApp2 (.const ``id [0]) (← mkEq t (at'.beta #[i'])) e)
            same := true
      unless same do kept := kept.push (l, i)
    return out
  unless hs.isEmpty do
    match ← g.withContext (rewriteAll g hs) with
    | some g => replaceMainGoal [g]
    | none => replaceMainGoal []

/-- The parts of a condition. -/
partial def condParts (c : Expr) : List Expr :=
  if c.isAppOfArity ``And 2 then condParts (c.getArg! 0) ++ condParts (c.getArg! 1) else [c]

/-- Resolve the conditionals of a goal from the outside. Only the condition that comes first is looked at: the facts decide it, or
the goal is split on the first of its parts that they leave open. Conditions in a branch that isn't taken are never asked about, and
each split makes the later questions easier. At most `n` splits on one way. -/
partial def outerIte (g : MVarId) (n : Nat) : MetaM (List MVarId) := g.withContext do
  let (cx, facts) ← leafCx
  let rec go (g : MVarId) : MetaM (List MVarId) := do
    let t ← instantiateMVars (← g.getType)
    let some e := t.find? fun e => e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars && !(e.getArg! 2).hasLooseBVars | return [g]
    let mut hs : Array Expr := #[]
    let mut opened : Option Expr := none
    for c in condParts (e.getArg! 1) do
      if let some h ← settle cx facts c then hs := hs.push (← mkAppM ``eq_true #[h])
      else if let some h ← settle cx facts (mkApp (.const ``Not []) c) then
        hs := #[← mkAppM ``eq_false #[h]]
        opened := none
        break
      else if opened.isNone then opened := some c
    if let some c := opened then
      if n == 0 then return [g]
      -- "the index is `k`", in the forms `j = k` and `j - k = 0`: a list of single bytes asks this for one `k` after the other.
      -- One bound takes the place of all the answers "no", as each of them would double the work of `omega`.
      if let some (j, k) := place? c then
        let (yes, no) ← g.byCases (eqNat j (numeral k)) `at
        let mut out := []
        let (_, y) ← substCore yes.mvarId yes.fvarId (symm := false) (tryToSkip := true)
        if let some y ← tidy y #[] (arith := true) then out ← outerIte y (n - 1)
        let next ← no.mvarId.withContext do
          let (cx, facts) ← leafCx
          let some h ← settle cx facts (ltN (numeral k) j) | return no.mvarId
          let mut old := #[no.fvarId]
          for d in ← getLCtx do
            if let some (_, _, a, b) := (← instantiateMVars d.type).app4? ``LT.lt then
              if b == j && (numOf? a).any (· < k) then old := old.push d.fvarId
          let (_, next) ← (← no.mvarId.assert `low (ltN (numeral k) j) h).intro1P
          next.tryClearMany old
        if next == no.mvarId then
          let some next ← no.mvarId.withContext (do tidy no.mvarId #[← mkAppM ``eq_false #[.fvar no.fvarId]]) | return out
          return out ++ (← outerIte next (n - 1))
        return out ++ (← outerIte next (n - 1))
      let (yes, no) ← g.byCases c `at
      let mut out := []
      for (s, l) in [(yes, ``eq_true), (no, ``eq_false)] do
        let next ← s.mvarId.withContext (do tidy s.mvarId #[← mkAppM l #[.fvar s.fvarId]])
        if let some next := next then out := out ++ (← outerIte next (n - 1))
      return out
    match ← tidy g hs with
    | some g => if (← instantiateMVars (← g.getType)) == t then return [g] else go g
    | none => return []
  -- conditions that are `True` or `False` as they stand
  match ← tidy g #[] with
  | some g => go g
  | none => return []
where
  place? (c : Expr) : Option (Expr × Nat) := do
    let (ty, a, b) ← c.app3? ``Eq
    guard (ty == nat)
    let k ← numOf? b
    if a.isFVar then return (a, k)
    guard (k == 0 && a.isAppOfArity ``HSub.hSub 6 && (a.getArg! 4).isFVar)
    return (a.getArg! 4, ← numOf? (a.getArg! 5))
  tidy (g : MVarId) (hs : Array Expr) (arith := false) : MetaM (Option MVarId) := do
    let mut thms : SimpTheorems := {}
    for h in hs, i in [0:hs.size] do thms ← thms.add (.other (.mkSimple s!"eq{i}")) #[] h
    for l in [``not_true_eq_false, ``not_false_eq_true, ``true_and, ``and_true, ``false_and, ``and_false, ``if_true, ``if_false] do
      thms ← thms.addConst l
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let arithmetic ← if arith then pure #[← Simp.getSimprocs] else pure #[]
    return (← simpTarget g ctx (simprocs := arithmetic)).1

elab "contract_outer" : tactic => do
  let g ← getMainGoal
  replaceMainGoal (← outerIte g 40)

theorem N.map_at (l : List (BitVec 8)) (f : BitVec 8 → BitVec 8) (j : Nat) :
    (l.map f)[j]?.getD 0#8 = if j < l.length then f (l[j]?.getD 0#8) else 0#8 := by
  rw [List.getElem?_map]
  by_cases h : j < l.length <;> simp [h]

/-- A list that gives byte `j` by a formula in `j`. -/
theorem N.range_at (n : Nat) (f : Nat → BitVec 8) (j : Nat) :
    ((List.range n).map f)[j]?.getD 0#8 = if j < n then f j else 0#8 := by
  rw [List.getElem?_map]
  by_cases h : j < n <;> simp [h]

theorem N.bytes_ext {a b : List (BitVec 8)} (h : a.length = b.length)
    (e : ∀ j, j < a.length → a[j]?.getD 0#8 = b[j]?.getD 0#8) : a = b := by
  apply List.ext_getElem h
  intro j h1 h2
  have := e j h1
  rwa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this

/-- One byte of a filled region against one byte of the list that the contract asks for: conditionals from the outside, one at a time. -/
macro "contract_byte_outer" : tactic => `(tactic| (
  simp only [fill, over, gen, V.sel, BitVec.ofNat_eq_ofNat, List.getElem?_append, List.getElem?_replicate, List.getElem?_drop, List.getElem?_take, N.map_at, N.range_at, List.getElem?_dropLast, List.length_dropLast, List.getElem?_cons, List.getElem?_nil,
    List.length_append, List.length_replicate, List.length_drop, List.length_take, List.length_map, List.length_range, List.length_cons, List.length_nil,
    List.cons_append, List.nil_append, List.getD_eq_getElem?_getD, Nat.sub_sub, Nat.reduceAdd]
  contract_outer
  all_goals (repeat' split)
  all_goals (try (simp only [N.map_at, N.range_at]; repeat' split))
  all_goals contract_power
  all_goals (try simp only [Option.getD_some, Option.getD_none, BitVec.ofNat_toNat, BitVec.setWidth_eq])
  all_goals contract_index
  all_goals contract_first
  all_goals (first
    | rfl
    | (refine BitVec.eq_of_toNat_eq ?_; try simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub,
         BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_not]
       first | contract_near | contract_table | contract_last))))

/-- The same with all conditionals split at once, each condition being decided first where the facts do. -/
macro "contract_byte_split" : tactic => `(tactic| (
  simp only [fill, over, gen, V.sel, BitVec.ofNat_eq_ofNat, List.getElem?_append, List.getElem?_replicate, List.getElem?_drop, List.getElem?_take, N.map_at, N.range_at, List.getElem?_cons, List.getElem?_nil,
    List.length_append, List.length_replicate, List.length_drop, List.length_take, List.length_map, List.length_range, List.length_cons, List.length_nil,
    List.cons_append, List.nil_append, List.getD_eq_getElem?_getD]
  contract_ite
  all_goals (repeat' split)
  all_goals (try (simp only [N.map_at, N.range_at]; repeat' split))
  all_goals contract_power
  all_goals (try simp only [Option.getD_some, Option.getD_none, BitVec.ofNat_toNat, BitVec.setWidth_eq])
  all_goals contract_index
  all_goals (first
    | rfl
    | (refine BitVec.eq_of_toNat_eq ?_; try simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub,
         BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_not]
       first | contract_near | contract_table | contract_last))))

/-- `contract_byte_outer`, and `contract_byte_split` on the goal as it was if that fails or leaves a goal open. Limits of depth and
heartbeats count as a failure too. The error is the one of the second way. -/
elab "contract_byte" : tactic => do
  let s ← saveState
  let done ← tryCatchRuntimeEx
    (do Tactic.withoutRecover (evalTactic (← `(tactic| (contract_byte_outer; done)))); return true)
    (fun _ => return false)
  unless done do
    s.restore
    trace[RV2Lean.contract] "one byte of a list: all conditionals at once"
    evalTactic (← `(tactic| contract_byte_split))

/-- Drop hypotheses that say nothing new: `True`, copies, and conjunctions whose parts are there one by one. -/
def dropCopies (g : MVarId) : MetaM MVarId := g.withContext do
  let mut seen : Std.HashSet Expr := {}
  let mut all : Array (FVarId × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if ← isProp t then all := all.push (d.fvarId, t)
  for (_, t) in all do unless t.isAppOf ``And do seen := seen.insert t
  let mut kept : Std.HashSet Expr := {}
  let mut g := g
  for (h, t) in all do
    let copy ← if t.isConstOf ``True || kept.contains t then pure true
      else if t.isAppOf ``And then return' (← parts t (.fvar h)) seen
      else pure false
    if copy then g ← g.tryClear h else kept := kept.insert t
  return g
where
  return' (ps : Array (Expr × Expr)) (seen : Std.HashSet Expr) : MetaM Bool := return ps.all fun (t, _) => seen.contains t

/-- One equation between a filled region and a list without conditionals. -/
def filledOne : TacticM Unit := do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  let some (_, a, b) := t.app3? ``Eq | return
  if a.isAppOf ``mout then evalTactic (← `(tactic| refine mout_ext ?_ ?_))
  else if b.isAppOf ``mout then evalTactic (← `(tactic| refine Eq.symm (mout_ext ?_ ?_)))
  else return
  let g :: rest ← getGoals | return
  let h :: rest := rest | return
  setGoals [g]
  evalTactic (← `(tactic| (try simp only [List.length_append, List.length_replicate, List.length_drop, List.length_take, List.length_map, List.length_range, List.length_reverse, List.length_cons, List.length_nil, List.length_dropLast, mout_length])))
  unless (← getUnsolvedGoals).isEmpty do evalTactic (← `(tactic| first | contract_near | contract_last))
  setGoals [h]
  let (j, h) ← h.intro `j
  let (_, h) ← h.intro `hj
  -- one goal for each place with a value of its own, and one for all others
  let mut h := h
  let mut places : Array (Nat × FVarId) := #[]
  for _ in [0:300] do
    let t := (← instantiateMVars (← h.getType)).headBeta
    let own := t.find? fun e => e.isAppOfArity ``ite 5 && (match (e.getArg! 1).app3? ``Eq with
      | some (_, a, b) => a == .fvar j && (numOf? b).isSome
      | none => false)
    let some own := own | break
    let (yes, no) ← h.byCases (own.getArg! 1) `at
    places := places.push ((numOf? ((own.getArg! 1).getArg! 2)).get!, no.fvarId)
    setGoals [← subst yes.mvarId yes.fvarId]
    evalTactic (← `(tactic| (simp only [↓reduceIte]; contract_byte)))
    unless (← getUnsolvedGoals).isEmpty do throwError "contract_filled: open"
    let some next ← no.mvarId.withContext (do rewriteAll no.mvarId #[← mkAppM ``eq_false #[.fvar no.fvarId]]) | throwError "contract_filled: a place"
    setGoals [next]
    evalTactic (← `(tactic| simp only [↓reduceIte]))
    let [next] ← getUnsolvedGoals | throwError "contract_filled: a place"
    h := next
  -- behind the first `k` places the index is `m + k`, and the lists lose their first `k` members
  let k := places.size
  if k > 0 && places.all (·.1 < k) then
    let low := leN (numeral k) (.fvar j)
    let pf? ← h.withContext do
      let (cx, _) ← leafCx
      settle cx (← places.mapM fun (_, f) => do return (← f.getType, .fvar f)) low
    if let some pf := pf? then
      let (_, h') ← (← h.assert `low low pf).intro1P
      let mut h' := h'
      for (_, f) in places do h' ← h'.tryClear f
      setGoals [h']
      let (m, l) := (mkIdent `m, mkIdent `low)
      evalTactic (← `(tactic| (obtain ⟨$m, rfl⟩ := Nat.exists_eq_add_of_le' $l; clear $l; try simp only [List.cons_append, List.getElem?_cons_succ])))
      h ← getMainGoal
  setGoals [h]
  evalTactic (← `(tactic| contract_byte))
  setGoals ((← getUnsolvedGoals) ++ rest)

/-- Compare a region that a loop has filled per byte. Other goals stay as they are. A contract with cases leaves `c → ..` for each
case, or a list that a condition chooses: the conditions come first. -/
elab "contract_filled" : tactic => do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  unless (t.getForallBody.app3? ``Eq).any fun (_, a, b) => a.isAppOf ``mout || b.isAppOf ``mout do return
  evalTactic (← `(tactic| intros))
  replaceMainGoal [← dropCopies (← getMainGoal)]
  evalTactic (← `(tactic| contract_ite))
  unless (← getUnsolvedGoals).isEmpty do evalTactic (← `(tactic| all_goals (repeat' split)))
  let mut left := []
  for g in ← getUnsolvedGoals do
    setGoals [g]
    filledOne
    left := left ++ (← getUnsolvedGoals)
  setGoals left

/-- `contract_last`, and if that leaves an equation between lists of bytes open, one byte at an index that stands for all. A
path that doesn't enter a loop leaves such an equation about the region as it was. The error is the one of `contract_last`. -/
elab "contract_final" : tactic => do
  let s ← saveState
  try evalTactic (← `(tactic| contract_last))
  catch e =>
    s.restore
    if (← instantiateMVars (← (← getMainGoal).getType)).consumeMData.isArrow then evalTactic (← `(tactic| intros))
    let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
    unless (t.app3? ``Eq).any fun (ty, _, _) => ty.isAppOfArity ``List 1 && ty.appArg!.isAppOfArity ``BitVec 1 do throw e
    try
      evalTactic (← `(tactic| (refine N.bytes_ext ?_ ?_
                               · (try simp only [List.length_append, List.length_replicate, List.length_drop, List.length_take, List.length_map, List.length_range, List.length_cons, List.length_nil, List.length_dropLast])
                                 first | done | contract_near | contract_last
                               · intro j hj; contract_byte)))
      trace[RV2Lean.contract] "a leaf closed by one byte of a list"
    catch _ =>
      s.restore
      throw e

/-- The shape of lists and words in a goal without conditionals. -/
syntax "contract_tidy" : tactic
macro_rules
  | `(tactic| contract_tidy) => `(tactic| (
      all_goals (try (contract_strings; simp [CC2Lean.splice, BitVec.toNat_eq]))
      all_goals (try simp only [List.cons_append, List.nil_append, List.append_nil, List.length_cons, List.length_nil,
        Nat.zero_add, Nat.reduceAdd, List.drop_succ_cons, List.drop_zero, List.cons.injEq, true_and, and_true])
      all_goals (repeat' apply And.intro)
      all_goals (try (refine BitVec.eq_of_toNat_eq ?_; try simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_add]))))

/-- What is done with a goal whose conditionals are split: the shape of lists and words, and then the rules. The rules
that search with case splits and the rewriting of short words come only with `contract_deep`. -/
syntax "contract_plain" : tactic
syntax "contract_deep" : tactic
macro_rules
  | `(tactic| contract_plain) => `(tactic| (
      contract_tidy
      try contract_floor
      all_goals (first | with_reducible assumption | contract_near | contract_table | (contract_low; contract_table))))
  | `(tactic| contract_deep) => `(tactic| (
      contract_tidy
      try contract_floor
      all_goals (first | with_reducible assumption | contract_near | contract_table | (contract_low; contract_table) | contract_final)))

/-- `contract_plain` on each case of a goal, one case after the other. The first case that stays open is an error, before
the later ones are split. -/
partial def plainCases : TacticM Unit := do
  let s ← saveState
  let split? ← try evalTactic (← `(tactic| split)); pure true catch _ => s.restore; pure false
  if split? then
    for g in ← getUnsolvedGoals do
      setGoals [g]
      plainCases
      unless (← getUnsolvedGoals).isEmpty do throwError "contract_end: open"
    setGoals []
  else evalTactic (← `(tactic| contract_plain))

/-- The end of a leaf. The conditionals of the goal are split and each case goes to the rules. A goal about several bytes may
have far too many cases for that, and few classes. So if one of its cases is left to the rules that search, the whole goal is
first tried by classes. Where the plain rules close all cases, nothing changes. If the goal has so many two-way choices that
they could make more cases than the largest table, the plain rules can be as slow as the search, and classes come before
them. -/
elab "contract_end" : tactic => do
  let mut left : Array MVarId := #[]
  for g in ← getUnsolvedGoals do
    setGoals [g]
    let s ← saveState
    let (bytes, n) ← onlyBytes g
    let attempt (t : TacticM Unit) : TacticM Bool := do
      try
        Term.withoutErrToSorry <| Tactic.withoutRecover t
        return (← getUnsolvedGoals).isEmpty
      catch _ => return false
    let mut done := false
    if bytes then
      if 2 ^ n ≤ tableLimit then
        done ← attempt plainCases
        unless done do s.restore
      unless done do
        done ← attempt (do evalTactic (← `(tactic| contract_classes)))
        unless done do s.restore
    unless done do left := left.push g
  -- the other goals go on together, because `contract_floor` shares its work among them
  setGoals left.toList
  evalTactic (← `(tactic| (all_goals (repeat' split)
                           contract_deep)))

/-- Turn a hypothesis about the input into linear facts, splitting it where the contract matches
on the shape of a region. -/
syntax "contract_facts" "[" ident,* "]" "at" ident : tactic
macro_rules
  | `(tactic| contract_facts [$xs,*] at $h) => `(tactic| (
      simp only [↓decide_eq_true_eq, ↓Bool.and_eq_true, ↓Bool.or_eq_true, $[$xs:ident],*, BitVec.truncate_eq_setWidth, N.toInt32] at $h:ident
      repeat' (first | split at $h:ident | (exfalso; exact Bool.noConfusion $h:ident))
      all_goals contract_shape
      all_goals (try simp [$[$xs:ident],*, BitVec.toNat_eq, N.toInt32, N.le_slice, N.le_none, -List.getD_eq_getElem?_getD] at $h:ident)))

/-- `contract_when_false => tac` runs `tac` if the goal is `False`, the leaf of a path that the premises should exclude, and
`contract_unless_false => tac` if a goal is left and it is not. So such a leaf has its own short route, and its error is its own. -/
elab "contract_when_false" "=>" tac:tacticSeq : tactic => do
  let g :: _ ← getUnsolvedGoals | return
  if (← instantiateMVars (← g.getType)).consumeMData.isConstOf ``False then evalTactic tac
/-- A mark in the leaves of the run by rounds. It says nothing. -/
def marked : MetaM Bool := do
  for d in ← getLCtx do if (← instantiateMVars d.type).isConstOf ``ByRounds then return true
  return false
/-- `contract_by_rounds => tac` runs `tac` in such a leaf, and `contract_unless_rounds => tac` in any other. Nothing happens if no goal is left. -/
elab "contract_by_rounds" "=>" tac:tacticSeq : tactic => do
  let g :: _ ← getUnsolvedGoals | return
  if ← g.withContext marked then evalTactic tac
elab "contract_unless_rounds" "=>" tac:tacticSeq : tactic => do
  let g :: _ ← getUnsolvedGoals | return
  unless ← g.withContext marked do evalTactic tac
elab "contract_unless_false" "=>" tac:tacticSeq : tactic => do
  let g :: _ ← getUnsolvedGoals | return
  unless (← instantiateMVars (← g.getType)).consumeMData.isConstOf ``False do evalTactic tac

/-- Close `False` from a premise with conditionals whose conditions the facts of the path decide, such as "one of the next
`n` values passes the test" against `n` failed tests. The premises with conditionals move into the goal, where `contract_ite`
asks the facts, and what is left must be plainly false. Nothing here searches. -/
elab "contract_refute" : tactic => do
  let g ← getMainGoal
  let ids ← g.withContext do
    let mut ids : Array FVarId := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if (← isProp ty) && (ty.find? (·.isAppOfArity ``ite 5)).isSome then ids := ids.push d.fvarId
    return ids
  -- a premise without conditionals is about the last round itself
  if ids.isEmpty then
    let (pf?, open') ← g.withContext do
      let asks ← roundTool.questions
      let ask (c : Expr) : MetaM (Option Expr) := do
        for q in asks do if let some h ← q c then return some h
        return none
      let mut best := 0
      for d in (← getLCtx).foldl (fun ds d => d :: ds) [] do
        if d.isImplementationDetail then continue
        let t := (← instantiateMVars d.type).consumeMData
        if (t.app3? ``Eq).any (·.2.1.isFVar) || t.isAppOfArity ``LT.lt 4 && (t.getArg! 2).isFVar then continue
        if (RoundMatch.spoken roundTool t).isEmpty then continue
        let (h?, n) ← RoundMatch.against ask t
        if let some h := h? then return (some (Expr.app h d.toExpr), 0)
        -- a premise that offers one case for each round
        if t.isAppOfArity ``Or 2 then best := if best == 0 then n else min best n
      return (none, best)
    roundsLeft.set open'
    if pf?.isNone && (← roundTool.loud) then
      let text := toString (← ppGoal g)
      noteLine fun _ => s!"refute: left {((text.take 3000).toString ++ " .... " ++ (text.drop (text.length - 7000)).toString).replace "\n" " "}"
    let some pf := pf? | throwError "contract_refute: no premise against the tests of the path"
    g.assign pf
    replaceMainGoal []
    return
  let (_, g) ← g.revert ids (preserveOrder := true)
  replaceMainGoal [g]
  evalTactic (← `(tactic| contract_decided))
  -- if conditionals are left, as many more rounds could decide them
  let left := (RoundMatch.pieces (← instantiateMVars (← (← getMainGoal).getType))).filterMap fun p => if (RoundMatch.outer? p).isSome then some (RoundMatch.nested p) else none
  if left.size == ids.size then roundsLeft.set (left.foldl (fun m n => if m == 0 then n else min m n) 0)
  evalTactic (← `(tactic| intros))
  try
    evalTactic (← `(tactic| first | contradiction
                                  | (simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, reduceCtorEq, and_false, false_and] at *; done)))
  catch ex =>
    if (← IO.getEnv "RV2LEAN_NOTES") == some "2" then
      let text : String := toString (← ppGoal (← getMainGoal))
      noteLine fun _ => s!"refute: left {text.replace "\n" " "}"
    throw ex

syntax "contract_leaf" "[" ident,* "]" : tactic
macro_rules
  | `(tactic| contract_leaf [$xs,*]) => `(tactic| (
      intros
      contract_by_rounds =>
        contract_note "start"
        contract_pin
        try simp only [↓decide_eq_true_eq, ↓Bool.and_eq_true, ↓Bool.or_eq_true, $[$xs:ident],*, BitVec.truncate_eq_setWidth, N.toInt32] at *
        try contract_strings
        contract_note "unfolded once"
        -- a remainder inside a product or a sum stays: it is the word of the round before, which has a name. So does a quotient that is cut
        -- into bytes.
        simp [$[$xs:ident],*, BitVec.toNat_eq, N.toInt32, CC2Lean.slice, CC2Lean.splice, CC2Lean.bytes, CC2Lean.le,
          Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
          -Nat.mod_mul_mod, -Nat.mul_mod_mod, -Nat.add_mod_mod, -Nat.mod_add_mod, -Nat.xor_mod_two_eq_one] at *
        try simp only [decide_eq_true_eq] at *
        contract_note "unfolded"
        contract_rounds => (contract_halves; first | with_reducible rfl | (contract_floor carries; done) | contract_near | contract_same_words)
        contract_note "rounds done"
      contract_when_false =>
        contract_opaque
        contract_refute
        done
      contract_unless_false => (
      contract_unless_rounds =>
        contract_pin
        try simp only [↓decide_eq_true_eq, ↓Bool.and_eq_true, ↓Bool.or_eq_true, $[$xs:ident],*, BitVec.truncate_eq_setWidth, N.toInt32] at *
        try contract_strings
        simp [$[$xs:ident],*, BitVec.toNat_eq, N.toInt32, CC2Lean.slice, CC2Lean.splice, CC2Lean.bytes, CC2Lean.le,
          Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.div_div_eq_div_mul] at *
        all_goals (try (contract_range; simp [$[$xs:ident],*, BitVec.toNat_eq, N.toInt32, CC2Lean.slice, CC2Lean.splice, CC2Lean.bytes,
          CC2Lean.le, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.div_div_eq_div_mul]))
      contract_by_rounds =>
        contract_decided
        -- the first conditional that holds has opened a `match` of the contract
        try simp only [↓decide_eq_true_eq, ↓Bool.and_eq_true, ↓Bool.or_eq_true, ↓beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_ofNat, List.cons.injEq,
          Option.isSome_some, true_and, and_true]
        -- what the `match` has brought to light
        contract_rounds => (contract_halves; first | with_reducible rfl | (contract_floor carries; done) | contract_near | contract_same_words)
        contract_opaque
        -- the high word of a product as a quotient, which has its small bound where it is the index of a table
        try simp only [N.mulhu_open] at *
        contract_same
      -- by rounds the tests of the path have decided what they can, and the solver would take the other rounds apart
      contract_unless_rounds =>
        all_goals contract_ite
      contract_note "conditionals asked"
      all_goals (try (contract_strings; simp [CC2Lean.splice, BitVec.toNat_eq]))
      all_goals contract_min
      all_goals contract_slices
      all_goals contract_each
      all_goals contract_sign
      all_goals contract_norm
      all_goals (try simp only [N.as_xor, N.as_and, N.as_or, N.xor8, N.xor16, N.xor32, N.or32, N.and32] at *)
      all_goals contract_mod
      all_goals (repeat' apply And.intro)
      all_goals contract_filled
      contract_note "the rules"
      contract_by_rounds =>
        all_goals (try simp only [N.cat_pair, N.cat_four, N.byte_rest, N.byte_first, N.byte_only, Nat.reducePow])
        contract_shared => contract_end
      contract_end)))
end RV2Lean.Contract.Auto
