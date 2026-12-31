import RV2Lean.ContractTactic

/-! The leaf of a path that ran by rounds ([`ContractFold`](ContractFold.lean)).

Such a leaf knows each named value by an equation over the names of the round before, and the contract speaks about
the same numbers in its own words, nested as deep as there were rounds. No normal form compares the two sides at that
depth. So the words of the contract are matched with the names one round at a time, from the inside. Which term of the
contract is which name, or which pair of names as the two halves of a 64-bit word, is found by computing both on two
made-up inputs. That is only a guess: each match is then proved as an equation by the rules for one round, with the names
of the round before as plain numbers below `2 ^ 32`, and the term is replaced. When nothing is left to match, the
equations of the names are dropped, and the leaf is about one round.

A leaf without names of this kind is left as it is. -/
open Lean Meta Elab Tactic
namespace RV2Lean.Contract.Auto
namespace Rounds

/-- The value of a number term on one input, if every part of it is understood. `at'` gives the unknowns. -/
partial def value (at' : Std.HashMap Expr Nat) (e : Expr) : StateRefT (Std.HashMap Expr (Option Nat)) MetaM (Option Nat) := do
  if let some n := litOf? e then return some n
  if let some n := at'[e]? then return some n
  if let some r := (← get)[e]? then return r
  let r ← go
  modify (·.insert e r)
  return r
where
  holds (p : Expr) : StateRefT (Std.HashMap Expr (Option Nat)) MetaM (Option Bool) := do
    let a := p.getAppArgs
    let two (i j : Nat) (f : Nat → Nat → Bool) : StateRefT (Std.HashMap Expr (Option Nat)) MetaM (Option Bool) := do
      let some x ← value at' a[i]! | return none
      let some y ← value at' a[j]! | return none
      return some (f x y)
    match p.getAppFn.constName?, a.size with
    | some ``True, 0 => return some true
    | some ``False, 0 => return some false
    | some ``Not, 1 => return (← holds a[0]!).map (!·)
    | some ``And, 2 => do
      let some x ← holds a[0]! | return none
      let some y ← holds a[1]! | return none
      return some (x && y)
    | some ``Or, 2 => do
      let some x ← holds a[0]! | return none
      let some y ← holds a[1]! | return none
      return some (x || y)
    | some ``Eq, 3 => if a[0]! == nat then two 1 2 (· == ·) else return none
    | some ``Ne, 3 => if a[0]! == nat then two 1 2 (· != ·) else return none
    | some ``LT.lt, 4 => if a[0]! == nat then two 2 3 (· < ·) else return none
    | some ``LE.le, 4 => if a[0]! == nat then two 2 3 (· ≤ ·) else return none
    | some ``GT.gt, 4 => if a[0]! == nat then two 2 3 (· > ·) else return none
    | some ``GE.ge, 4 => if a[0]! == nat then two 2 3 (· ≥ ·) else return none
    | some ``V.ltu, 2 => two 0 1 (· < ·)
    | some ``V.lts, 2 => two 0 1 fun x y => decide (V.lts x y)
    | _, _ => return none
  go : StateRefT (Std.HashMap Expr (Option Nat)) MetaM (Option Nat) := do
    let a := e.getAppArgs
    let some c := e.getAppFn.constName? | return none
    let bin (f : Nat → Nat → Option Nat) : StateRefT (Std.HashMap Expr (Option Nat)) MetaM (Option Nat) := do
      unless a.size == 6 && a[0]! == nat && a[1]! == nat do return none
      let some x ← value at' a[4]! | return none
      let some y ← value at' a[5]! | return none
      return f x y
    match c with
    | ``HAdd.hAdd => bin fun x y => some (x + y)
    | ``HMul.hMul => bin fun x y => some (x * y)
    | ``HSub.hSub => bin fun x y => some (x - y)
    | ``HDiv.hDiv => bin fun x y => some (x / y)
    | ``HMod.hMod => bin fun x y => some (x % y)
    | ``HPow.hPow => bin fun x y => if y ≤ 4096 then some (x ^ y) else none
    | ``HXor.hXor => bin fun x y => some (x ^^^ y)
    | ``HAnd.hAnd => bin fun x y => some (x &&& y)
    | ``HOr.hOr => bin fun x y => some (x ||| y)
    | ``HShiftRight.hShiftRight => bin fun x y => some (x >>> y)
    | ``HShiftLeft.hShiftLeft => bin fun x y => if y ≤ 4096 then some (x <<< y) else none
    | ``V.cat =>
      unless a.size == 4 do return none
      let some x ← value at' a[0]! | return none
      let some y ← value at' a[1]! | return none
      let some z ← value at' a[2]! | return none
      let some w ← value at' a[3]! | return none
      return some (V.cat x y z w)
    | ``V.sx8 => unless a.size == 1 do return none
                 return (← value at' a[0]!).map V.sx8
    | ``V.sx16 => unless a.size == 1 do return none
                  return (← value at' a[0]!).map V.sx16
    | ``ite =>
      unless a.size == 5 && a[0]! == nat do return none
      let some b ← holds a[1]! | return none
      value at' (if b then a[3]! else a[4]!)
    | ``BitVec.toNat =>
      unless a.size == 2 do return none
      if a[1]!.isAppOfArity ``BitVec.ofNat 2 then
        let some w := litOf? a[0]! | return none
        return (← value at' (a[1]!.getArg! 1)).map (· % 2 ^ w)
      return none
    | _ =>
      if c.getPrefix == `RV2Lean.Contract.V && a.size == 2 then
        let some x ← value at' a[0]! | return none
        let some y ← value at' a[1]! | return none
        return evalOp c.getString! x y
      return none

/-- The number terms inside `e` that are written with the plain operations of numbers, the smaller ones first. -/
partial def plainTerms (e : Expr) : Array Expr := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut out : Array Expr := #[]
  let mut todo := #[e]
  while !todo.isEmpty do
    let x := todo.back!
    todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    match x with
    | .app .. =>
      let a := x.getAppArgs
      if !x.hasLooseBVars && a.size == 6 && a[0]! == nat && a[1]! == nat then
        if let some c := x.getAppFn.constName? then
          if c == ``HAdd.hAdd || c == ``HMul.hMul || c == ``HMod.hMod || c == ``HDiv.hDiv || c == ``HXor.hXor || c == ``HSub.hSub then
            if (litOf? x).isNone then out := out.push x
      todo := todo.push x.appFn! |>.push x.appArg!
    | .lam _ t b _ | .forallE _ t b _ => todo := todo.push t |>.push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | .letE _ t v b _ => todo := todo.push t |>.push v |>.push b
    | _ => pure ()
  return out.qsort fun a b => a.approxDepth < b.approxDepth

/-- A made-up byte, the same on every run. -/
def madeUp (k i : Nat) : Nat := ((i + 1) * 2654435761 + (k + 1) * 40503 * (i + 7) + (i * i + k) * 97) / 8 % 256

end Rounds

/-- A line on standard error, with the number of goals, if `RV2LEAN_NOTES` is set. -/
elab "contract_note" t:str : tactic => do
  let gs ← getUnsolvedGoals
  noteLine fun _ => s!"leaf: {t.getString}, {gs.length} goals"

/-- `contract_rounds => tac`: match the words of the contract with the names of the rounds and replace them, proving each match
with `tac`. Without names that a run by rounds gave, the goal stays as it is. -/
elab "contract_rounds" "=>" tac:tacticSeq : tactic => do
  let mut g ← getMainGoal
  -- the names: a number with a bound of `2 ^ 32` and an equation, both as hypotheses
  let scan (g : MVarId) : MetaM (Array (Expr × Expr × FVarId) × Array Expr) := g.withContext do
    let mut eqs : Array (Expr × Expr × FVarId) := #[]
    let mut small : Std.HashSet Expr := {}
    let mut bytes : Array Expr := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOfArity ``BitVec 1 && litOf? ty.appArg! == some 8 then bytes := bytes.push d.toExpr
      if let some (_, x, v) := ty.app3? ``Eq then
        if x.isFVar && (← inferType x) == nat && !v.containsFVar x.fvarId! then eqs := eqs.push (x, v, d.fvarId)
      if ty.isAppOfArity ``LT.lt 4 && (ty.getArg! 2).isFVar && litOf? (ty.getArg! 3) == some two32 then small := small.insert (ty.getArg! 2)
    return (eqs.filter fun (x, _) => small.contains x, bytes)
  let (names0, _) ← scan g
  if names0.isEmpty then return
  -- A fact of the path may still hold the term that got a name later. Write the name there, the larger terms first, so that
  -- every fact speaks about the names. The equations of the other names are rewritten too and stay one operation deep.
  for (x, v, h) in names0.qsort fun a b => a.2.1.approxDepth > b.2.1.approxDepth do
    if v.isFVar || (litOf? v).isSome then continue
    g ← g.withContext do
      let mut g := g
      let some hd := (← getLCtx).findFVar? x | return g
      let _ := hd
      -- the equation of `x` itself is found again by its statement, since rewriting gives the facts new names
      let find (g : MVarId) : MetaM (Option Expr) := g.withContext do
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          if let some (_, x', v') := (← instantiateMVars d.type).app3? ``Eq then
            if x' == x && v' == v then return some d.toExpr
        return none
      let some hx ← find g | return g
      let _ := h
      let ty ← instantiateMVars (← g.getType)
      if (ty.find? (· == v)).isSome then
        let r ← g.rewrite ty hx (symm := true)
        g ← g.replaceTargetEq r.eNew r.eqProof
      let ids ← g.withContext do
        return ((← getLCtx).foldl (init := (#[] : Array FVarId)) fun acc d => if d.isImplementationDetail || d.toExpr == hx then acc else acc.push d.fvarId)
      for id in ids do
        let step? ← g.withContext do
          let ty ← instantiateMVars (← id.getType)
          unless (← isProp ty) && (ty.find? (· == v)).isSome do return none
          -- the equation of another name keeps its left side
          let r ← g.rewrite ty hx (symm := true)
          return some (← g.replaceLocalDecl id r.eNew r.eqProof).mvarId
        if let some g' := step? then g := g'
      return g
  let (names, bytes) ← scan g
  if names.isEmpty then
    replaceMainGoal [g]
    return
  noteLine fun _ => s!"rounds: {names.size} names, {bytes.size} bytes"
  -- two made-up inputs, and the value of every name on them
  let mut inputs : Array (Std.HashMap Expr Nat) := #[]
  for k in [0:2] do
    let mut at' : Std.HashMap Expr Nat := {}
    for b in bytes, i in [0:bytes.size] do
      at' := at'.insert (mkApp2 (.const ``BitVec.toNat []) (numeral 8) b) (Rounds.madeUp k i)
      at' := at'.insert (mkApp2 (.const ``BitVec.toNat []) (lit 8) b) (Rounds.madeUp k i)
    for (x, v, _) in names do
      let (r, _) ← (Rounds.value at' v).run {}
      if let some n := r then at' := at'.insert x n
    inputs := inputs.push at'
  let big (n : Nat) : Bool := n ≥ 65536
  let mut table : Std.HashMap (Nat × Nat) Expr := {}
  let known := names.filterMap fun (x, _) => match inputs[0]![x]?, inputs[1]![x]? with
    | some a, some b => some (x, a, b)
    | _, _ => none
  for (x, a, b) in known do
    if big a && big b && !table.contains (a, b) then table := table.insert (a, b) x
  for (x, a, b) in known do
    for (y, c, d) in known do
      if x != y && big c && big d then
        let key := (a + two32 * c, b + two32 * d)
        unless table.contains key do table := table.insert key (addN x (mulN (numeral two32) y))
  noteLine fun _ => s!"rounds: {known.size} names with values, table of {table.size}"
  let mut caches : Array (Std.HashMap Expr (Option Nat)) := #[{}, {}]
  let mut failed : Std.HashSet Expr := {}
  let mut count : Nat := 0
  let mut matched : Std.HashSet Expr := {}
  let skip : Std.HashSet FVarId := names.foldl (fun s (_, _, h) => s.insert h) {}
  for _ in [0:400] do
    -- the smallest term of the contract with the value of a name
    let (found, caches') ← g.withContext do
      let mut caches := caches
      let mut ts := Rounds.plainTerms (← instantiateMVars (← g.getType))
      for d in ← getLCtx do
        if d.isImplementationDetail || skip.contains d.fvarId then continue
        let ty ← instantiateMVars d.type
        if ← isProp ty then ts := ts ++ Rounds.plainTerms ty
      noteLine fun _ => s!"rounds: {ts.size} terms to look at"
      ts := ts.qsort fun a b => a.approxDepth < b.approxDepth
      let mut found : Option (Expr × Expr) := none
      for t in ts do
        if failed.contains t then continue
        let (a, c0) ← (Rounds.value inputs[0]! t).run caches[0]!
        caches := caches.set! 0 c0
        let some a := a | continue
        unless big a do continue
        let (b, c1) ← (Rounds.value inputs[1]! t).run caches[1]!
        caches := caches.set! 1 c1
        let some b := b | continue
        if let some m := table[(a, b)]? then
          if m != t then
            found := some (t, m)
            break
      return (found, caches)
    caches := caches'
    let some (t, m) := found | break
    noteLine fun _ => s!"rounds: a match, depth {t.approxDepth}"
    -- prove the match with the equations of its own names only
    let saved ← saveState
    let h? ← g.withContext do
      let side ← mkFreshExprSyntheticOpaqueMVar (eqNat t m)
      let mut sg := side.mvarId!
      for (x, _, h) in names do
        unless m.containsFVar x.fvarId! do
          sg ← (do try sg.clear h catch _ => pure sg)
      let rest ← try Term.withoutErrToSorry <| Tactic.run sg (Tactic.withoutRecover (evalTactic tac)) catch _ => pure [sg]
      if rest.isEmpty then
        let pf ← instantiateMVars side
        return some (← addTheorem (eqNat t m) pf)
      return none
    let some h := h? | do
      saved.restore
      failed := failed.insert t
      trace[RV2Lean.contract] "rounds: a match by value was not proved"
      noteLine fun _ => "rounds: not proved"
      continue
    -- replace the term in the goal and in the facts
    g ← g.withContext do
      let mut g := g
      let ty ← instantiateMVars (← g.getType)
      if (ty.find? (· == t)).isSome then
        let r ← g.rewrite ty h
        g ← g.replaceTargetEq r.eNew r.eqProof
      let ids ← g.withContext do
        return ((← getLCtx).foldl (init := (#[] : Array FVarId)) fun acc d => if d.isImplementationDetail || skip.contains d.fvarId then acc else acc.push d.fvarId)
      for id in ids do
        let step? ← g.withContext do
          let ty ← instantiateMVars (← id.getType)
          unless (← isProp ty) && (ty.find? (· == t)).isSome do return none
          let r ← g.rewrite ty h
          return some (← g.replaceLocalDecl id r.eNew r.eqProof).mvarId
        if let some g' := step? then g := g'
      return g
    count := count + 1
    for (x, _, _) in names do
      if m.containsFVar x.fvarId! then matched := matched.insert x
    noteLine fun _ => "rounds: proved and replaced"
  trace[RV2Lean.contract] "rounds: {count} terms of the contract replaced by names"
  -- a name that stands for a word of the contract is a plain number from here on
  for (x, _, h) in names do
    if matched.contains x then g ← (do try g.clear h catch _ => pure g)
  replaceMainGoal [g]

end RV2Lean.Contract.Auto
