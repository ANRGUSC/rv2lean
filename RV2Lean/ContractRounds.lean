import RV2Lean.ContractFacts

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
          if c == ``HAdd.hAdd || c == ``HMul.hMul || c == ``HMod.hMod || c == ``HDiv.hDiv || c == ``HXor.hXor || c == ``HAnd.hAnd || c == ``HOr.hOr || c == ``HSub.hSub then
            if (litOf? x).isNone then out := out.push x
      todo := todo.push x.appFn! |>.push x.appArg!
    | .lam _ t b _ | .forallE _ t b _ => todo := todo.push t |>.push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | .letE _ t v b _ => todo := todo.push t |>.push v |>.push b
    | _ => pure ()
  return out.qsort fun a b => a.approxDepth < b.approxDepth

/-- The bytes `b₀, b₁, ..` of `b₀ + 256 * (b₁ + 256 * (.. bₙ))`, a number that is read from the input. -/
partial def chain? (e : Expr) : Option (Array Expr) := do
  if e.isAppOfArity ``BitVec.toNat 2 then return #[e]
  guard (e.isAppOfArity ``HAdd.hAdd 6)
  let a := e.getArg! 4
  let r := e.getArg! 5
  guard (a.isAppOfArity ``BitVec.toNat 2 && r.isAppOfArity ``HMul.hMul 6 && litOf? (r.getArg! 4) == some 256)
  return #[a] ++ (← chain? (r.getArg! 5))

/-- The two halves of every number of eight bytes that `e` reads from the input, as words of the run. The run may have read only one of
them, or left both in memory. -/
def inputWords (e : Expr) : Array Expr := Id.run do
  let mut out := #[]
  for t in plainTerms e do
    if let some bs := chain? t then
      if bs.size == 8 then out := (out.push (cat4 bs[0]! bs[1]! bs[2]! bs[3]!)).push (cat4 bs[4]! bs[5]! bs[6]! bs[7]!)
  return out

/-- The words of the run inside `e`, the smaller ones first. -/
partial def wordTerms (e : Expr) : Array Expr := Id.run do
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
      if let some c := x.getAppFn.constName? then
        if c.getPrefix == `RV2Lean.Contract.V && c != ``V.ltu && c != ``V.lts && !x.hasLooseBVars && x.hasFVar then out := out.push x
      todo := todo.push x.appFn! |>.push x.appArg!
    | .lam _ t b _ | .forallE _ t b _ => todo := todo.push t |>.push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | .letE _ t v b _ => todo := todo.push t |>.push v |>.push b
    | _ => pure ()
  return out.qsort fun a b => a.approxDepth < b.approxDepth

/-- How many operations of the run a word is made of, up to two. A word that is read from the input has none. -/
def ops (e : Expr) : Nat := min 2 ((wordTerms e).filter fun x => !x.isAppOf ``V.cat && !x.isAppOf ``V.byte).size

/-- The equations between a word of the contract and words of the run that are proved so far, as closed statements. Leaves of
one function share their first rounds. An entry without a name could not be proved. -/
initialize proved : IO.Ref (Std.HashMap Expr (Option Name)) ← IO.mkRef {}

/-- A made-up byte, the same on every run. -/
def madeUp (k i : Nat) : Nat := ((i + 1) * 2654435761 + (k + 1) * 40503 * (i + 7) + (i * i + k) * 97) / 8 % 256

end Rounds

/-! A word operation on two 64-bit numbers that are given by their halves. -/
theorem N.halves_mod {a b : Nat} (h : a < 4294967296) : (a + 4294967296 * b) % 2 ^ 32 = a := by omega
theorem N.halves_div {a b : Nat} (h : a < 4294967296) : (a + 4294967296 * b) / 2 ^ 32 = b := by omega
theorem N.both_xor {a b c d : Nat} (ha : a < 4294967296) (hc : c < 4294967296) :
    (a + 4294967296 * b) ^^^ (c + 4294967296 * d) = V.xor a c + 4294967296 * V.xor b d := by
  have h := Nat.mod_add_div ((a + 4294967296 * b) ^^^ (c + 4294967296 * d)) (2 ^ 32)
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, N.halves_mod ha, N.halves_mod hc, N.halves_div ha, N.halves_div hc] at h
  exact h.symm
theorem N.both_and {a b c d : Nat} (ha : a < 4294967296) (hc : c < 4294967296) :
    (a + 4294967296 * b) &&& (c + 4294967296 * d) = V.and a c + 4294967296 * V.and b d := by
  have h := Nat.mod_add_div ((a + 4294967296 * b) &&& (c + 4294967296 * d)) (2 ^ 32)
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow, N.halves_mod ha, N.halves_mod hc, N.halves_div ha, N.halves_div hc] at h
  exact h.symm
theorem N.both_or {a b c d : Nat} (ha : a < 4294967296) (hc : c < 4294967296) :
    (a + 4294967296 * b) ||| (c + 4294967296 * d) = V.or a c + 4294967296 * V.or b d := by
  have h := Nat.mod_add_div ((a + 4294967296 * b) ||| (c + 4294967296 * d)) (2 ^ 32)
  rw [Nat.or_mod_two_pow, Nat.or_div_two_pow, N.halves_mod ha, N.halves_mod hc, N.halves_div ha, N.halves_div hc] at h
  exact h.symm

/-- Write XOR, AND and OR of two numbers that are given by their halves with the operations of the run on the halves, in the
order of the operands that the goal has already. -/
elab "contract_halves" : tactic => do
  let mut g ← getMainGoal
  for _ in [0:16] do
    let next ← g.withContext do
      let goal ← instantiateMVars (← g.getType)
      let half? (e : Expr) : Option (Expr × Expr) := do
        guard (e.isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 5).isAppOfArity ``HMul.hMul 6 && litOf? ((e.getArg! 5).getArg! 4) == some two32)
        return (e.getArg! 4, (e.getArg! 5).getArg! 5)
      for t in Rounds.plainTerms goal do
        let some (op, both) := (match t.getAppFn.constName? with
          | some ``HXor.hXor => some ("xor", ``N.both_xor)
          | some ``HAnd.hAnd => some ("and", ``N.both_and)
          | some ``HOr.hOr => some ("or", ``N.both_or)
          | _ => none) | continue
        let some (a, b) := half? (t.getArg! 4) | continue
        let some (c, d) := half? (t.getArg! 5) | continue
        let (cx, _) ← leafCx
        let (r, _) ← ((do return (← below a two32, ← below c two32) : M _).run cx).run {}
        let (some ha, some hc) := r | continue
        let mut h := mkAppN (.const both []) #[a, b, c, d, ha, hc]
        let swapped := v2 op c a
        if (goal.find? (· == swapped)).isSome && (goal.find? (· == v2 op a c)).isNone then
          let (r, _) ← ((do return (← below c two32, ← below a two32) : M _).run cx).run {}
          let (some hc, some ha) := r | continue
          let comm := match op with | "xor" => ``Nat.xor_comm | "and" => ``Nat.and_comm | _ => ``Nat.or_comm
          h ← mkEqTrans (mkApp2 (.const comm []) (t.getArg! 4) (t.getArg! 5)) (mkAppN (.const both []) #[c, d, a, b, hc, ha])
        let r ← g.rewrite goal h
        return some (← g.replaceTargetEq r.eNew r.eqProof)
      return none
    let some g' := next | break
    g := g'
  replaceMainGoal [g]

/-- A line on standard error, with the number of goals, if `RV2LEAN_NOTES` is set. -/
elab "contract_note" t:str : tactic => do
  let gs ← getUnsolvedGoals
  noteLine fun _ => s!"leaf: {t.getString}, {gs.length} goals"
  if (← IO.getEnv "RV2LEAN_NOTES") == some "3" then
    for g in gs do
      let text := toString (← ppGoal g)
      noteLine fun _ => s!"goal: {text.replace "\n" " "}"

/-- `contract_rounds => tac`: match the words of the contract with the names of the rounds and with the words of the run, and
replace them, proving each match with `tac`. Without names that a run by rounds gave, the goal stays as it is. -/
elab "contract_rounds" "=>" tac:tacticSeq : tactic => do
  let mut g ← getMainGoal
  -- the names: a number with a bound of `2 ^ 32` and an equation, both as hypotheses
  let (names, small, inputs) ← g.withContext do
    let mut eqs : Array (Expr × Expr × FVarId) := #[]
    let mut small : Std.HashMap Expr FVarId := {}
    let mut inputs : Array (Expr × Nat) := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if let some w := (ty.app1? ``BitVec).bind litOf? then inputs := inputs.push (d.toExpr, w)
      if let some (_, x, v) := ty.app3? ``Eq then
        if x.isFVar && (← inferType x) == nat && !v.containsFVar x.fvarId! then eqs := eqs.push (x, v, d.fvarId)
      if ty.isAppOfArity ``LT.lt 4 && (ty.getArg! 2).isFVar && litOf? (ty.getArg! 3) == some two32 then
        small := small.insert (ty.getArg! 2) d.fvarId
    return (eqs.filter fun (x, _) => small.contains x, small, inputs)
  noteLine fun _ => s!"rounds: {names.size} names, {inputs.size} inputs"
  -- The facts move into the goal, so that replacing a term there gives no hypothesis a new name. The equations and bounds of
  -- the names stay where they are.
  let keep : Std.HashSet FVarId := names.foldl (fun s (_, _, h) => s.insert h) {}
  let facts ← g.withContext do
    let mut ids : Array FVarId := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || keep.contains d.fvarId then continue
      let ty ← instantiateMVars d.type
      unless ← isProp ty do continue
      if ty.isAppOfArity ``LT.lt 4 && names.any (·.1 == ty.getArg! 2) then continue
      ids := ids.push d.fvarId
    return ids
  let (_, g') ← g.revert facts (preserveOrder := true)
  g := g'
  let replace (g : MVarId) (t h : Expr) (symm : Bool) : MetaM MVarId := g.withContext do
    let ty ← instantiateMVars (← g.getType)
    unless (ty.find? (· == t)).isSome do return g
    let r ← g.rewrite ty h (symm := symm)
    g.replaceTargetEq r.eNew r.eqProof
  -- A fact of the path may still hold the term that got a name later. Write the names there, in the order in which the run
  -- gave them: the equation of a name is written with the names before it.
  for (_, v, h) in names do
    if v.isFVar || (litOf? v).isSome then continue
    g ← (do try replace g v (.fvar h) true catch _ => pure g)
  -- two made-up inputs, and the value of every name on them
  let mut samples : Array (Std.HashMap Expr Nat) := #[]
  for k in [0:2] do
    let mut at' : Std.HashMap Expr Nat := {}
    let mut i := 0
    for (b, w) in inputs do
      let mut v := 0
      for _ in [0:(w + 7) / 8] do
        v := 256 * v + Rounds.madeUp k i
        i := i + 1
      v := v % 2 ^ w
      at' := at'.insert (mkApp2 (.const ``BitVec.toNat []) (numeral w) b) v
      at' := at'.insert (mkApp2 (.const ``BitVec.toNat []) (lit w) b) v
    for (x, v, _) in names do
      let (r, _) ← (Rounds.value at' v).run {}
      if let some n := r then at' := at'.insert x n
    samples := samples.push at'
  let big (n : Nat) : Bool := n ≥ 65536
  let mut caches : Array (Std.HashMap Expr (Option Nat)) := #[{}, {}]
  -- the words that the contract may speak of: the names, then the words that the goal and the facts are made of
  let mut words : Array (Expr × Nat × Nat) := #[]
  let whole ← g.withContext do instantiateMVars (← g.getType)
  for x in names.map (·.1) ++ Rounds.inputWords whole ++ Rounds.wordTerms whole do
    if words.size ≥ 200 then break
    let (a, c0) ← (Rounds.value samples[0]! x).run caches[0]!
    let (b, c1) ← (Rounds.value samples[1]! x).run caches[1]!
    caches := #[c0, c1]
    if let (some a, some b) := (a, b) then
      if big a && big b && a < two32 && b < two32 && !words.any (fun (_, c, d) => a == c && b == d) then words := words.push (x, a, b)
  let mut table : Std.HashMap (Nat × Nat) Expr := {}
  for (x, a, b) in words do table := table.insert (a, b) x
  -- Both halves of a word are large on both inputs: a small half would match by chance.
  for (x, a, b) in words do
    for (y, c, d) in words do
      if x != y then
        let key := (a + two32 * c, b + two32 * d)
        unless table.contains key do table := table.insert key (addN x (mulN (numeral two32) y))
  noteLine fun _ => s!"rounds: {words.size} words with values"
  let mut failed : Std.HashSet Expr := {}
  let mut count : Nat := 0
  let mut matched : Std.HashSet Expr := {}
  let mut opaque' : Array Expr := #[]
  for _ in [0:400] do
    -- the smallest term of the contract with the value of a word or of a pair of words
    let (found, caches') ← g.withContext do
      let mut caches := caches
      let mut found : Option (Expr × Expr) := none
      for t in Rounds.plainTerms (← instantiateMVars (← g.getType)) do
        if failed.contains t then continue
        let (a, c0) ← (Rounds.value samples[0]! t).run caches[0]!
        caches := caches.set! 0 c0
        let some a := a | continue
        unless big a do continue
        let (b, c1) ← (Rounds.value samples[1]! t).run caches[1]!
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
    -- The match as a statement of its own: about the inputs and names in it, with the bounds of the names, and with the
    -- equations of the names in `m` and of those that these are written with. The names in `t` are plain numbers.
    let h? ← g.withContext do
      let goal := eqNat t m
      let mut want := goal
      let mut hyps : Array Expr := #[]
      for (x, v, h) in names.reverse do
        if want.containsFVar x.fvarId! && !t.containsFVar x.fvarId! then
          hyps := hyps.push (.fvar h)
          want := mkApp want v
      let vars := (collectFVars {} want).fvarIds.map Expr.fvar
      for x in vars do if let some h := small[x]? then hyps := hyps.push (.fvar h)
      let lctx ← getLCtx
      let xs := (vars ++ hyps).qsort fun a b => (lctx.get! a.fvarId!).index < (lctx.get! b.fvarId!).index
      let stmt ← instantiateMVars (← mkForallFVars xs goal)
      match (← Rounds.proved.get)[stmt]? with
      | some none => return none
      | some (some n) => if (← getEnv).contains n then return some (mkAppN (.const n []) xs)
      | none => pure ()
      let saved ← saveState
      let side ← withLCtx {} {} (mkFreshExprSyntheticOpaqueMVar stmt)
      let rest ← try Term.withoutErrToSorry <| Tactic.run side.mvarId! (Tactic.withoutRecover (do
          let (_, sg) ← side.mvarId!.intros
          replaceMainGoal [sg]
          -- an equation of one round is quick; what is not may be a wrong guess
          let now ← IO.getNumHeartbeats
          withTheReader Core.Context ({· with initHeartbeats := now, maxHeartbeats := 100000000}) (evalTactic tac))) catch ex => do
        if (← IO.getEnv "RV2LEAN_NOTES").any (· ≥ "2") then
          let text := toString (← ppExpr goal)
          noteLine fun _ => s!"rounds: the match said: {(text.take 6000).replace "\n" " "}"
        pure [side.mvarId!]
      unless rest.isEmpty do
        saved.restore
        Rounds.proved.modify (·.insert stmt none)
        return none
      let thm ← withLCtx {} {} do addTheorem stmt (← instantiateMVars side)
      Rounds.proved.modify (·.insert stmt thm.getAppFn.constName?)
      return some (mkAppN thm xs)
    let some h := h? | do
      failed := failed.insert t
      trace[RV2Lean.contract] "rounds: a match by value was not proved"
      noteLine fun _ => "rounds: not proved"
      -- a few wrong guesses are cheap, many mean that the leaf is not of this kind
      if failed.size > 8 then break
      continue
    g ← replace g t h false
    count := count + 1
    for (x, _, _) in names do
      if m.containsFVar x.fvarId! then matched := matched.insert x
    for (x, _, _) in words do
      if !x.isFVar && (m.find? (· == x)).isSome && Rounds.ops x ≥ 2 && !opaque'.contains x then opaque' := opaque'.push x
    noteLine fun _ => "rounds: proved and replaced"
  trace[RV2Lean.contract] "rounds: {count} terms of the contract replaced by names"
  -- a name that stands for a word of the contract is a plain number from here on
  for (x, _, h) in names do
    if matched.contains x then g ← (do try g.clear h catch _ => pure g)
  -- and so is a word of the run that has no name, with its bound
  let mut fresh := 0
  for t in opaque'.qsort fun a b => a.approxDepth > b.approxDepth do
    let next ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      if (ty.find? (· == t)).isNone then return none
      let (cx, _) ← leafCx
      let (r, _) ← ((do try pure (some (← ub t)) catch _ => pure none : M _).run cx).run {}
      let some (n, h) := r | return none
      let stmt ← withLocalDeclD `w nat fun w => withLocalDeclD `hw (ltN w (lit n)) fun hw => do
        mkForallFVars #[w, hw] (ty.replace fun e => if e == t then some w else none)
      let k ← mkFreshExprSyntheticOpaqueMVar stmt
      g.assign (mkApp2 k t h)
      return some k.mvarId!
    if let some g' := next then
      let (_, g'') ← g'.introNP 2
      g := g''
      fresh := fresh + 1
  noteLine fun _ => s!"rounds: {count} replaced, {fresh} words made plain"
  let (_, g') ← g.introNP facts.size
  replaceMainGoal [g']

end RV2Lean.Contract.Auto
