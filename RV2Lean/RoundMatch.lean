import Lean

/-! Matching the words of a contract with the words of a run, round by round.

A run by rounds gives the results of each round of a loop names: numbers with a bound and an equation over the names of the round before.
The contract speaks about the same numbers in its own words, nested as deep as there were rounds. This file finds which number of the
contract is which word of the run, or which pair of words as the two halves of a 64-bit number, by computing both on a few made-up inputs.
That is only a guess: each match is proved as an equation about one round, by a rule that the tool supplies, as a closed statement that all
ends of paths share.

Nothing here knows a machine. All numbers are `Nat`, words are below `2 ^ 32`, and what a tool has to bring is the structure `Tool`. -/
open Lean Meta Elab Tactic
namespace RoundMatch

/-! Terms over `Nat`. -/
def lit (n : Nat) : Expr := .lit (.natVal n)
def nat : Expr := .const ``Nat []
def W : Nat := 4294967296
def litOf? : Expr → Option Nat
  | .lit (.natVal n) => some n
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal n))) _ => some n
  | _ => none
def reflNat (x : Expr) : Expr := mkApp2 (.const ``Eq.refl [1]) nat x
def eqNat (a b : Expr) : Expr := mkApp3 (.const ``Eq [1]) nat a b
def symNat (a b h : Expr) : Expr := mkApp4 (.const ``Eq.symm [1]) nat a b h
def numeral (n : Nat) : Expr := mkNatLit n
def binNat (op cls inst : Name) (a b : Expr) : Expr :=
  mkAppN (.const op [0, 0, 0]) #[nat, nat, nat, mkApp2 (.const cls [0]) nat (.const inst []), a, b]
def addN := binNat ``HAdd.hAdd ``instHAdd ``instAddNat
def mulN := binNat ``HMul.hMul ``instHMul ``instMulNat
def divN := binNat ``HDiv.hDiv ``instHDiv ``Nat.instDiv
def modN := binNat ``HMod.hMod ``instHMod ``Nat.instMod
def ltN (a b : Expr) : Expr := mkApp4 (.const ``LT.lt [0]) nat (.const ``instLTNat []) a b
def notE (a : Expr) : Expr := .app (.const ``Not []) a

/-! A bit operation on two numbers that are given by their halves below and above `2 ^ 32`. -/
theorem halves_mod {a b : Nat} (h : a < 4294967296) : (a + 4294967296 * b) % 2 ^ 32 = a := by omega
theorem halves_div {a b : Nat} (h : a < 4294967296) : (a + 4294967296 * b) / 2 ^ 32 = b := by omega
theorem both_xor {a b c d : Nat} (ha : a < 4294967296) (hc : c < 4294967296) :
    (a + 4294967296 * b) ^^^ (c + 4294967296 * d) = (a ^^^ c) + 4294967296 * (b ^^^ d) := by
  have h := Nat.mod_add_div ((a + 4294967296 * b) ^^^ (c + 4294967296 * d)) (2 ^ 32)
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, halves_mod ha, halves_mod hc, halves_div ha, halves_div hc] at h
  exact h.symm
theorem both_and {a b c d : Nat} (ha : a < 4294967296) (hc : c < 4294967296) :
    (a + 4294967296 * b) &&& (c + 4294967296 * d) = (a &&& c) + 4294967296 * (b &&& d) := by
  have h := Nat.mod_add_div ((a + 4294967296 * b) &&& (c + 4294967296 * d)) (2 ^ 32)
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow, halves_mod ha, halves_mod hc, halves_div ha, halves_div hc] at h
  exact h.symm
theorem both_or {a b c d : Nat} (ha : a < 4294967296) (hc : c < 4294967296) :
    (a + 4294967296 * b) ||| (c + 4294967296 * d) = (a ||| c) + 4294967296 * (b ||| d) := by
  have h := Nat.mod_add_div ((a + 4294967296 * b) ||| (c + 4294967296 * d)) (2 ^ 32)
  rw [Nat.or_mod_two_pow, Nat.or_div_two_pow, halves_mod ha, halves_mod hc, halves_div ha, halves_div hc] at h
  exact h.symm

/-! The carry out of a sum of three words that a branch computes. -/
theorem carry_same {X s c T : Nat} (hX : X < 4294967296) (hs : s < 4294967296) (hc : c < 2)
    (hT : T = ((X + s) % 4294967296 + c) % 4294967296) (h : T = s) : c = (X + s + c) / 4294967296 := by omega
theorem carry_other {X s c T : Nat} (hX : X < 4294967296) (hs : s < 4294967296) (hc : c < 2)
    (hT : T = ((X + s) % 4294967296 + c) % 4294967296) (h : ¬ T = s) : (if T < s then 1 else 0) = (X + s + c) / 4294967296 := by
  split <;> omega

/-- What a tool brings: its word operations as constants over `Nat`, what they compute, and its ways to prove. -/
structure Tool where
  /-- a constant of a word operation, also one that reads a word from input bytes; the second is no operation -/
  isWord : Name → Bool
  isRead : Name → Bool
  /-- a constant of a comparison of words -/
  isTest : Name → Bool
  /-- what they compute, for as many arguments as they have -/
  eval : Name → Array Nat → Option Nat
  test : Name → Array Nat → Option Bool
  /-- the low and the high word of a number that is read from eight bytes, as the run writes them -/
  halves : Array Expr → Array Expr
  /-- the word operations for XOR, AND and OR with lemmas in the form of `both_xor` -/
  xor : Name × Name
  and : Name × Name
  or : Name × Name
  /-- a proof of `x < 2 ^ 32` from the hypotheses of the goal -/
  below : Expr → MetaM (Option Expr)
  /-- ways to prove a condition from the facts of the goal, the cheap one first: it should leave out the equations of names -/
  questions : MetaM (Array (Expr → MetaM (Option Expr)))
  /-- a theorem of its own for a statement and its proof -/
  theorem' : Expr → Expr → MetaM Expr
  /-- lines for somebody who watches a run, and whether to print open equations as well -/
  note : (Unit → String) → IO Unit := fun _ => pure ()
  loud : IO Bool := pure false

/-- The value of a number term on one input, if every part of it is understood. `at'` gives the unknowns. -/
partial def value (t : Tool) (at' : Std.HashMap Expr Nat) (e : Expr) : StateRefT (Std.HashMap Expr (Option Nat)) MetaM (Option Nat) := do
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
      let some x ← value t at' a[i]! | return none
      let some y ← value t at' a[j]! | return none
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
    | some c, _ => do
      unless t.isTest c do return none
      let mut xs := #[]
      for y in a do
        let some x ← value t at' y | return none
        xs := xs.push x
      return t.test c xs
    | none, _ => return none
  go : StateRefT (Std.HashMap Expr (Option Nat)) MetaM (Option Nat) := do
    let a := e.getAppArgs
    let some c := e.getAppFn.constName? | return none
    let bin (f : Nat → Nat → Option Nat) : StateRefT (Std.HashMap Expr (Option Nat)) MetaM (Option Nat) := do
      unless a.size == 6 && a[0]! == nat && a[1]! == nat do return none
      let some x ← value t at' a[4]! | return none
      let some y ← value t at' a[5]! | return none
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
    | ``ite =>
      unless a.size == 5 && a[0]! == nat do return none
      let some b ← holds a[1]! | return none
      value t at' (if b then a[3]! else a[4]!)
    | ``BitVec.toNat =>
      unless a.size == 2 do return none
      if a[1]!.isAppOfArity ``BitVec.ofNat 2 then
        let some w := litOf? a[0]! | return none
        return (← value t at' (a[1]!.getArg! 1)).map (· % 2 ^ w)
      return none
    | _ =>
      unless t.isWord c do return none
      let mut xs := #[]
      for y in a do
        let some x ← value t at' y | return none
        xs := xs.push x
      return t.eval c xs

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
def inputWords (tool : Tool) (e : Expr) : Array Expr := Id.run do
  let mut out := #[]
  for t in plainTerms e do
    if let some bs := chain? t then
      if bs.size == 8 then out := out ++ tool.halves bs
  return out

/-- The words of the run inside `e`, the smaller ones first. -/
partial def wordTerms (t' : Tool) (e : Expr) : Array Expr := Id.run do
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
        if t'.isWord c && !x.hasLooseBVars && x.hasFVar then out := out.push x
      todo := todo.push x.appFn! |>.push x.appArg!
    | .lam _ t b _ | .forallE _ t b _ => todo := todo.push t |>.push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | .letE _ t v b _ => todo := todo.push t |>.push v |>.push b
    | _ => pure ()
  return out.qsort fun a b => a.approxDepth < b.approxDepth

/-- How many operations of the run a word is made of, up to two. A word that is read from the input has none. -/
def ops (t : Tool) (e : Expr) : Nat := min 2 ((wordTerms t e).filter fun x => !(x.getAppFn.constName?.any t.isRead)).size

/-- The equations between a word of the contract and words of the run that are proved so far, as closed statements. Leaves of
one function share their first rounds. An entry without a name could not be proved. -/
initialize proved : IO.Ref (Std.HashMap Expr (Option Name)) ← IO.mkRef {}

/-- A made-up byte, the same on every run. The steps are those of splitmix64, so that no bit follows from others. -/
def madeUp (k i : Nat) : Nat :=
  let m := 2 ^ 64
  let z := ((k + 1) * 1000 + i + 1) * 0x9e3779b97f4a7c15 % m
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9 % m
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb % m
  (z ^^^ (z >>> 31)) % 256

/-- Write XOR, AND and OR of two numbers that are given by their halves with the operations of the run on the halves, in the
order of the operands that the goal has already. -/
def halves (tool : Tool) : TacticM Unit := do
  let mut g ← getMainGoal
  for _ in [0:16] do
    let next ← g.withContext do
      let goal ← instantiateMVars (← g.getType)
      let half? (e : Expr) : Option (Expr × Expr) := do
        guard (e.isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 5).isAppOfArity ``HMul.hMul 6 && litOf? ((e.getArg! 5).getArg! 4) == some W)
        return (e.getArg! 4, (e.getArg! 5).getArg! 5)
      for t in plainTerms goal do
        let some (op, both) := (match t.getAppFn.constName? with
          | some ``HXor.hXor => some (``HXor.hXor, tool.xor)
          | some ``HAnd.hAnd => some (``HAnd.hAnd, tool.and)
          | some ``HOr.hOr => some (``HOr.hOr, tool.or)
          | _ => none) | continue
        let some (a, b) := half? (t.getArg! 4) | continue
        let some (c, d) := half? (t.getArg! 5) | continue
        let some ha ← tool.below a | continue
        let some hc ← tool.below c | continue
        let mut h := mkAppN (.const both.2 []) #[a, b, c, d, ha, hc]
        let swapped := mkApp2 (.const both.1 []) c a
        let seen (e : Expr) : MetaM Bool := do
          if (goal.find? (· == e)).isSome then return true
          return (← getLCtx).any fun d => (d.type.find? (· == e)).isSome
        if (← seen swapped) && !(← seen (mkApp2 (.const both.1 []) a c)) then
          let comm := match op with | ``HXor.hXor => ``Nat.xor_comm | ``HAnd.hAnd => ``Nat.and_comm | _ => ``Nat.or_comm
          h ← mkEqTrans (mkApp2 (.const comm []) (t.getArg! 4) (t.getArg! 5)) (mkAppN (.const both.2 []) #[c, d, a, b, hc, ha])
        let r ← g.rewrite goal h
        return some (← g.replaceTargetEq r.eNew r.eqProof)
      return none
    let some g' := next | break
    g := g'
  replaceMainGoal [g]

/-- A proof of `goal` as a closed statement of its own, by `tac`: about the inputs and names in it, with the bounds of the names, and with
their equations and those of the names that these are written with. A name with `plain` is a number without an equation. A statement is proved
once, and the leaves of a function share it. -/
def share (tool : Tool) (g : MVarId) (goal : Expr) (plain : Expr → Bool) (tac : TacticM Unit) (limit := 100000000) : TacticM (Option Expr) := g.withContext do
  let mut small : Std.HashMap Expr FVarId := {}
  let mut names : Array (Expr × Expr × FVarId) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some (_, x, v) := ty.app3? ``Eq then
      if x.isFVar && !v.containsFVar x.fvarId! && (← inferType x) == nat then names := names.push (x, v, d.fvarId)
    if ty.isAppOfArity ``LT.lt 4 && (ty.getArg! 2).isFVar && (litOf? (ty.getArg! 3)).isSome then small := small.insert (ty.getArg! 2) d.fvarId
  let mut want := goal
  let mut hyps : Array Expr := #[]
  for (x, v, h) in names.reverse do
    if want.containsFVar x.fvarId! && !plain x then
      hyps := hyps.push (.fvar h)
      want := mkApp want v
  let vars := (collectFVars {} want).fvarIds.map Expr.fvar
  for x in vars do if let some h := small[x]? then hyps := hyps.push (.fvar h)
  let lctx ← getLCtx
  let xs := (vars ++ hyps).qsort fun a b => (lctx.get! a.fvarId!).index < (lctx.get! b.fvarId!).index
  let stmt ← instantiateMVars (← mkForallFVars xs goal)
  if stmt.hasFVar || stmt.hasMVar then return none
  match (← proved.get)[stmt]? with
  | some none => return none
  | some (some n) => if (← getEnv).contains n then return some (mkAppN (.const n []) xs)
  | none => pure ()
  let saved ← saveState
  let side ← withLCtx {} {} (mkFreshExprSyntheticOpaqueMVar stmt)
  -- a proof that runs out of its limit is a failure like any other
  let rest ← tryCatchRuntimeEx (Term.withoutErrToSorry <| Tactic.run side.mvarId! (Tactic.withoutRecover (do
      let (_, sg) ← side.mvarId!.intros
      replaceMainGoal [sg]
      -- an equation of one round is quick; what is not may be a wrong guess
      let now ← IO.getNumHeartbeats
      withTheReader Core.Context ({· with initHeartbeats := now, maxHeartbeats := limit}) tac))) fun ex => do
    if (← tool.loud) then
      let text := toString (← ppExpr stmt)
      let why ← ex.toMessageData.toString
      tool.note fun _ => s!"rounds: the match said: {(text.take 6000).replace "\n" " "} {why.take 200}"
    pure [side.mvarId!]
  unless rest.isEmpty do
    saved.restore
    proved.modify (·.insert stmt none)
    return none
  let thm ← withLCtx {} {} do tool.theorem' stmt (← instantiateMVars side)
  proved.modify (·.insert stmt thm.getAppFn.constName?)
  return some (mkAppN thm xs)

/-- Close each goal that `tac` can close with the few hypotheses that `share` keeps. The other goals stay. -/
def closeShared (tool : Tool) (tac : TacticM Unit) : TacticM Unit := do
  let mut left : Array MVarId := #[]
  for g in ← getUnsolvedGoals do
    let goal := (← instantiateMVars (← g.getType)).consumeMData
    let t0 ← IO.monoMsNow
    match ← share tool g goal (fun _ => false) tac (limit := 1000000000) with
    | some h => g.assign h
    | none => left := left.push g
    let t1 ← IO.monoMsNow
    if t1 - t0 > 300 then tool.note fun _ => s!"shared: a goal took {t1 - t0} ms"
    if t1 - t0 > 2000 && (← tool.loud) then
      let text := toString (← g.withContext (ppExpr goal))
      tool.note fun _ => s!"shared: slow {text.replace "\n" " "}"
  tool.note fun _ => s!"shared: {left.size} goals left"
  setGoals left.toList

/-- An argument of 64 bits, if `e` is one of its two words. -/
def half? (e : Expr) : Option Expr := do
  guard ((e.isAppOfArity ``HMod.hMod 6 || e.isAppOfArity ``HDiv.hDiv 6) && litOf? (e.getArg! 5) == some W)
  let x := e.getArg! 4
  guard (x.isAppOfArity ``BitVec.toNat 2 && x.appArg!.isFVar && litOf? (x.getArg! 0) == some 64)
  return x

/-- Write `m` for `t` in the goal, from `h : t = m`. Only terms that are `t` as they stand count: `rewrite` would ask whether other rounds are
equal to `t` by computing, and that recursion can be too deep. -/
def swapTerm (g : MVarId) (t m h : Expr) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  unless (ty.find? (· == t)).isSome do return g
  let f ← withLocalDeclD `x nat fun x => mkLambdaFVars #[x] (ty.replace fun e => if e == t then some x else if half? e == some t then some e else none)
  g.replaceTargetEq (f.beta #[m]) (mkApp6 (.const ``congrArg [1, 1]) nat (.sort .zero) t m f h)

/-- Conditionals and Boolean tests whose decision procedure is about the same condition before its definitions were unfolded get one for the
condition as it stands. Otherwise a term that is replaced in the condition stays in the procedure, and the kernel refuses the result. -/
partial def freshTests (g : MVarId) (n : Nat := 64) : MetaM MVarId := do
  if n == 0 then return g
  let next ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let stale (e : Expr) : Option Nat :=
      if e.hasLooseBVars then none
      else if e.isAppOfArity ``ite 5 then some 2 else if e.isAppOfArity ``Decidable.decide 2 then some 1 else none
    let mut todo : Array Expr := #[ty]
    let mut seen : Std.HashSet Expr := {}
    while !todo.isEmpty do
      let e := todo.back!
      todo := todo.pop
      if seen.contains e then continue
      seen := seen.insert e
      if let some i := stale e then
        let a := e.getAppArgs
        let want := Expr.app (.const ``Decidable []) a[i - 1]!
        let have' ← instantiateMVars (← inferType a[i]!)
        if have' != want then
          if let some new ← (do try return some (← synthInstance want) catch _ => return none) then
            if new != a[i]! then
              let h ← mkAppOptM ``Subsingleton.elim #[want, none, a[i]!, new]
              let f ← withLocalDeclD `i want fun x => mkLambdaFVars #[x] (mkAppN e.getAppFn (a.set! i x))
              let e' := mkAppN e.getAppFn (a.set! i new)
              let h ← mkAppM ``congrArg #[f, h]
              let m ← withLocalDeclD `x (← inferType e) fun x => mkLambdaFVars #[x] (ty.replace fun y => if y == e then some x else none)
              return some (← g.replaceTargetEq (m.beta #[e']) (← mkExpectedTypeHint (← mkAppM ``congrArg #[m, h]) (← mkEq ty (m.beta #[e']))))
      match e with
      | .app f a => todo := todo.push f |>.push a
      | .lam _ t b _ | .forallE _ t b _ => todo := todo.push t |>.push b
      | .mdata _ b | .proj _ _ b => todo := todo.push b
      | _ => pure ()
    return none
  match next with
  | some g' => freshTests g' (n - 1)
  | none => return g

/-- Match the words of the contract with the names of the rounds and with the words of the run, and
replace them, proving each match with `tac`. Without names that a run by rounds gave, the goal stays as it is. -/
def matchWords (tool : Tool) (tac : TacticM Unit) : TacticM Unit := do
  if (← getUnsolvedGoals).isEmpty then return
  let mut g ← getMainGoal
  -- the names: a number with a bound of `2 ^ 32` and an equation, both as hypotheses
  let (names, inputs) ← g.withContext do
    let mut eqs : Array (Expr × Expr × FVarId) := #[]
    let mut small : Std.HashMap Expr FVarId := {}
    let mut inputs : Array (Expr × Nat) := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if let some w := (ty.app1? ``BitVec).bind litOf? then inputs := inputs.push (d.toExpr, w)
      if let some (_, x, v) := ty.app3? ``Eq then
        if x.isFVar && (← inferType x) == nat && !v.containsFVar x.fvarId! then eqs := eqs.push (x, v, d.fvarId)
      if ty.isAppOfArity ``LT.lt 4 && (ty.getArg! 2).isFVar && litOf? (ty.getArg! 3) == some W then
        small := small.insert (ty.getArg! 2) d.fvarId
    return (eqs.filter fun (x, _) => small.contains x, inputs)
  tool.note fun _ => s!"rounds: {names.size} names, {inputs.size} inputs"
  let limits ← g.withContext do
    let mut out : Std.HashMap Expr Nat := {}
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOfArity ``LT.lt 4 && (ty.getArg! 2).isAppOfArity ``BitVec.toNat 2 then
        if let (some w, some m) := (litOf? ((ty.getArg! 2).getArg! 0), litOf? (ty.getArg! 3)) then
          if m > 0 then out := out.insert (mkApp2 (.const ``BitVec.toNat []) (numeral w) ((ty.getArg! 2).getArg! 1)) m
    return out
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
  g ← freshTests g'
  let replace (g : MVarId) (t m h : Expr) : MetaM MVarId := swapTerm g t m h
  -- A fact of the path may still hold the term that got a name later. Write the names there, in the order in which the run
  -- gave them: the equation of a name is written with the names before it.
  for (x, v, h) in names do
    if v.isFVar || (litOf? v).isSome then continue
    g ← replace g v x (symNat x v (.fvar h))
  -- Made-up inputs, and the value of every name on them. Two words of the run may differ in one carry only, so two inputs are not enough.
  let mut samples : Array (Std.HashMap Expr Nat) := #[]
  for k in [0:8] do
    let mut at' : Std.HashMap Expr Nat := {}
    let mut i := 0
    for (b, w) in inputs do
      let mut v := 0
      for _ in [0:(w + 7) / 8] do
        v := 256 * v + madeUp k i
        i := i + 1
      v := v % 2 ^ w
      -- an argument of fewer bits, as the premises say
      if let some m := limits[mkApp2 (.const ``BitVec.toNat []) (numeral w) b]? then v := v % m
      at' := at'.insert (mkApp2 (.const ``BitVec.toNat []) (numeral w) b) v
      at' := at'.insert (mkApp2 (.const ``BitVec.toNat []) (lit w) b) v
    for (x, v, _) in names do
      let (r, _) ← (value tool at' v).run {}
      if let some n := r then at' := at'.insert x n
    samples := samples.push at'
  let big (n : Nat) : Bool := n ≥ 65536
  let caches ← samples.mapM fun _ => (IO.mkRef {} : BaseIO (IO.Ref (Std.HashMap Expr (Option Nat))))
  /- The values of a number on all inputs, if they are large. A small number could be equal to another by chance. -/
  let values (e : Expr) : MetaM (Option (List Nat)) := do
    let mut out := []
    for (at', ref) in samples.zip caches do
      let (r, c) ← (value tool at' e).run (← ref.get)
      ref.set c
      let some n := r | return none
      unless big n do return none
      out := n :: out
    return some out
  /- The words that the contract may speak of: the names, then the words that the goal and the facts are made of. Words with the same values
  on all inputs are kept together, the largest first behind the names: a smaller one may leave out a carry that no input shows. -/
  let whole ← g.withContext do instantiateMVars (← g.getType)
  let mut words : Array (Array Expr × List Nat) := #[]
  -- arguments of 64 bits: their words, and they themselves as numbers of the contract
  let wide := inputs.filterMap fun (b, w) => if w != 64 then none else
    let x := mkApp2 (.const ``BitVec.toNat []) (numeral 64) b
    if limits.contains x then none else some x
  -- a step may combine numbers that have no name, only their places in the equation of one
  let inner := names.flatMap fun (_, v, _) => (wordTerms tool v).filter (· != v)
  let halves := wide.flatMap fun x => #[modN x (lit W), divN x (lit W)]
  -- an argument of at most 32 bits is a word as it stands
  let narrow := inputs.filterMap fun (b, w) =>
    let x := mkApp2 (.const ``BitVec.toNat []) (numeral w) b
    if w > 8 && (limits[x]?.any (· ≤ W) || w ≤ 32) then some x else none
  for x in (names.map (·.1)).reverse ++ narrow ++ halves ++ inputWords tool whole ++ (wordTerms tool whole).reverse ++ inner do
    let some vs ← values x | continue
    unless vs.all (· < W) do continue
    match words.findIdx? (·.2 == vs) with
    | some i => words := words.modify i fun (xs, vs) => (if xs.size < 3 && !xs.contains x then xs.push x else xs, vs)
    | none => if words.size < 200 then words := words.push (#[x], vs)
  let mut table : Std.HashMap (List Nat) (Array Expr) := {}
  for (xs, vs) in words do table := table.insert vs xs
  for (xs, vs) in words do
    for (ys, us) in words do
      if vs != us then
        let key := (vs.zip us).map fun (a, c) => a + W * c
        unless table.contains key do table := table.insert key ((ys.flatMap fun y => xs.map fun x => addN x (mulN (numeral W) y)).extract 0 4)
  tool.note fun _ => s!"rounds: {words.size} words with values"
  -- a number that is cut into bytes: the rules for bytes read the shorter quotients
  let cut (t : Expr) : Bool := t.isAppOfArity ``HDiv.hDiv 6 && (litOf? (t.getArg! 5)).any (fun n => n < W && n ≥ 256)
  let mut failed : Std.HashSet Expr := {}
  let mut found' : Array Expr := #[]
  let mut count : Nat := 0
  let mut wrong : Nat := 0
  let mut missed : Std.HashSet Expr := {}
  for _ in [0:400] do
    -- the smallest term of the contract with the value of a word or of a pair of words
    let found ← g.withContext do
      let goal ← instantiateMVars (← g.getType)
      for t in wide.filter (fun x => (goal.find? (· == x)).isSome) ++ plainTerms goal do
        if failed.contains t || (half? t).isSome then continue
        let some vs ← values t | continue
        -- but one word of the run that is shifted by whole bytes may have a name
        if cut t then
          unless table[vs]?.any (·.any (·.isFVar)) do continue
          let x := t.getArg! 4
          unless x.isFVar do
            let some us ← values x | continue
            unless us.all (· < W) && table[us]?.any (·.contains x) do continue
        -- a number over one that was not matched is about more than one round
        if (t.find? missed.contains).isSome then continue
        if let some ms := table[vs]? then
          if !ms.contains t then return some (t, ms)
      return none
    let some (t, ms) := found | break
    tool.note fun _ => s!"rounds: a match, depth {t.approxDepth}"
    -- The match is a statement of its own. The names in `t` are plain numbers in it.
    let attempt (m : Expr) : TacticM (Option Expr) := share tool g (eqNat t m) (fun x => t.containsFVar x.fvarId!) tac
    -- The same in the terms that an earlier call has given names (`w`): it may have proved the equation in this form.
    let plain (m : Expr) : MetaM (Expr × Option Expr) := g.withContext do
      let mut u := m
      let mut pf : Option Expr := none
      for (x, v, h) in names.reverse do
        if u.containsFVar x.fvarId! && (← x.fvarId!.getUserName).eraseMacroScopes == `w then
          let body := u.replace fun e => if e == x then some (.bvar 0) else none
          let step := mkApp6 (.const ``congrArg [1, 1]) nat nat v x (.lam `y nat body .default) (symNat x v (.fvar h))
          let u' := body.instantiate1 v
          pf := some (match pf with
            | none => step
            | some k => mkApp6 (.const ``Eq.trans [1]) nat u' u m step k)
          u := u'
      return (u, pf)
    let mut h? := none
    let mut m := default
    for m' in ms do
      let (u, eq?) ← plain m'
      if let some k := eq? then
        if let some h ← attempt u then
          h? := some (mkApp6 (.const ``Eq.trans [1]) nat t u m' h k)
          m := m'
          break
      if let some h ← attempt m' then
        h? := some h
        m := m'
        break
      tool.note fun _ => "rounds: not proved"
    let some h := h? | do
      failed := failed.insert t
      -- a sum or a product may be part of a word that is cut to its length
      unless t.isAppOfArity ``HAdd.hAdd 6 || t.isAppOfArity ``HMul.hMul 6 do missed := missed.insert t
      -- a few wrong guesses are cheap, many mean that the leaf is not of this kind
      wrong := wrong + 1
      if wrong > 8 then break
      continue
    g ← replace g t m h
    -- what is left of an argument is inside its two words
    if wide.contains t then failed := failed.insert t
    count := count + 1
    let halves := if m.isAppOfArity ``HAdd.hAdd 6 then #[m.getArg! 4, (m.getArg! 5).getArg! 5] else #[m]
    for x in halves do
      if !x.isFVar && ops tool x ≥ 2 && !found'.contains x then found' := found'.push x
    tool.note fun _ => "rounds: proved and replaced"
  -- a word of the run that the contract speaks of gets a name as well, the smaller ones first
  let mut given : Array (Expr × Expr) := #[]
  for t in found'.qsort fun a b => a.approxDepth < b.approxDepth do
    let t := given.foldl (fun t (u, x) => t.replace fun e => if e == u then some x else none) t
    let next ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      let some h ← tool.below t | return none
      let stmt ← withLocalDeclD `w nat fun w => withLocalDeclD `hw (ltN w (lit W)) fun hw => withLocalDeclD `he (eqNat w t) fun he => do
        mkForallFVars #[w, hw, he] (ty.replace fun e => if e == t then some w else none)
      let k ← mkFreshExprSyntheticOpaqueMVar stmt
      g.assign (mkApp3 k t h (reflNat t))
      return some k.mvarId!
    if let some g' := next then
      let (ids, g'') ← g'.introNP 3
      g := g''
      given := given.push (t, .fvar ids[0]!)
      if (← tool.loud) then
        let text := toString (← g.withContext (ppExpr t))
        tool.note fun _ => s!"rounds: named {text.replace "\n" " "}"
  tool.note fun _ => s!"rounds: {count} replaced, {given.size} words named"
  let (_, g') ← g.introNP facts.size
  replaceMainGoal [g']

/-- The first conditional in `e`, from the outside, with a condition about no bound variable. It may choose between states or between numbers. -/
def outer? (e : Expr) : Option Expr := e.find? fun t => t.isAppOfArity ``ite 5 && !t.hasLooseBVars

/-- How many conditionals are nested in `e`, one in a branch of the other. -/
partial def nested (e : Expr) : Nat := match outer? e with
  | some t => 1 + max (nested (t.getArg! 3)) (nested (t.getArg! 4))
  | none => 0

/-- The premises and the conclusion of a goal. -/
partial def pieces (e : Expr) : Array Expr := match e with
  | .forallE _ t b _ => #[t] ++ pieces b
  | .mdata _ b => pieces b
  | _ => #[e]

/-- A condition or its negation, proved by the questions in turn. A test of one round may be made of cases: it fails if each of them fails, which is
several short questions, and it holds if one of them or the whole is proved. -/
partial def decideProp (questions : Array (Expr → MetaM (Option Expr))) (c : Expr) : MetaM (Option (Bool × Expr)) := do
  if let some (ty, d, b) := c.app3? ``Eq then
    if ty.isConstOf ``Bool && d.isAppOfArity ``Decidable.decide 2 && b.isConstOf ``Bool.true then
      let (p, i) := (d.getArg! 0, d.getArg! 1)
      match ← decideProp questions p with
      | some (true, h) => return some (true, mkApp3 (.const ``decide_eq_true []) p i h)
      | some (false, h) => return some (false, .lam `e c (.app h (mkApp3 (.const ``of_decide_eq_true []) p i (.bvar 0))) .default)
      | none => return none
  if c.isAppOfArity ``Or 2 then
    let (p, q) := (c.getArg! 0, c.getArg! 1)
    let a? ← decideProp questions p
    if let some (true, h) := a? then return some (true, mkApp3 (.const ``Or.inl []) p q h)
    let b? ← decideProp questions q
    if let some (true, h) := b? then return some (true, mkApp3 (.const ``Or.inr []) p q h)
    if let (some (false, h), some (false, k)) := (a?, b?) then
      return some (false, mkApp4 (.const ``not_or_intro []) p q h k)
  for ask in questions do
    if let some h ← ask c then return some (true, h)
    if let some h ← ask (notE c) then return some (false, h)
  return none

/-- Take the branches of conditionals that the facts decide, in each premise and in the conclusion from the outside in, up to the first one
that they don't. A contract that looks at one round after the other has its rounds nested like this, and the inner conditions are the long ones. -/
def decideCases (tool : Tool) : TacticM Unit := do
  if (← getUnsolvedGoals).isEmpty then return
  let mut g ← getMainGoal
  let questions ← g.withContext tool.questions
  let mut stuck : Std.HashSet Expr := {}
  for _ in [0:256] do
    let (next, stuck') ← g.withContext do
      let mut stuck := stuck
      let goal ← instantiateMVars (← g.getType)
      for p in pieces goal do
        let some t := outer? p | continue
        let a := t.getAppArgs
        if stuck.contains a[1]! then continue
        let us := t.getAppFn.constLevels!
        let mut h? := none
        match ← decideProp questions a[1]! with
        | some (true, h) => h? := some (mkAppN (.const ``if_pos us) #[a[1]!, a[2]!, h, a[0]!, a[3]!, a[4]!])
        | some (false, h) => h? := some (mkAppN (.const ``if_neg us) #[a[1]!, a[2]!, h, a[0]!, a[3]!, a[4]!])
        | none => pure ()
        let some h := h? | stuck := stuck.insert a[1]!
        let r ← g.rewrite goal h
        return (some (← g.replaceTargetEq r.eNew r.eqProof), stuck)
      return (none, stuck)
    stuck := stuck'
    let some g' := next | break
    g := g'
  replaceMainGoal [g]

/-- A proof of `¬ t`, where `t` is made of cases that are each against the facts, and the number of cases that are not. A premise like "the test
holds now, or after a round, or after two" has one case for each round. -/
partial def against (ask : Expr → MetaM (Option Expr)) (t : Expr) : MetaM (Option Expr × Nat) := do
  if t.isAppOfArity ``Or 2 then
    let (a, m) ← against ask (t.getArg! 0)
    -- later rounds are longer, and as open as this one
    let (b, n) ← if a.isSome then against ask (t.getArg! 1) else pure (none, cases (t.getArg! 1))
    match a, b with
    | some a, some b => return (some (mkApp4 (.const ``not_or_intro []) (t.getArg! 0) (t.getArg! 1) a b), 0)
    | _, _ => return (none, min m 1 + n)
  if t.isAppOfArity ``And 2 then
    if let (some a, _) ← against ask (t.getArg! 0) then
      return (some (.lam `h t (.app a (.proj ``And 0 (.bvar 0))) .default), 0)
    if let (some b, _) ← against ask (t.getArg! 1) then
      return (some (.lam `h t (.app b (.proj ``And 1 (.bvar 0))) .default), 0)
    return (none, 1)
  -- a test that is still a Boolean
  if let some (ty, d, b) := t.app3? ``Eq then
    if ty.isConstOf ``Bool && d.isAppOfArity ``Decidable.decide 2 && b.isConstOf ``Bool.true then
      let (h?, n) ← against ask (d.getArg! 0)
      let some h := h? | return (none, n)
      return (some (.lam `e t (.app h (mkApp3 (.const ``of_decide_eq_true []) (d.getArg! 0) (d.getArg! 1) (.bvar 0))) .default), 0)
  match ← ask (notE t) with
  | some h => return (some h, 0)
  | none => return (none, 1)
where
  -- the test of one round may be made of cases itself
  cases (t : Expr) : Nat := if t.isAppOfArity ``Or 2 then 1 + cases (t.getArg! 1) else 1

/-- The names that stand in `e` as numbers of the contract: as a summand, a factor, or a side of a comparison. -/
partial def spoken (t' : Tool) (e : Expr) : Std.HashSet Expr := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut out : Std.HashSet Expr := {}
  let mut todo := #[e]
  while !todo.isEmpty do
    let x := todo.back!
    todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    match x with
    | .app .. =>
      let a := x.getAppArgs
      if let some c := x.getAppFn.constName? then
        -- not inside the words of the run
        if t'.isWord c || t'.isTest c then continue
        if [``HAdd.hAdd, ``HMul.hMul, ``HMod.hMod, ``HDiv.hDiv, ``LE.le, ``LT.lt].contains c && a.size ≥ 4 && a[0]! == nat then
          for y in a.extract (a.size - 2) a.size do if y.isFVar then out := out.insert y
      todo := todo ++ a |>.push x.getAppFn
    | .lam _ t b _ | .forallE _ t b _ => todo := todo.push t |>.push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return out

/-- When the words of the contract are found, what the run computed them from doesn't matter any more: the equation of a name that the
contract speaks of is dropped, and the name is a plain number with a bound. -/
def dropEquations (tool : Tool) : TacticM Unit := do
  if (← getUnsolvedGoals).isEmpty then return
  let g ← getMainGoal
  let all ← g.withContext do
    let mut ids : Array (FVarId × Expr) := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ← isProp ty then ids := ids.push (d.fvarId, ty)
    return ids
  -- the premises count as well: they are the contract's
  let mut said := spoken tool (← instantiateMVars (← g.getType))
  for (_, t) in all do
    if (t.find? (·.isAppOfArity ``ite 5)).isSome && (t.app3? ``Eq).all (·.1 != nat) then
      said := (spoken tool t).fold (·.insert ·) said
  let mut g := g
  -- a value of the result or of a byte that the function leaves is no such name: it has no bound among the hypotheses
  let bounded (x : Expr) : Bool := all.any fun (_, t) => t.isAppOfArity ``LT.lt 4 && t.getArg! 2 == x
  for (h, t) in all do
    if let some (_, x, v) := t.app3? ``Eq then
      if x.isFVar && said.contains x && bounded x && !v.containsFVar x.fvarId! then g ← (do try g.clear h catch _ => pure g)
  replaceMainGoal [g]

end RoundMatch
