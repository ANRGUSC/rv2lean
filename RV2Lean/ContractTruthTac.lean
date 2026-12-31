import RV2Lean.ContractFacts
import RV2Lean.ContractRuns
/-! Reads a goal about few input bits as truth tables, see `ContractTruth.lean` and `ContractTable.lean`. From ARM2Lean
(`Arm64/Prove/TruthTac.lean`). It is a search program: the kernel checks the proof that comes out.

`contract_truth` is the end of a path when the run has read a constant table at an index with many values. The contract is
evaluated as it stands: by bounds, for an input beyond every number that it is compared with, or by a truth table over the input bits
that the path leaves open, where the values from the tables are compared block by block. -/
open Lean Meta Elab Tactic
namespace RV2Lean.Contract.Truth
open RV2Lean.Contract

/-- `set_option trace.RV2Lean.contract true` shows where the time goes and why a rule isn't used. -/
def note (s : Unit → MetaM String) : MetaM Unit := do
  if ← isTracingEnabledFor `RV2Lean.contract then
    let s ← s ()
    trace[RV2Lean.contract] "{s}"

/-- The environment at the start of a leaf. Evaluation in the current one would wait until the kernel has checked all theorems so far. -/
initialize startEnv : IO.Ref (Option Environment) ← IO.mkRef none

/-- Weak head normal form of a closed term by the kernel's evaluator. What comes out is a guess that the final proof has to confirm. -/
def quickWhnf (e : Expr) : CoreM (Except Kernel.Exception Expr) := do
  if let some env ← startEnv.get then
    if let .ok r := Kernel.whnf env {} e then return .ok r
  return Kernel.whnf (← getEnv) {} e

/-- A fold over a list of runs: the element type, start and value of a run as functions, the value before the first run, the
list (one list, after nested folds are joined), and the proof that the term is `List.foldl (runStep lo v c) k0 L`. -/
structure RunsFold where
  α : Expr
  lo : Expr
  v : Expr
  k0 : Expr
  L : Expr
  prf : Expr
  /-- stretches of the list: the runs, and what follows them as the list is written -/
  parts : Array (Expr × Expr × Expr)
  deriving Inhabited

inductive TK where
  | lit (n : Nat)
  | atom (i : Nat)
  | add | mul | and | or | xor | sub | shl | shr | ite
  | mod (k : Nat) | div (k : Nat)
  | tab (f : Expr) (get : Expr) (vals : Array Nat) (k w : Nat)
  | runs (r : RunsFold)      -- the last run that starts at or before the argument
  | cast (h : Expr)          -- the expression equals that of the argument
  | same                     -- equal by evaluation
  | peq | plt | ple | pnot | pand | por | pimp | piff | ptrue | pfalse
  deriving Inhabited

structure TN where
  k : TK
  args : Array Nat
  e : Expr
  prop : Bool
  /-- depends on input bits (bit set of atoms) -/
  sup : Nat := 0
  deriving Inhabited

structure TAtom where
  e : Expr  -- a number
  w : Nat
  h : Expr  -- `e < 2 ^ w`
  deriving Inhabited

structure TSt where
  nodes : Array TN := #[]
  cache : Std.HashMap Expr Nat := {}
  atoms : Array TAtom := #[]
  fixed : Bool := false
  narrow : Expr → MetaM (Option (Nat × Expr)) := fun _ => return none
  /-- proves a side condition about few bits -/
  prove : Expr → MetaM (Option Expr) := fun _ => return none
  bits : Nat := 0
  limit : Nat := 40
  /-- read a fold over many sorted runs as one step function -/
  runs : Bool := false

abbrev TM := StateRefT TSt MetaM

def TM.push (n : TN) : TM Nat := do
  let s ← get
  let sup := n.args.foldl (fun x i => x ||| s.nodes[i]!.sup) n.sup
  set { s with nodes := s.nodes.push { n with sup } }
  return s.nodes.size

def closedNat? (e : Expr) : MetaM (Option Nat) := do
  if let some n := e.nat? <|> e.rawNatLit? then return some n
  if e.hasFVar || e.hasMVar then return none
  match ← quickWhnf e with
  | .ok r => return r.rawNatLit? <|> r.nat?
  | .error _ => return none
def log2? (n : Nat) : Option Nat := if n != 0 && 2 ^ n.log2 == n then some n.log2 else none

def isBV? (ty : Expr) : MetaM (Option Nat) := do
  let ty ← whnfR ty
  let_expr BitVec w := ty | return none
  closedNat? w

/-- Right side of an equation. -/
def eqRhs (h : Expr) : MetaM Expr := do
  let some (_, _, r) := (← instantiateMVars (← inferType h)).eq? | throwError "equation"
  return r

/-- One step of evaluation of a term that no rule covers. -/
def tStep? (e : Expr) : MetaM (Option Expr) := do
  let r ← whnfCore e
  if r != e then return some r
  if let .const n _ := e.getAppFn then
    if [`BitVec, `Nat, `Int].contains n.getPrefix && n != ``Nat.repeat then return none
  let some r ← unfoldDefinition? e | return none
  let r := (← whnfCore r)
  if r == e then return none else return some r

def boolEqT (e : Expr) : MetaM Expr := do return mkExpectedPropHint (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)) (← mkEq e (mkConst ``true))
def litEq (a : Expr) (n : Nat) : MetaM Expr := do
  let two ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit n]
  boolEqT (mkApp2 (mkConst ``Nat.beq) a two)
def litLe (a b : Nat) : MetaM Expr := boolEqT (mkApp2 (mkConst ``Nat.ble) (mkNatLit a) (mkNatLit b))

theorem sum_flip (a c r : Nat) : r * c + a = a + c * r := by rw [Nat.add_comm, Nat.mul_comm]

/-- Write a number as `a + c * r` with `a < c = 2 ^ j`. Gives `a`, `c`, `j`, `r`, the proof of `x = a + c * r` and of `a < 2 ^ j`. -/
partial def asSum (prove : Expr → MetaM (Option Expr)) (x : Expr) (fuel : Nat := 4) : MetaM (Option (Expr × Expr × Nat × Expr × Expr × Expr)) := do
  let x := x.consumeMData
  let fin (a c r h : Expr) : MetaM (Option (Expr × Expr × Nat × Expr × Expr × Expr)) := do
    let some n ← closedNat? c | return none
    let some j := log2? n | return none
    let lt ← mkAppM ``LT.lt #[a, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit j]]
    if let (``BitVec.toNat, #[w, b]) := a.getAppFnArgs then
      if let some w := ← closedNat? w then
        if w ≤ j then return some (a, c, j, r, h, mkExpectedPropHint (← mkAppM ``tn_lt #[b, mkNatLit j, ← litLe w j]) lt)
    let some hl ← prove lt | return none
    return some (a, c, j, r, h, hl)
  match x.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    if let (``HMul.hMul, #[_, _, _, _, c, r]) := b.getAppFnArgs then
      if (← closedNat? c).isSome then return ← fin a c r (← mkEqRefl x)
    if let (``HMul.hMul, #[_, _, _, _, r, c]) := a.getAppFnArgs then
      if (← closedNat? c).isSome then return ← fin b c r (mkApp3 (mkConst ``sum_flip) b c r)
    return none
  | (``BitVec.toNat, #[_, y]) =>
    let (``HAppend.hAppend, #[_, _, _, _, u, v]) := y.getAppFnArgs | return none
    let h ← mkAppM ``tn_app #[u, v]
    let some (a, c, j, r, h', hl) ← asSum prove (← eqRhs h) | return none
    return some (a, c, j, r, ← mkEqTrans h h', hl)
  | (n, _) =>
    if fuel == 0 || n == .anonymous || [``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HSub.hSub, ``ite, ``List.getD, ``HAnd.hAnd, ``HOr.hOr, ``HXor.hXor].contains n then return none
    let some x' ← tStep? x | return none
    asSum prove x' (fuel - 1)

theorem ite_eq_left_side {α : Type} {c : Prop} [Decidable c] (a b d : α) : ((if c then a else b) = d) = if c then a = d else b = d := by split <;> rfl
theorem eq_comm' {α : Type} (a b : α) : (a = b) = (b = a) := propext ⟨Eq.symm, Eq.symm⟩
theorem some_none {α : Type} (x : α) : (some x = none) = False := by simp
theorem none_some {α : Type} (x : α) : (none = some x) = False := by simp

/-- The cells of a list that is written out: each suffix with its first element, and what the list ends with. -/
partial def listCells (l : Expr) (max : Nat := 100000) : MetaM (Array (Expr × Expr)) := do
  let mut out := #[]
  let mut l := l.consumeMData
  while out.size < max do
    match l.getAppFnArgs with
    | (``List.cons, #[_, x, xs]) => out := out.push (l, x); l := xs.consumeMData
    | (``List.nil, _) => return out
    | _ =>
      let l' ← whnf l
      if l' == l then throwError "runs: a list that is not written out"
      l := l'
  throwError "runs: too long"

/-- Reads `List.foldl f k0 L` with values in `Nat` as a fold over runs `(start, value)`: `f k p` is `v p` when `lo p ≤ c` and `k`
otherwise. A fold over a list of lists of runs counts as one over all of them. `none` if the term has another shape or fewer than
`least` runs. Gives the number `c` and the fold. -/
partial def runsFold? (e : Expr) (least : Nat) : MetaM (Option (Expr × RunsFold)) := do
  let_expr List.foldl β α f k0 L := e | return none
  unless β.isConstOf ``Nat do return none
  if L.hasFVar || k0.hasFVar || L.hasMVar then return none
  let natTy := mkConst ``Nat
  -- the body of a step with names for the value so far and the run
  let step (f α : Expr) (k : Expr → Expr → Expr → MetaM (Option (Expr × RunsFold))) : MetaM (Option (Expr × RunsFold)) :=
    withLocalDeclD `k natTy fun kv => withLocalDeclD `p α fun p => do k kv p ((← whnfCore (mkApp2 f kv p)).consumeMData)
  step f α fun kv p body => do
    if body.isAppOfArity ``List.foldl 5 then
      let #[_, α', g, k', L'] := body.getAppArgs | return none
      -- a list of lists
      unless k' == kv && !g.containsFVar kv.fvarId! && !g.containsFVar p.fvarId! do return none
      unless L' == p do return none
      let flat := mkApp2 (mkConst ``List.flatten [Level.zero]) α' L
      let e' := mkApp5 (mkConst ``List.foldl [Level.zero, Level.zero]) natTy α' g k0 flat
      let some (c, r) ← one e' natTy α' g k0 flat (some L) step | return none
      let h := mkExpectedPropHint (mkAppN (mkConst ``foldl_flat) #[α', natTy, g, L, k0]) (← mkEq e e')
      return some (c, { r with prf := ← mkEqTrans h r.prf })
    else one e natTy α f k0 L none step
where
  /-- One fold whose steps are conditional values. `outer` is the list of lists when `L` is its flattening. -/
  one (e natTy α f k0 L : Expr) (outer : Option Expr)
      (step : Expr → Expr → (Expr → Expr → Expr → MetaM (Option (Expr × RunsFold))) → MetaM (Option (Expr × RunsFold))) : MetaM (Option (Expr × RunsFold)) := do
    step f α fun kv p body => do
      -- a run that is taken apart by a match: its parts are projections
      let body ← (if body.isAppOfArity ``ite 5 then pure body else do
        let_expr Prod a b := ← whnfR α | pure body
        let us := α.getAppFn.constLevels!
        let pr := mkApp4 (mkConst ``Prod.mk us) a b (mkApp3 (mkConst ``Prod.fst us) a b p) (mkApp3 (mkConst ``Prod.snd us) a b p)
        whnfCore (mkApp2 f kv pr))
      let_expr ite _ cond inst x y := body.consumeMData | return none
      let cond ← whnfR cond
      let some (l, r, lt) := (match cond.getAppFnArgs with
        | (``LE.le, #[t, _, l, r]) => if t.isConstOf ``Nat then some (l, r, false) else none
        | (``LT.lt, #[t, _, l, r]) => if t.isConstOf ``Nat then some (l, r, true) else none
        | (``Nat.le, #[l, r]) => some (l, r, false)
        | (``Nat.lt, #[l, r]) => some (l, r, true)
        | _ => none : Option (Expr × Expr × Bool)) | return none
      let has (z : Expr) : Bool := z.containsFVar p.fvarId!
      let hasK (z : Expr) : Bool := z.containsFVar kv.fvarId!
      if hasK l || hasK r then return none
      -- `flip`: the condition is `c < start`, and its first case keeps the value
      let some (start, c, flip) ← (do
        if has l && !has r then
          if lt then return some (← mkAdd l (mkNatLit 1), r, false) else return some (l, r, false)
        if has r && !has l then
          if lt then return some (r, l, true) else return some (← mkAdd r (mkNatLit 1), l, true)
        return none : MetaM (Option (Expr × Expr × Bool))) | return none
      let (val, keep) := if flip then (y, x) else (x, y)
      unless keep == kv && !hasK val do return none
      let lo ← mkLambdaFVars #[p] start
      let v ← mkLambdaFVars #[p] val
      if lo.hasFVar || v.hasFVar then return none
      let stepE := mkAppN (mkConst ``runStep) #[α, lo, v, c, kv, p]
      let condE ← if flip then mkAppM ``LT.lt #[c, (mkApp lo p).headBeta] else mkAppM ``LE.le #[(mkApp lo p).headBeta, c]
      let inst ← mkExpectedTypeHint inst (mkApp (mkConst ``Decidable) condE)
      let hs := mkAppN (mkConst (if flip then ``runStep_flip else ``runStep_ite)) #[α, lo, v, c, kv, p, inst]
      let hf ← mkLambdaFVars #[kv, p] (mkExpectedPropHint hs (← mkEq (mkApp2 f kv p) stepE))
      let e' := mkApp5 (mkConst ``List.foldl [Level.zero, Level.zero]) natTy α (mkAppN (mkConst ``runStep) #[α, lo, v, c]) k0 L
      let prf := mkExpectedPropHint (mkAppN (mkConst ``foldl_step) #[α, f, lo, v, c, hf, L, k0]) (← mkEq e e')
      -- the stretches, at most 128 runs each: the runs, the rest, and the whole as it is written
      let mut parts := #[]
      let mut total := 0
      let append (a b : Expr) : Expr := mkApp6 (mkConst ``HAppend.hAppend [Level.zero, Level.zero, Level.zero]) (mkApp (mkConst ``List [Level.zero]) α)
        (mkApp (mkConst ``List [Level.zero]) α) (mkApp (mkConst ``List [Level.zero]) α)
        (mkApp2 (mkConst ``instHAppendOfAppend [Level.zero]) (mkApp (mkConst ``List [Level.zero]) α) (mkApp (mkConst ``List.instAppend [Level.zero]) α)) a b
      -- one written list with `after` behind it
      let cut (l : Expr) (after : Option Expr) : MetaM (Array (Expr × Expr × Expr) × Nat) := do
        let cells ← listCells l
        let withRest (x : Expr) : Expr := match after with | some a => append x a | none => x
        if cells.size ≤ 128 && after.isSome then return (#[(l, after.get!, withRest l)], cells.size)
        let nil := mkApp (mkConst ``List.nil [Level.zero]) α
        let mut out := #[]
        let mut i := 0
        while i < cells.size do
          let m := min 128 (cells.size - i)
          let mut c := nil
          for j in (List.range m).reverse do c := mkApp3 (mkConst ``List.cons [Level.zero]) α cells[i + j]!.2 c
          let rest := if i + m < cells.size then cells[i + m]!.1 else nil
          out := out.push (c, withRest rest, withRest (if i == 0 then l else cells[i]!.1))
          i := i + m
        return (out, cells.size)
      match outer with
      | none =>
        let (ps, n) ← cut L none
        parts := ps; total := n
      | some Ls =>
        let flatE (x : Expr) : Expr := mkApp2 (mkConst ``List.flatten [Level.zero]) α x
        let cells ← listCells Ls
        for i in [0:cells.size] do
          let listNil := mkApp (mkConst ``List.nil [Level.zero]) (mkApp (mkConst ``List [Level.zero]) α)
          let after := flatE (if i + 1 < cells.size then cells[i + 1]!.1 else listNil)
          let (ps, n) ← cut cells[i]!.2 (some after)
          parts := parts ++ ps; total := total + n
      if total < least then return none
      return some (c, { α, lo, v, k0, L, prf, parts })

mutual
partial def rNat (e : Expr) : TM Nat := do
  let e := e.consumeMData
  if let some i := (← get).cache[e]? then return i
  let i ← go e
  modify fun s => { s with cache := s.cache.insert e i }
  return i
where
  bin (k : TK) (a b : Expr) (e : Expr) : TM Nat := do
    let x ← rNat a; let y ← rNat b
    TM.push { k, args := #[x, y], e, prop := false }
  viaEq (e : Expr) (h : Expr) : TM Nat := do
    let r ← rNat (← eqRhs h)
    TM.push { k := .cast h, args := #[r], e, prop := false }
  /-- `a / 1` -/
  viaRfl' (e a : Expr) : TM Nat := do viaEq e (mkExpectedPropHint (mkApp (mkConst ``Nat.div_one) a) (← mkEq e a))
  viaRfl (e e' : Expr) : TM Nat := do
    viaEq e (mkExpectedPropHint (← mkEqRefl e) (← mkEq e e'))
  atom (e x : Expr) (w : Nat) : TM Nat := do
    if let some i := (← get).nodes.findIdx? fun n => n.k matches .atom _ && n.e.appArg! == x then
      return ← TM.push { k := .same, args := #[i], e, prop := false }
    if (← get).fixed then throwError "new atom {e}"
    let (w, h) ← match ← (← get).narrow e with
      | some (k, h) => if k < w then pure (k, h) else pure (w, ← mkAppM ``BitVec.isLt #[x])
      | none => pure (w, ← mkAppM ``BitVec.isLt #[x])
    let s ← get
    if s.bits + w > s.limit then throwError "too many input bits: {e}"
    set { s with atoms := s.atoms.push { e, w, h }, bits := s.bits + w }
    TM.push { k := .atom s.atoms.size, args := #[], e, prop := false, sup := 1 <<< s.atoms.size }
  /-- `f i` for a closed `f` where `i` has few bits. -/
  table (e f i : Expr) : TM Nat := do
    let x ← rNat i
    -- the width of the index is known after evaluation, so all of its bits up to 12
    TM.push { k := .tab f f #[] 0 0, args := #[x], e, prop := false }
  go (e : Expr) : TM Nat := do
    if let some n ← closedNat? e then return ← TM.push { k := .lit n, args := #[], e, prop := false }
    match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => bin .add a b e
    | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      if (← closedNat? b).isNone then
        if let (``HPow.hPow, #[_, _, _, _, two, y]) := b.getAppFnArgs then
          if (← closedNat? two) == some 2 then
            let x ← rNat a; let y ← rNat y
            return ← TM.push { k := .shl, args := #[x, y], e, prop := false }
      bin .mul a b e
    | (``HSub.hSub, #[_, _, _, _, a, b]) => bin .sub a b e
    | (``HAnd.hAnd, #[_, _, _, _, a, b]) => bin .and a b e
    | (``HOr.hOr, #[_, _, _, _, a, b]) => bin .or a b e
    | (``HXor.hXor, #[_, _, _, _, a, b]) => bin .xor a b e
    | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``pow_shl #[a, b])
    | (``HShiftRight.hShiftRight, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``pow_shr #[a, b])
    | (``HMod.hMod, #[_, _, _, _, a, b]) =>
      let some n ← closedNat? b | throwError "mod {e}"
      let some k := log2? n | throwError "mod {e}"
      let f ← withLocalDeclD `x (mkConst ``Nat) fun x => do mkLambdaFVars #[x] (← mkAppM ``HMod.hMod #[x, b])
      if let (``HDiv.hDiv, #[_, _, _, _, x, d]) := a.getAppFnArgs then
        if let some q := (← closedNat? d).bind log2? then
          if let some (u, c, j, r, h, hl) ← asSum (← get).prove x then
            if j ≤ q then
              let f ← withLocalDeclD `x (mkConst ``Nat) fun x => do mkLambdaFVars #[x] (← mkAppM ``HMod.hMod #[← mkAppM ``HDiv.hDiv #[x, d], b])
              let g ← withLocalDeclD `x (mkConst ``Nat) fun x => do mkLambdaFVars #[x] (← mkAppM ``HMod.hMod #[x, b])
              let h2 ← mkAppOptM ``sum_div #[some u, some r, some c, some d, some (mkNatLit j), some (mkNatLit q), some hl, some (← litEq c j), some (← litEq d q), some (← litLe j q)]
              let h ← mkEqTrans (← mkCongrArg f h) (← mkCongrArg g h2)
              let some (_, _, rhs) := (← instantiateMVars (← inferType h)).eq? | throwError "sum"
              return ← viaEq e (mkExpectedPropHint h (← mkEq e rhs.headBeta))
            return ← viaEq e (← mkAppOptM ``div_low #[some x, some d, some b, some (mkNatLit q), some (mkNatLit k), some (← litEq d q), some (← litEq b k)])
      if let some (u, c, j, r, h, hl) ← asSum (← get).prove a then
        if j ≤ k then
          return ← viaEq e (← mkEqTrans (← mkCongrArg f h) (← mkAppOptM ``sum_mod #[some u, some r, some c, some b, some (mkNatLit j), some (mkNatLit k), some hl, some (← litEq c j), some (← litEq b k), some (← litLe j k)]))
        else return ← viaEq e (← mkEqTrans (← mkCongrArg f h) (← mkAppOptM ``sum_low #[some u, some r, some c, some b, some (mkNatLit j), some (mkNatLit k), some (← litEq c j), some (← litEq b k), some (← litLe k j)]))
      let x ← rNat a
      TM.push { k := .mod k, args := #[x], e, prop := false }
    | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      match ← closedNat? b with
      | some n =>
        if let (``HDiv.hDiv, #[_, _, _, _, x, c]) := a.getAppFnArgs then
          if (← closedNat? c).isSome then return ← viaEq e (mkApp3 (mkConst ``Nat.div_div_eq_div_mul) x c b)
        if n == 1 then return ← viaRfl' e a
        let some k := log2? n | throwError "div {e}"
        if let some (u, c, j, r, h, hl) ← asSum (← get).prove a then
          if j ≤ k then
            let f ← withLocalDeclD `x (mkConst ``Nat) fun x => do mkLambdaFVars #[x] (← mkAppM ``HDiv.hDiv #[x, b])
            return ← viaEq e (← mkEqTrans (← mkCongrArg f h) (← mkAppOptM ``sum_div #[some u, some r, some c, some b, some (mkNatLit j), some (mkNatLit k), some hl, some (← litEq c j), some (← litEq b k), some (← litLe j k)]))
        let x ← rNat a
        TM.push { k := .div k, args := #[x], e, prop := false }
      | none =>
        let (``HPow.hPow, #[_, _, _, _, two, y]) := b.getAppFnArgs | throwError "div {e}"
        unless (← closedNat? two) == some 2 do throwError "div {e}"
        let x ← rNat a; let y ← rNat y
        TM.push { k := .shr, args := #[x, y], e, prop := false }
    -- the words of the run, with the numbers written out
    | (``V.add, #[a, b]) => viaRfl e (Auto.modN (Auto.addN a b) (mkNatLit Auto.two32))
    | (``V.mul, #[a, b]) => viaRfl e (Auto.modN (Auto.mulN a b) (mkNatLit Auto.two32))
    | (``V.shl, #[a, b]) => match ← closedNat? b with
      | some k => viaRfl e (Auto.modN (Auto.mulN a (mkNatLit (2 ^ (k % 32)))) (mkNatLit Auto.two32))
      | none => unfold e
    | (``V.shr, #[a, b]) => match ← closedNat? b with
      | some k => viaRfl e (Auto.divN a (mkNatLit (2 ^ (k % 32))))
      | none => unfold e
    | (``V.byte, #[a, b]) => match ← closedNat? b with
      | some k => viaRfl e (Auto.modN (Auto.divN a (mkNatLit (256 ^ k))) (mkNatLit 256))
      | none => unfold e
    | (``V.tab, #[T, n, i]) =>
      if (← closedNat? i).isSome || T.hasFVar || n.hasFVar then unfold e
      else table e (mkLambda `i .default (mkConst ``Nat) (mkApp3 (mkConst ``V.tab) T n (.bvar 0))) i
    | (``Min.min, #[_, _, a, b]) => viaEq e (← mkAppM ``Nat.min_def #[] >>= fun h => return mkApp2 h a b)
    | (``Max.max, #[_, _, a, b]) => viaEq e (← mkAppM ``Nat.max_def #[] >>= fun h => return mkApp2 h a b)
    | (``ite, #[_, p, _, a, b]) =>
      let c ← rProp p
      match (← get).nodes[c]!.k with
      | _ =>
        let x ← rNat a; let y ← rNat b
        TM.push { k := .ite, args := #[c, x, y], e, prop := false }
    | (``cond, #[_, b, x, y]) => viaEq e (← mkAppM ``cond_ite #[b, x, y])
    | (``List.foldl, _) =>
      if (← get).runs then
        -- a list that can't be read as runs is unfolded, as any other term
        if let some (c, r) ← (try runsFold? e 256 catch _ => pure none : MetaM _) then
          let x ← rNat c
          return ← TM.push { k := .runs r, args := #[x], e, prop := false }
      unfold e
    | (``Bool.toNat, #[b]) => viaEq e (← mkAppM ``tn_boolNat #[b])
    | (``Int.toNat, #[y]) =>
      if y.isAppOfArity ``BitVec.toInt 2 then viaEq e (← mkAppM ``tn_toInt_toNat #[y.appArg!]) else unfold e
    | (``List.getD, #[_, l, i, d]) =>
      if !l.hasFVar && !d.hasFVar && (← closedNat? i).isNone then
        let f := mkLambda `i .default (mkConst ``Nat) (mkApp4 e.getAppFn (mkConst ``Nat) l (.bvar 0) d)
        table e f i
      else unfold e
    | (``BitVec.toNat, #[w, x]) =>
      let x := x.consumeMData
      let some wn ← closedNat? w | throwError "width {w}"
      match x.getAppFnArgs with
      | (``BitVec.ofNat, #[_, n]) => viaEq e (← mkAppM ``BitVec.toNat_ofNat #[n, w])
      | (``BitVec.ofNatLT, #[_, n, _]) =>
        let r ← rNat n
        TM.push { k := .same, args := #[r], e, prop := false }
      | (``HAdd.hAdd, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``BitVec.toNat_add #[a, b])
      | (``HSub.hSub, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``tn_sub #[a, b])
      | (``HMul.hMul, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``BitVec.toNat_mul #[a, b])
      | (``Neg.neg, #[_, _, a]) => viaEq e (← mkAppM ``tn_neg #[a])
      | (``HAnd.hAnd, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``BitVec.toNat_and #[a, b])
      | (``HOr.hOr, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``BitVec.toNat_or #[a, b])
      | (``HXor.hXor, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``BitVec.toNat_xor #[a, b])
      | (``Complement.complement, #[_, _, a]) => viaEq e (← mkAppM ``tn_not #[a])
      | (``HShiftLeft.hShiftLeft, #[_, t, _, _, a, n]) =>
        if (← whnfR t).isAppOf ``BitVec then viaEq e (← mkAppM ``tn_shl #[a, ← mkAppM ``BitVec.toNat #[n]]) else viaEq e (← mkAppM ``tn_shl #[a, n])
      | (``HShiftRight.hShiftRight, #[_, t, _, _, a, n]) =>
        if (← whnfR t).isAppOf ``BitVec then viaEq e (← mkAppM ``tn_shr #[a, ← mkAppM ``BitVec.toNat #[n]]) else viaEq e (← mkAppM ``tn_shr #[a, n])
      | (``BitVec.sshiftRight, #[_, a, n]) => viaEq e (← mkAppM ``tn_asr #[a, n])
      | (``BitVec.rotateRight, #[_, a, n]) => viaEq e (← mkAppM ``tn_ror #[a, n])
      | (``BitVec.extractLsb', #[_, o, n, a]) => viaEq e (← mkAppM ``tn_ext #[a, o, n])
      | (``BitVec.setWidth, #[_, v, a]) => viaEq e (← mkAppM ``BitVec.toNat_setWidth #[v, a])
      | (``BitVec.zeroExtend, #[_, v, a]) => viaEq e (← mkAppM ``BitVec.toNat_setWidth #[v, a])
      | (``BitVec.truncate, #[_, v, a]) => viaEq e (← mkAppM ``BitVec.toNat_setWidth #[v, a])
      | (``BitVec.signExtend, #[_, v, a]) => viaEq e (← mkAppOptM ``tn_sext #[none, some v, some a])
      | (``HAppend.hAppend, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``tn_app #[a, b])
      | (``BitVec.append, #[_, _, a, b]) => viaEq e (← mkAppM ``tn_app #[a, b])
      | (``BitVec.ofBool, #[b]) => viaEq e (← mkAppM ``tn_ofBool #[b])
      | (``ite, #[_, p, inst, a, b]) => viaEq e (← mkAppOptM ``tn_ite #[none, some a, some b, some p, some inst])
      | (``cond, #[_, b, u, v]) =>
        let r ← rNat (← mkAppM ``BitVec.toNat #[← mkAppM ``ite #[← mkEq b (mkConst ``true), u, v]])
        TM.push { k := .cast (← mkCongrArg (mkApp (mkConst ``BitVec.toNat) w) (← mkAppM ``cond_ite #[b, u, v])), args := #[r], e, prop := false }
      | (``List.getD, #[t, l, i, d]) =>
        if !l.hasFVar && !d.hasFVar && (← closedNat? i).isNone then
          let f := mkLambda `i .default (mkConst ``Nat) (mkApp2 e.getAppFn w (mkApp4 x.getAppFn t l (.bvar 0) d))
          table e f i
        else if (← closedNat? i).isSome && !l.isFVar then
          let l' ← whnfList l ((← closedNat? i).get! + 1)
          let some x' := nth l' ((← closedNat? i).get!) d | atom e x wn
          let r ← rNat (mkApp2 e.getAppFn w x')
          TM.push { k := .same, args := #[r], e, prop := false }
        else atom e x wn
      | _ =>
        if x.isFVar then atom e x wn else
        match ← tStep? x with
        | some x' =>
          let r ← rNat (mkApp2 e.getAppFn w x')
          TM.push { k := .same, args := #[r], e, prop := false }
        | none => atom e x wn
    | _ => unfold e
  bvW (a : Expr) : MetaM Expr := do
    let_expr BitVec w := ← whnfR (← inferType a) | throwError "width"
    return w
  unfold (e : Expr) : TM Nat := do
    let some e' ← tStep? e | throwError "number {e}"
    let r ← rNat e'
    TM.push { k := .same, args := #[r], e, prop := false }
  whnfList (l : Expr) (n : Nat) : MetaM Expr := do
    if n == 0 then return l
    let l ← whnf l
    let_expr List.cons t x xs := l | return l
    return mkApp3 l.getAppFn t x (← whnfList xs (n - 1))
  nth (l : Expr) (i : Nat) (d : Expr) : Option Expr :=
    match l.getAppFnArgs with
    | (``List.cons, #[_, x, xs]) => if i == 0 then some x else nth xs (i - 1) d
    | (``List.nil, _) => some d
    | _ => none

partial def rProp (e : Expr) : TM Nat := do
  let e := e.consumeMData
  if let some i := (← get).cache[e]? then return i
  let i ← go e
  modify fun s => { s with cache := s.cache.insert e i }
  return i
where
  viaEq (e : Expr) (h : Expr) : TM Nat := do
    let r ← rProp (← eqRhs h)
    TM.push { k := .cast h, args := #[r], e, prop := true }
  same (e e' : Expr) : TM Nat := do
    let r ← rProp e'
    TM.push { k := .same, args := #[r], e, prop := true }
  binN (k : TK) (a b : Expr) (e : Expr) : TM Nat := do
    let x ← rNat a; let y ← rNat b
    TM.push { k, args := #[x, y], e, prop := true }
  binP (k : TK) (a b : Expr) (e : Expr) : TM Nat := do
    let x ← rProp a; let y ← rProp b
    TM.push { k, args := #[x, y], e, prop := true }
  toN (a : Expr) : MetaM Expr := mkAppM ``BitVec.toNat #[a]
  isNat (t : Expr) : MetaM Bool := return (← whnfR t).isConstOf ``Nat
  go (e : Expr) : TM Nat := do
    if let .forallE _ p q _ := e then
      if q.hasLooseBVars then throwError "quantifier"
      return ← binP .pimp p q e
    match e.getAppFnArgs with
    | (``True, _) => TM.push { k := .ptrue, args := #[], e, prop := true }
    | (``False, _) => TM.push { k := .pfalse, args := #[], e, prop := true }
    | (``And, #[p, q]) => binP .pand p q e
    | (``Or, #[p, q]) => binP .por p q e
    | (``Not, #[p]) => do let x ← rProp p; TM.push { k := .pnot, args := #[x], e, prop := true }
    | (``Ne, #[t, a, b]) => same e (mkNot (mkApp3 (mkConst ``Eq [1]) t a b))
    | (``Iff, #[p, q]) => do
      let r ← rProp (← mkEq p q)
      TM.push { k := .cast (← mkAppM ``propext #[← mkAppM ``Iff.intro #[← mkAppM ``propext #[], ← mkAppM ``Eq.to_iff #[]]]), args := #[r], e, prop := true }
    | (``LT.lt, #[t, _, a, b]) =>
      if ← isNat t then binN .plt a b e else if (← isBV? t).isSome then same e (← mkAppM ``LT.lt #[← toN a, ← toN b])
      else if (← whnfR t).isConstOf ``Int then intOrder e a b true else throwError "order {e}"
    | (``LE.le, #[t, _, a, b]) =>
      if ← isNat t then binN .ple a b e else if (← isBV? t).isSome then same e (← mkAppM ``LE.le #[← toN a, ← toN b])
      else if (← whnfR t).isConstOf ``Int then intOrder e a b false else throwError "order {e}"
    | (``GT.gt, #[_, _, a, b]) => same e (← mkAppM ``LT.lt #[b, a])
    | (``GE.ge, #[_, _, a, b]) => same e (← mkAppM ``LE.le #[b, a])
    | (``ite, #[_, p, inst, a, b]) => viaEq e (mkApp4 (mkConst ``itep) p a b inst)
    | (``Eq, #[t, a, b]) =>
      if ← isNat t then return ← binN .peq a b e
      if (← isBV? t).isSome then return ← viaEq e (← mkAppM ``bv_eq #[a, b])
      let t ← whnfR t
      if t.isProp then return ← binP .piff a b e
      if t.isConstOf ``Int then
        if a.isAppOf ``BitVec.toInt && b.isAppOf ``BitVec.toInt then return ← viaEq e (← mkAppM ``tint_eq #[a.appArg!, b.appArg!])
      if t.isAppOfArity ``Option 1 then
        -- a value that may be missing
        match a.getAppFnArgs, b.getAppFnArgs with
        | (``ite, #[_, p, inst, x, y]), _ => return ← viaEq e (← mkAppOptM ``ite_eq_left_side #[none, some p, some inst, some x, some y, some b])
        | _, (``ite, _) => return ← viaEq e (← mkAppOptM ``eq_comm' #[none, some a, some b])
        | (``Option.none, _), (``Option.none, _) => return ← viaEq e (← mkAppM ``eq_self #[a])
        | (``Option.some, #[_, x]), (``Option.none, _) => return ← viaEq e (← mkAppM ``some_none #[x])
        | (``Option.none, _), (``Option.some, #[_, x]) => return ← viaEq e (← mkAppM ``none_some #[x])
        | (``Option.some, #[_, x]), (``Option.some, #[_, y]) => return ← viaEq e (← mkAppM ``Option.some.injEq #[x, y])
        | _, _ => throwError "equation {e}"
      unless t.isConstOf ``Bool do throwError "equation {e}"
      if b.isConstOf ``false then return ← viaEq e (← mkAppM ``eq_ff #[a])
      unless b.isConstOf ``true do return ← viaEq e (← mkAppM ``bool_eq #[a, b])
      match a.getAppFnArgs with
      | (``Bool.true, _) => same' e (mkConst ``True) (← mkDecideProof (← mkEq e (mkConst ``True)))
      | (``Bool.false, _) => same' e (mkConst ``False) (← mkDecideProof (← mkEq e (mkConst ``False)))
      | (``Bool.and, #[x, y]) => viaEq e (mkApp2 (mkConst ``and_tt) x y)
      | (``Bool.or, #[x, y]) => viaEq e (mkApp2 (mkConst ``or_tt) x y)
      | (``Bool.not, #[x]) => viaEq e (mkApp (mkConst ``not_tt) x)
      | (``Bool.xor, #[x, y]) => viaEq e (mkApp2 (mkConst ``xor_tt) x y)
      | (``Decidable.decide, #[p, inst]) => viaEq e (mkApp2 (mkConst ``dec_tt) p inst)
      | (``BEq.beq, #[_, _, x, y]) => viaEq e (← mkAppM ``beq_tt #[x, y])
      | (``bne, #[_, _, x, y]) => viaEq e (← mkAppM ``bne_tt #[x, y])
      | (``ite, #[_, p, inst, x, y]) => viaEq e (mkApp4 (mkConst ``ite_tt) p inst x y)
      | (``cond, #[_, c, x, y]) => viaEq e (← mkAppM ``congrArg #[← withLocalDeclD `b (mkConst ``Bool) fun b => do mkLambdaFVars #[b] (← mkEq b (mkConst ``true)), ← mkAppM ``cond_ite #[c, x, y]])
      | (``BitVec.msb, #[_, x]) => viaEq e (← mkAppM ``msb_true #[x])
      | (``BitVec.getLsbD, #[_, x, i]) => viaEq e (← mkAppM ``bit_true #[x, i])
      | (``Nat.testBit, #[x, i]) => viaEq e (← mkAppM ``test_tt #[x, i])
      | (``BitVec.ult, #[_, x, y]) => viaEq e (← mkAppM ``ult_true #[x, y])
      | (``BitVec.ule, #[_, x, y]) => viaEq e (← mkAppM ``ule_true #[x, y])
      | (``BitVec.slt, #[_, x, y]) => viaEq e (← mkAppM ``slt_tt #[x, y])
      | (``BitVec.sle, #[_, x, y]) => viaEq e (← mkAppM ``sle_tt #[x, y])
      | _ =>
        let some a' ← tStep? a | throwError "condition {e}"
        same e (mkApp3 e.getAppFn (mkConst ``Bool) a' b)
    | _ =>
      let some e' ← tStep? e | throwError "proposition {e}"
      same e e'
  same' (e e' h : Expr) : TM Nat := do
    let r ← rProp e'
    TM.push { k := .cast h, args := #[r], e, prop := true }
  /-- A signed value of a word against an integer literal. -/
  intOrder (e a b : Expr) (isLt : Bool) : TM Nat := do
    let (x, c, left) ← (match a.isAppOfArity ``BitVec.toInt 2, b.isAppOfArity ``BitVec.toInt 2, a.int?, b.int? with
      | true, _, _, some c => pure (a.appArg!, c, true)
      | _, true, some c, _ => pure (b.appArg!, c, false)
      | _, _, _, _ => throwError "order {e}" : TM (Expr × Int × Bool))
    let some w ← isBV? (← inferType x) | throwError "order {e}"
    if w == 0 || c + 2 ^ (w - 1) < 0 then throwError "order {e}"
    let n := (c + 2 ^ (w - 1)).toNat
    let wE := (if left then a else b).appFn!.appArg!
    let hw ← mkDecideProof (← mkAppM ``Ne #[wE, mkNatLit 0])
    let intTy := mkConst ``Int
    let nE := mkNatLit n
    let hn := mkApp2 (mkConst ``Eq.refl [1]) intTy (← mkAppOptM ``Nat.cast #[some intTy, none, some nE])
    let lem := match left, isLt with
      | true, true => ``tint_lt_lit | true, false => ``tint_le_lit | false, true => ``lit_lt_tint | false, false => ``lit_le_tint
    viaEq e (mkAppN (mkConst lem) #[wE, hw, x, if left then b else a, nE, hn])
end

/-- Value of a node: tables, the same as an expression, the proof. -/
structure TVal where
  l : List Nat := []
  le : Expr
  h : Expr
  deriving Inhabited

def listE (l : List Nat) : Expr :=
  l.foldr (fun n e => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkRawNatLit n) e) (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))
def tRfl : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)

def trimL (l : List Nat) : List Nat := (l.reverse.dropWhile (· == 0)).reverse

/-! ### Tables at an index of many bits: the block rule of `Blocks.lean` -/

/-- A number of the node graph as `c + ch * (t / 2 ^ o) + cl * (t % 2 ^ o) + cr * R`, where `t` is the only input and `R` the
value of the table node `r`, whose index the low bits do not reach. `rm` bounds `R`. A guess: it is proved afterwards. -/
structure Aff where
  c : Nat := 0
  ch : Nat := 0
  cl : Nat := 0
  cr : Nat := 0
  r : Option Nat := none
  rm : Nat := 0
  deriving Inhabited

/-- The shape `fun i => V.tab T n i`: the table and the bytes of an entry. -/
def tabShape? (f : Expr) : Option (Expr × Nat) :=
  match f with
  | .lam _ _ b _ =>
    match b.getAppFnArgs with
    | (``V.tab, #[T, n, i]) => if i == .bvar 0 && !T.hasLooseBVars then (n.nat? <|> n.rawNatLit?).map (T, ·) else none
    | _ => none
  | _ => none

/-- The guess for every node, for blocks of `2 ^ o` assignments of `N` input bits. -/
def affOf (st : TSt) (N o : Nat) : Array (Option Aff) := Id.run do
  let two := 2 ^ o
  let ub (f : Aff) : Nat := f.c + f.ch * (2 ^ (N - o) - 1) + f.cl * (two - 1) + f.cr * f.rm
  let isConst (f : Aff) : Bool := f.ch == 0 && f.cl == 0 && f.cr == 0
  let isAtom (f : Aff) : Bool := f.c == 0 && f.ch == two && f.cl == 1 && f.cr == 0
  let scale (m : Nat) (f : Aff) : Aff := { f with c := m * f.c, ch := m * f.ch, cl := m * f.cl, cr := m * f.cr }
  let modk (k : Nat) (f : Aff) : Option Aff :=
    if ub f < 2 ^ k then some f else if isAtom f && k == o then some { cl := 1 } else none
  let mut out : Array (Option Aff) := #[]
  for i in [0:st.nodes.size] do
    let n := st.nodes[i]!
    let arg (j : Nat) : Option Aff := (out[n.args[j]!]?).getD none
    let r : Option Aff :=
      if n.prop then none else
      match n.k with
      | .lit k => some { c := k }
      | .atom _ => some { ch := two, cl := 1 }
      | .add =>
        match arg 0, arg 1 with
        | some x, some y =>
          if x.cr != 0 && y.cr != 0 && x.r != y.r then none
          else some { c := x.c + y.c, ch := x.ch + y.ch, cl := x.cl + y.cl, cr := x.cr + y.cr, r := x.r <|> y.r, rm := max x.rm y.rm }
        | _, _ => none
      | .mul =>
        match arg 0, arg 1 with
        | some x, some y => if isConst x then some (scale x.c y) else if isConst y then some (scale y.c x) else none
        | _, _ => none
      | .mod k => (arg 0).bind (modk k)
      | .div k =>
        match arg 0 with
        | some x => if isAtom x && k == o then some { ch := 1 } else if isConst x then some { c := x.c / 2 ^ k } else none
        | none => none
      | .and =>
        match arg 0, arg 1 with
        | some x, some y => if isConst y then (log2? (y.c + 1)).bind fun k => modk k x else none
        | _, _ => none
      | .cast _ => arg 0
      | .same => arg 0
      | .tab f _ _ _ _ =>
        match arg 0, tabShape? f with
        | some x, some (_, bytes) =>
          if x.cl != 0 || x.cr != 0 then none else some { cr := 1, r := some i, rm := 2 ^ (8 * bytes) - 1 }
        | _, _ => none
      | _ => none
    out := out.push r
  return out

/-- Linear arithmetic over the given facts only. -/
def omegaFacts (facts : Array Expr) (goal : Expr) : MetaM (Option Expr) := do
  let saved ← saveState
  try
    let tys ← facts.mapM fun f => do instantiateMVars (← inferType f)
    let ty ← tys.foldrM (fun t ty => mkArrow t ty) goal
    let m ← mkFreshExprMVar ty
    let known := (← getLCtx).getFVarIds
    let (_, g) ← m.mvarId!.introN facts.size
    let g? ← g.withContext g.falseOrByContra
    if let some g := g? then
      let new ← g.withContext do return (← getLCtx).foldl (init := []) fun l d => if known.contains d.fvarId then l else d.toExpr :: l
      g.withContext do Lean.Elab.Tactic.Omega.omega new g {}
    return some (mkAppN (← instantiateMVars m) facts)
  catch ex =>
    saved.restore
    let _ := ex
    return none

/-- For linear arithmetic: a remainder that changes nothing is said so. The node facts `l = r % m` (a node before its
arguments) are read from the arguments up; where `r < m` follows from the facts read so far, `r % m = r` joins them. A chain of
several remainders with a product in between is otherwise beyond `omega`, which eliminates exactly only at coefficient one. -/
def modFree (base nf : Array Expr) : MetaM (Array Expr) := do
  let mut below := base
  let mut extra := #[]
  for f in nf.reverse do
    below := below.push f
    let ty ← instantiateMVars (← inferType f)
    let some (α, _, r) := ty.eq? | continue
    unless α.isConstOf ``Nat do continue
    let (``HMod.hMod, #[_, _, _, _, x, m]) := r.getAppFnArgs | continue
    if let some h ← omegaFacts below (← mkAppM ``LT.lt #[x, m]) then
      let same := mkExpectedPropHint (← mkAppM ``Nat.mod_eq_of_lt #[h]) (← mkEq r x)
      below := below.push same
      extra := extra.push same
  return nf ++ extra

/-- A theorem of its own, so that the kernel gives back what it keeps of the numbers of one check before the next. -/
def auxThm (ty h : Expr) : MetaM Expr := do
  Auto.addTheorem (← instantiateMVars ty) (← instantiateMVars h)

/-- A closed number, computed by the kernel's evaluator. -/
def kernelNat (e : Expr) : MetaM Nat := do
  match ← quickWhnf e with
  | .ok r =>
    match r.rawNatLit? <|> r.nat? with
    | some n => return n
    | none => throwError "block: no number"
  | .error _ => throwError "block: evaluation failed"

/-- `F 0`, .., `F (n - 1)` for a closed `F` with values below `2 ^ 64`, a stretch at a time. -/
def evalVals (F : Expr) (n : Nat) (step : Nat := 512) : MetaM (Array Nat) := do
  let mut out := #[]
  let mut j := 0
  while j < n do
    let m := min step (n - j)
    let v ← kernelNat (mkApp3 (mkConst ``packVals) F (mkRawNatLit j) (mkRawNatLit m))
    for i in [0:m] do out := out.push ((v >>> (64 * i)) % 2 ^ 64)
    j := j + m
  return out

/-- `∀ j, j < n → Q j` from stretches of `step` indices. `part j0 m` proves `∀ i, i < m → Q (j0 + i)`. -/
def uptoParts (Q : Expr) (n step : Nat) (part : Nat → Nat → MetaM Expr) : MetaM Expr := do
  let mut h := mkApp (mkConst ``upto_zero) Q
  let mut j := 0
  while j < n do
    let m := min step (n - j)
    let p ← part j m
    h := mkAppN (mkConst ``upto_more) #[Q, mkRawNatLit j, mkRawNatLit m, h, p]
    j := j + m
  return h

/-- The equations of the nodes below `root` that linear arithmetic can use: what a node equals in terms of its
arguments where that is not visible in the term, and the bound of a value read from a table. Tables are not entered. -/
partial def nodeFacts (st : TSt) (root : Nat) : MetaM (Array Expr) := do
  let mut out := #[]
  let mut seen : Std.HashSet Nat := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let i := todo.back!
    todo := todo.pop
    if seen.contains i then continue
    seen := seen.insert i
    let n := st.nodes[i]!
    if n.prop then
      todo := todo ++ n.args
      continue
    let ce (j : Nat) : Expr := st.nodes[n.args[j]!]!.e
    match n.k with
    | .tab f _ _ _ _ =>
      if let some (T, bytes) := tabShape? f then
        let m := mkNatLit (2 ^ (8 * bytes))
        out := out.push (mkExpectedPropHint (mkAppN (mkConst ``lt_tab) #[T, mkNatLit bytes, ce 0, m, Auto.reflNat m]) (← mkAppM ``LT.lt #[n.e, m]))
    | .cast h =>
      -- in the words of the term: `h` may name the same word by another operation
      out := out.push (mkExpectedPropHint h (← mkEq n.e (ce 0)))
      todo := todo.push n.args[0]!
    | .same =>
      out := out.push (mkExpectedPropHint (← mkEqRefl n.e) (← mkEq n.e (ce 0)))
      todo := todo.push n.args[0]!
    | .ite =>
      -- a conditional value is an unknown for linear arithmetic: its two cases
      if let #[α, c, inst, x, y] := n.e.getAppArgs then
        out := out.push (mkAppN (mkConst ``ite_imp_pos) #[α, c, inst, x, y])
        out := out.push (mkAppN (mkConst ``ite_imp_neg) #[α, c, inst, x, y])
      todo := todo ++ n.args
    | .and =>
      if let .lit c := st.nodes[n.args[1]!]!.k then
        if let some k := log2? (c + 1) then
          let rhs ← mkAppM ``HMod.hMod #[ce 0, mkNatLit (2 ^ k)]
          out := out.push (mkExpectedPropHint (mkApp2 (mkConst ``Nat.and_two_pow_sub_one_eq_mod) (ce 0) (mkNatLit k)) (← mkEq n.e rhs))
      todo := todo ++ n.args
    | _ =>
      -- a factor or a summand that is a number, but not written as one: linear arithmetic needs the number
      if (n.k matches .add | .mul | .sub) && n.args.size == 2 then
        let args := n.e.getAppArgs
        if args.size == 6 then
          let litOf (j : Nat) : Option Nat := match st.nodes[n.args[j]!]!.k with | .lit k => some k | _ => none
          let plain (x : Expr) : Bool := (x.nat? <|> x.rawNatLit?).isSome
          let a' := match litOf 0 with | some k => if plain args[4]! then args[4]! else mkNatLit k | none => args[4]!
          let b' := match litOf 1 with | some k => if plain args[5]! then args[5]! else mkNatLit k | none => args[5]!
          if a' != args[4]! || b' != args[5]! then
            let e' := mkAppN n.e.getAppFn (((args.extract 0 4).push a').push b')
            out := out.push (mkExpectedPropHint (← mkEqRefl n.e) (← mkEq n.e e'))
      todo := todo ++ n.args
  return out

/-- Bit planes of the values: plane `b` has bit `j` set when bit `b` of `vs[j]` is set. -/
def planesOf (vs : Array Nat) : List Nat := Id.run do
  let w := vs.foldl (fun w v => max w (if v == 0 then 0 else v.log2 + 1)) 1
  let mut out := []
  for b in (List.range w).reverse do
    let mut p := 0
    for j in (List.range vs.size).reverse do
      p := 2 * p + (if vs[j]!.testBit b then 1 else 0)
    out := p :: out
  return out

/-- Truth tables for values that are read from a constant table at an index of many bits (`TV.blk`).
There is one input `t` of `N` bits, `a` is the assignment with `hN : a < 2 ^ N` and `hat : a / 2 ^ 0 % 2 ^ N = t`.
For a table node whose index is `q0 + S * (base (t / 2 ^ o) + t % 2 ^ o)`, where `base` may read a first table at an
index that depends on `t / 2 ^ o` only, every node above it that is a function of its value alone gets its tables here:
the answer maps such nodes (those that other nodes use) to their tables, and the nodes below are not needed any more. -/
def blockVals (st : TSt) (N : Nat) (a hN hat : Expr) (upper : Expr → MetaM (Option (Nat × Expr))) (roots : Array Nat) : MetaM (Std.HashMap Nat TVal) := do
  let mut out : Std.HashMap Nat TVal := {}
  if st.atoms.size != 1 then return out
  let at_ := st.atoms[0]!
  let t := at_.e
  unless t.isAppOfArity ``BitVec.toNat 2 do return out
  let natTy := mkConst ``Nat
  let need0 : Std.HashSet Nat := Id.run do
    let mut need : Std.HashSet Nat := {}
    for r in roots do need := need.insert r
    for i in (List.range st.nodes.size).reverse do
      if need.contains i then for j in st.nodes[i]!.args do need := need.insert j
    return need
  -- what the facts say about the size of the input
  let mut U := 2 ^ N - 1
  let mut facts : Array Expr := #[mkExpectedPropHint at_.h (← mkAppM ``LT.lt #[t, mkNatLit (2 ^ N)])]
  if let some (u, h) ← upper t then
    facts := facts.push (mkExpectedPropHint h (← mkAppM ``LE.le #[t, mkNatLit u]))
    U := min U u
  let two (k : Nat) : MetaM Expr := mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit k]
  let mut cands : Array Nat := #[]
  for n in st.nodes do
    match n.k with
    | .div k => if 0 < k && k < N && !cands.contains k then cands := cands.push k
    | .mod k => if 0 < k && k < N && !cands.contains k then cands := cands.push k
    | _ => pure ()
  if 8 < N && !cands.contains 8 then cands := cands.push 8
  let tRfl' := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  let mut planned : Std.HashSet Nat := {}
  for o in cands do
    let aff := affOf st N o
    for ti in [0:st.nodes.size] do
      unless need0.contains ti do continue
      if planned.contains ti then continue
      let .tab f _ _ _ _ := st.nodes[ti]!.k | continue
      let idxN := st.nodes[ti]!.args[0]!
      let some ix := aff[idxN]! | continue
      if ix.cl == 0 || (ix.cr == 0 && ix.ch == 0) then continue
      let S := ix.cl
      if ix.cr % S != 0 || ix.ch % S != 0 then continue
      let some (T2, bytes) := tabShape? f | continue
      let q0 := ix.c % S; let d' := ix.c / S; let A' := ix.cr / S; let B' := ix.ch / S
      let saved ← saveState
      try
        let H := min (2 ^ (N - o)) (U / 2 ^ o + 1)
        note fun _ => return s!"{← IO.monoMsNow} tt: block: start, table node {ti}"
        let xh ← mkAppM ``HDiv.hDiv #[t, ← two o]
        let xl ← mkAppM ``HMod.hMod #[t, ← two o]
        let cond ← mkAppM ``LT.lt #[xh, mkNatLit H]
        let some hH ← omegaFacts facts cond | throwError "block: bound of the high part"
        let idxE := st.nodes[idxN]!.e
        -- `A' * R + B' * h + d'`, the first entry of the block
        let lin (R hv : Expr) : MetaM Expr := do
          let s ← mkMul (mkNatLit B') hv
          let s ← if A' == 0 then pure s else mkAdd (← mkMul (mkNatLit A') R) s
          mkAdd s (mkNatLit d')
        let full (R : Expr) : MetaM Expr := do
          mkAdd (mkNatLit q0) (← mkMul (mkNatLit S) (← mkAdd (← lin R xh) xl))
        -- the first table
        let mut rd1 : Expr → Expr := id
        let mut i1v := mkNatLit 0
        let mut e3 : Option Expr := none
        let mut p1 := 0; let mut q1 := 0
        let mut rE := mkNatLit 0
        if A' != 0 then
          let some ri := ix.r | throwError "block: first table"
          let .tab f1 _ _ _ _ := st.nodes[ri]!.k | throwError "block: first table"
          let some (T1, bytes1) := tabShape? f1 | throwError "block: first table"
          let i1 := st.nodes[ri]!.args[0]!
          let some a1 := aff[i1]! | throwError "block: first index"
          p1 := a1.ch; q1 := a1.c
          rd1 := fun i => mkApp3 (mkConst ``V.tab) T1 (mkNatLit bytes1) i
          i1v ← mkAdd (← mkMul (mkNatLit a1.ch) xh) (mkNatLit a1.c)
          let some h1 ← omegaFacts (facts ++ (← modFree facts (← nodeFacts st i1))) (← mkEq st.nodes[i1]!.e i1v) | throwError "block: first index"
          rE := st.nodes[ri]!.e
          let e3a ← mkCongrArg f1 h1
          e3 := some (mkExpectedPropHint e3a (← mkEq rE (rd1 i1v)))
        let some e2 ← omegaFacts (facts ++ (← modFree facts (← nodeFacts st idxN))) (← mkEq idxE (← full rE)) | throwError "block: index"
        let rd1' := rd1; let i1v' := i1v
        let e3' := e3
        let e2 ← match e3' with
          | some h3 => do
            let ctx ← withLocalDeclD `R natTy fun R => do mkLambdaFVars #[R] (← full R)
            mkEqTrans e2 (mkExpectedPropHint (← mkCongrArg ctx h3) (← mkEq (← full rE) (← full (rd1' i1v'))))
          | none => pure e2
        let p1' := p1; let q1' := q1
        let baseE ← withLocalDeclD `h natTy fun hv => do
          let R := rd1' (← mkAdd (← mkMul (mkNatLit p1') hv) (mkNatLit q1'))
          mkLambdaFVars #[hv] (← lin R hv)
        -- where the blocks start, and how many entries they reach
        let bases ← evalVals baseE H
        note fun _ => return s!"{← IO.monoMsNow} tt: block: first entries of {H} blocks"
        let n := bases.foldl max 0 + 2 ^ o
        let rd2 (i : Expr) : Expr := mkApp3 (mkConst ``V.tab) T2 (mkNatLit bytes) i
        -- the nodes above the table that are functions of its index alone
        let mut body : Std.HashMap Nat Expr := {}
        let mut ceq : Std.HashMap Nat Expr := {}
        let inst (b : Expr) : Expr := b.instantiate1 idxE
        body := body.insert ti (rd2 (.bvar 0))
        ceq := ceq.insert ti (mkExpectedPropHint (← mkEqRefl st.nodes[ti]!.e) (← mkEq st.nodes[ti]!.e (rd2 idxE)))
        for j in [ti + 1:st.nodes.size] do
          let n := st.nodes[j]!
          if n.prop || n.args.isEmpty then continue
          let inC (c : Nat) : Bool := body.contains c
          let isLit (c : Nat) : Bool := st.nodes[c]!.k matches .lit _
          unless n.args.any inC do continue
          unless n.args.all fun c => inC c || isLit c do continue
          let c0 := n.args[0]!
          let args := n.e.getAppArgs
          let binary : Bool := n.k matches .add | .mul | .and | .or | .xor | .sub
          let unary : Bool := n.k matches .mod _ | .div _
          if (binary || unary) && args.size == 6 then
            let fn := mkAppN n.e.getAppFn (args.extract 0 4)
            if binary then
              let c1 := n.args[1]!
              let b0 := if inC c0 then body[c0]! else args[4]!
              let b1 := if inC c1 then body[c1]! else args[5]!
              let bd := mkApp2 fn b0 b1
              let pr ← if inC c0 && inC c1 then mkCongr (← mkCongrArg fn ceq[c0]!) ceq[c1]!
                else if inC c0 then mkCongrArg (mkLambda `z .default natTy (mkApp2 fn (.bvar 0) args[5]!)) ceq[c0]!
                else mkCongrArg (mkApp fn args[4]!) ceq[c1]!
              body := body.insert j bd
              ceq := ceq.insert j (mkExpectedPropHint pr (← mkEq n.e (inst bd)))
            else
              let bd := mkApp2 fn body[c0]! args[5]!
              let pr ← mkCongrArg (mkLambda `z .default natTy (mkApp2 fn (.bvar 0) args[5]!)) ceq[c0]!
              body := body.insert j bd
              ceq := ceq.insert j (mkExpectedPropHint pr (← mkEq n.e (inst bd)))
          else match n.k with
            | .cast h =>
              body := body.insert j body[c0]!
              ceq := ceq.insert j (mkExpectedPropHint (← mkEqTrans h ceq[c0]!) (← mkEq n.e (inst body[c0]!)))
            | .same =>
              body := body.insert j body[c0]!
              ceq := ceq.insert j (mkExpectedPropHint ceq[c0]! (← mkEq n.e (inst body[c0]!)))
            | .tab f3 _ _ _ _ =>
              let some (T3, bytes3) := tabShape? f3 | continue
              let bd := mkApp3 (mkConst ``V.tab) T3 (mkNatLit bytes3) body[c0]!
              body := body.insert j bd
              ceq := ceq.insert j (mkExpectedPropHint (← mkCongrArg f3 ceq[c0]!) (← mkEq n.e (inst bd)))
            | _ => continue
        -- the nodes that the rest of the goal uses
        let mut done := false
        for fi in [ti:st.nodes.size] do
          unless body.contains fi do continue
          if out.contains fi then continue
          unless (List.range st.nodes.size).any fun p => need0.contains p && !body.contains p && st.nodes[p]!.args.contains fi do continue
          let bd := body[fi]!
          let F ← withLocalDeclD `j natTy fun jv => do
            mkLambdaFVars #[jv] (bd.instantiate1 (← mkAdd (mkNatLit q0) (← mkMul (mkNatLit S) jv)))
          let vs ← evalVals F n
          note fun _ => return s!"{← IO.monoMsNow} tt: block: values of {n} entries"
          let Pl := planesOf vs
          let PlE := listE Pl
          let ones := 2 ^ 2 ^ o - 1
          let Z := Pl.map fun p => Id.run do
            let mut z := 0
            for h in (List.range H).reverse do
              z := z * 2 ^ 2 ^ o + ((p >>> bases[h]!) &&& ones)
            return z
          let ZE := listE Z
          note fun _ => return s!"{← IO.monoMsNow} tt: block: tables"
          let nE := mkRawNatLit n
          let oE := mkNatLit o
          -- the planes hold `F`
          let Qpl ← withLocalDeclD `j natTy fun jv => do
            mkLambdaFVars #[jv] (← mkEq (mkApp2 (mkConst ``val) jv PlE) (mkApp F jv))
          let hPl ← uptoParts Qpl n 512 fun j0 m => do
            let pred ← withLocalDeclD `i natTy fun iv => do
              let at_ ← mkAdd (mkRawNatLit j0) iv
              mkLambdaFVars #[iv] (mkApp3 (mkConst ``eqBits) (mkApp F at_) at_ PlE)
            let hc ← auxThm (← mkEq (mkApp2 (mkConst ``allB) (mkRawNatLit m) pred) (mkConst ``true)) tRfl'
            return mkAppN (mkConst ``planes_part) #[F, PlE, mkRawNatLit j0, mkRawNatLit m, hc]
          note fun _ => return s!"{← IO.monoMsNow} tt: block: planes checked"
          -- the blocks of the tables are stretches of the planes
          let pB ← withLocalDeclD `h natTy fun hv => do
            mkLambdaFVars #[hv] (mkAppN (mkConst ``blkOk) #[oE, nE, baseE, ZE, PlE, hv])
          let Qb ← withLocalDeclD `h natTy fun hv => do
            mkLambdaFVars #[hv] (← mkEq (mkAppN (mkConst ``blkOk) #[oE, nE, baseE, ZE, PlE, hv]) (mkConst ``true))
          let hB ← uptoParts Qb H 128 fun h0 m => do
            let pred ← withLocalDeclD `i natTy fun iv => do
              mkLambdaFVars #[iv] (mkAppN (mkConst ``blkOk) #[oE, nE, baseE, ZE, PlE, ← mkAdd (mkRawNatLit h0) iv])
            let hc ← auxThm (← mkEq (mkApp2 (mkConst ``allB) (mkRawNatLit m) pred) (mkConst ``true)) tRfl'
            return mkAppN (mkConst ``part_of) #[pB, mkRawNatLit h0, mkRawNatLit m, hc]
          note fun _ => return s!"{← IO.monoMsNow} tt: block: blocks checked"
          let HE := mkNatLit H
          let blk := mkAppN (mkConst ``TV.blk) #[a, mkNatLit N, oE, HE, nE, t, ZE, PlE, F, baseE, hN, hat, hPl, hB, tRfl']
          -- the node is that value
          let thenE := mkApp F (← mkAdd (mkApp baseE xh) xl)
          let dec ← synthInstance (mkApp (mkConst ``Decidable) cond)
          let ifT := mkApp5 (mkConst ``ite [Level.one]) natTy cond dec thenE (mkNatLit 0)
          let hif := mkAppN (mkConst ``ite_pos') #[cond, dec, hH, thenE, mkNatLit 0]
          let fE := st.nodes[fi]!.e
          let byteF := mkLambda `i .default natTy bd
          let e12 ← mkEqTrans ceq[fi]! (mkExpectedPropHint (← mkCongrArg byteF e2) (← mkEq (inst bd) thenE))
          let castEq := mkExpectedPropHint (← mkEqTrans e12 (← mkEqSymm (mkExpectedPropHint hif (← mkEq ifT thenE)))) (← mkEq fE ifT)
          let h := mkAppN (mkConst ``TV.cast) #[a, ZE, ifT, fE, blk, castEq]
          let h ← auxThm (mkApp3 (mkConst ``TV) a ZE fE) h
          note fun _ => return s!"{← IO.monoMsNow} tt: block: done"
          out := out.insert fi { l := Z, le := ZE, h }
          done := true
          note fun _ => return s!"tt: block rule, node {fi}: blocks of 2^{o}, {H} of them, {n} entries, {Pl.length} planes"
        unless done do throwError "block: no use"
        planned := planned.insert ti
      catch ex =>
        saved.restore
        note fun _ => return s!"tt: block rule not used: {← ex.toMessageData.toString}"
  return out

/-! ### Conditions that bounds decide

A condition built from comparisons of a number with literals, where the facts bound the number on one side of every
literal: for an input beyond all the ranges that a contract lists, no table of inputs is needed. -/

/-- What the facts say about an input: `L ≤ x` and `x ≤ U`, as tight as linear arithmetic gives them. -/
structure Range where
  x : Expr
  lo : Nat
  hlo : Expr
  hi : Nat
  hhi : Expr

/-- Lower and upper bound of a number with proofs `L ≤ t` and `t ≤ U`, from the bounds of the inputs and what the term is made of. -/
def termBounds (t : Expr) (inputs : Array Range) (hyps : Array Expr) : MetaM (Option (Nat × Expr) × Option (Nat × Expr)) := do
  let saved ← saveState
  try
    let (root, st) ← (rNat t).run { limit := 4096 }
    let mut facts ← nodeFacts st root
    let mut los : Array Nat := #[]
    let mut his : Array Nat := #[]
    for at_ in st.atoms do
      facts := facts.push at_.h
      his := his.push (2 ^ at_.w - 1)
      if let some r := inputs.find? (·.x == at_.e) then
        facts := (facts.push r.hlo).push r.hhi
        los := los.push r.lo
        his := his.push r.hi
    -- conditions of the contract that hold in the branch
    for h in hyps do
      let ty ← instantiateMVars (← inferType h)
      let body := (ty.not?).getD ty
      let (x, y) ← (match body.getAppFnArgs with
        | (``LE.le, #[_, _, l, r]) | (``LT.lt, #[_, _, l, r]) | (``Eq, #[_, l, r]) => pure (l, r)
        | _ => pure (h, h) : MetaM (Expr × Expr))
      if x == h then continue
      let α ← whnfR (← inferType x)
      if α.isConstOf ``Int then
        -- a signed value: what it is as a number
        for s in [x, y] do
          if s.isAppOfArity ``BitVec.toInt 2 then
            let d ← mkAppM ``BitVec.toInt_eq_toNat_cond #[s.appArg!]
            facts := (facts.push (← mkAppM ``eq_ite_pos #[d])).push (← mkAppM ``eq_ite_neg #[d])
      if α.isConstOf ``Int || α.isConstOf ``Nat then facts := facts.push h
    note fun _ => return s!"bounds: {facts.size} facts, lower {los}, upper {his}, of {((toString (← ppExpr t)).replace "\n" " ").take 120}"
    let mut lo : Option (Nat × Expr) := none
    for L in los.qsort (· > ·) do
      if L == 0 then continue
      if let some h ← omegaFacts facts (← mkAppM ``LE.le #[mkNatLit L, t]) then lo := some (L, h); break
    let mut hi : Option (Nat × Expr) := none
    for U in (his.push 0).qsort (· < ·) do
      if let some h ← omegaFacts facts (← mkAppM ``LE.le #[t, mkNatLit U]) then hi := some (U, h); break
    return (lo, hi)
  catch ex =>
    saved.restore
    note fun _ => return s!"bounds: {← ex.toMessageData.toString}"
    return (none, none)

/-- What the evaluation by bounds knows: the facts, the bounds found so far, and how many steps are left. -/
structure BCx where
  inputs : Array Range
  hyps : Array Expr
  cache : IO.Ref (Std.HashMap Expr (Option (Nat × Expr) × Option (Nat × Expr)))
  fuel : IO.Ref Nat

/-- `if c then a else b` when the condition is decided, or when both cases have the same value. `eval` gives the value of a
branch with its proof, `toE` writes a value as a term. -/
def bIte {β : Type} [BEq β] (cx : BCx) (α c inst a b : Expr) (decide? : BCx → Expr → MetaM (Option (Bool × Expr)))
    (eval : BCx → Expr → MetaM (Option (β × Expr))) (toE : β → Expr) : MetaM (Option (β × Expr)) := do
  match ← decide? cx c with
  | some (true, hc) =>
    let some (v, ha) ← eval cx a | return none
    return some (v, mkAppN (mkConst ``ite_val_pos) #[α, c, inst, a, b, toE v, hc, ha])
  | some (false, hc) =>
    let some (v, hb) ← eval cx b | return none
    return some (v, mkAppN (mkConst ``ite_val_neg) #[α, c, inst, a, b, toE v, hc, hb])
  | none =>
    -- both cases, each with what the condition says
    let some (v, ha) ← withLocalDeclD `hc c fun x => do
        let some (v, h) ← eval { cx with hyps := cx.hyps.push x, cache := ← IO.mkRef {} } a | return none
        return some (v, ← mkLambdaFVars #[x] h) | return none
    let some (v', hb) ← withLocalDeclD `hc (mkNot c) fun x => do
        let some (v, h) ← eval { cx with hyps := cx.hyps.push x, cache := ← IO.mkRef {} } b | return none
        return some (v, ← mkLambdaFVars #[x] h) | return none
    unless v == v' do return none
    return some (v, mkAppN (mkConst ``ite_val_same) #[α, c, inst, a, b, toE v, ha, hb])

mutual
/-- A proposition that bounds decide: `(true, proof)` or `(false, proof of the negation)`. -/
partial def bProp (cx : BCx) (p : Expr) : MetaM (Option (Bool × Expr)) := do
  let p := p.consumeMData
  let rflB := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  let bounds (t : Expr) : MetaM (Option (Nat × Expr) × Option (Nat × Expr)) := do
    if let some b := (← cx.cache.get)[t]? then return b
    let b ← termBounds t cx.inputs cx.hyps
    cx.cache.modify (·.insert t b)
    return b
  let lit (x : Expr) : MetaM (Option Nat) := do
    if let some n := x.nat? <|> x.rawNatLit? then return some n
    if x.hasFVar then return none else closedNat? x
  let cmp (isLe : Bool) (a b : Expr) : MetaM (Option (Bool × Expr)) := do
    match ← lit a, ← lit b with
    | some x, some y =>
      -- two numbers
      let holds := if isLe then x ≤ y else x < y
      let h ← mkDecideProof (if holds then p else mkNot p)
      return some (holds, h)
    | none, some c =>
      let (lo, hi) ← bounds a
      if let some (U, hU) := hi then
        if isLe && U ≤ c then return some (true, mkAppN (mkConst ``le_of_ub) #[b, mkNatLit U, a, rflB, hU])
        if !isLe && U < c then return some (true, mkAppN (mkConst ``lt_of_ub) #[b, mkNatLit U, a, rflB, hU])
      if let some (L, hL) := lo then
        if isLe && c < L then return some (false, mkAppN (mkConst ``not_le_of_lb) #[b, mkNatLit L, a, rflB, hL])
        if !isLe && c ≤ L then return some (false, mkAppN (mkConst ``not_lt_of_lb) #[b, mkNatLit L, a, rflB, hL])
      return none
    | some c, none =>
      if isLe && c == 0 then return some (true, mkExpectedPropHint (mkApp (mkConst ``Nat.zero_le) b) p)
      let (lo, hi) ← bounds b
      if let some (L, hL) := lo then
        if isLe && c ≤ L then return some (true, mkAppN (mkConst ``le_of_lb) #[a, mkNatLit L, b, rflB, hL])
        if !isLe && c < L then return some (true, mkAppN (mkConst ``lt_of_lb) #[a, mkNatLit L, b, rflB, hL])
      if let some (U, hU) := hi then
        if isLe && U < c then return some (false, mkAppN (mkConst ``not_le_of_ub) #[a, mkNatLit U, b, rflB, hU])
        if !isLe && U ≤ c then return some (false, mkAppN (mkConst ``not_lt_of_ub) #[a, mkNatLit U, b, rflB, hU])
      return none
    | none, none => return none
  match p.getAppFnArgs with
  | (``LE.le, #[ty, _, a, b]) => if (← whnfR ty).isConstOf ``Nat then cmp true a b else return none
  | (``LT.lt, #[ty, _, a, b]) => if (← whnfR ty).isConstOf ``Nat then cmp false a b else return none
  | (``Eq, #[ty, b, tt]) =>
    unless (← whnfR ty).isConstOf ``Bool && tt.isConstOf ``true do return none
    match ← bBool cx b with
    | some (true, h) => return some (true, h)
    | some (false, h) => return some (false, ← mkAppM ``Bool.ne_true_of_eq_false #[h])
    | none => return none
  | (``Not, #[q]) =>
    match ← bProp cx q with
    | some (true, h) => return some (false, ← mkAppM ``not_not_intro #[h])
    | some (false, h) => return some (true, h)
    | none => return none
  | (``And, #[_, _]) => return ← arith cx p
  | _ => return none
where
  /-- A condition with several comparisons, also of signed values: linear arithmetic over the facts. -/
  arith (cx : BCx) (p : Expr) : MetaM (Option (Bool × Expr)) := do
    let saved ← saveState
    try
      -- the words whose signed or unsigned values the condition reads
      let mut words : Array Expr := #[]
      let mut todo := #[p]
      while !todo.isEmpty do
        let e := todo.back!; todo := todo.pop
        if (e.isAppOfArity ``BitVec.toInt 2 || e.isAppOfArity ``BitVec.toNat 2) && !e.hasLooseBVars then
          unless words.contains e.appArg! do words := words.push e.appArg!
        else match e with
          | .app f a => todo := (todo.push f).push a
          | .mdata _ b => todo := todo.push b
          | _ => pure ()
      let mut facts : Array Expr := #[]
      for w in words do
        let d ← mkAppM ``BitVec.toInt_eq_toNat_cond #[w]
        facts := (facts.push (← mkAppM ``eq_ite_pos #[d])).push (← mkAppM ``eq_ite_neg #[d])
        let (root, st) ← (rNat (← mkAppM ``BitVec.toNat #[w])).run { limit := 4096 }
        facts := facts ++ (← nodeFacts st root)
        for at_ in st.atoms do
          facts := facts.push at_.h
          if let some r := cx.inputs.find? (·.x == at_.e) then facts := (facts.push r.hlo).push r.hhi
      if let some h ← omegaFacts facts (mkNot p) then return some (false, h)
      if let some h ← omegaFacts facts p then return some (true, h)
      return none
    catch _ => saved.restore; return none

/-- The value of a Boolean term that bounds of its numbers decide, with the proof of `e = value`. What the term is made of is
unfolded a step at a time, so a contract is evaluated as it stands. -/
partial def bBool (cx : BCx) (e : Expr) : MetaM (Option (Bool × Expr)) := do
  let e := e.consumeMData
  if (← cx.fuel.get) == 0 then return none
  cx.fuel.modify (· - 1)
  let boolE (b : Bool) : Expr := mkConst (if b then ``true else ``false)
  match e.getAppFnArgs with
  | (``Bool.true, _) => return some (true, ← mkEqRefl e)
  | (``Bool.false, _) => return some (false, ← mkEqRefl e)
  | (``Bool.and, #[x, y]) =>
    let rx ← bBool cx x
    if let some (false, hx) := rx then return some (false, mkApp3 (mkConst ``band_ff_l) x y hx)
    let ry ← bBool cx y
    if let some (false, hy) := ry then return some (false, mkApp3 (mkConst ``band_ff_r) x y hy)
    match rx, ry with
    | some (true, hx), some (true, hy) => return some (true, mkApp4 (mkConst ``band_tt) x y hx hy)
    | _, _ => return none
  | (``Bool.or, #[x, y]) =>
    let rx ← bBool cx x
    if let some (true, hx) := rx then return some (true, mkApp3 (mkConst ``bor_tt_l) x y hx)
    let ry ← bBool cx y
    if let some (true, hy) := ry then return some (true, mkApp3 (mkConst ``bor_tt_r) x y hy)
    match rx, ry with
    | some (false, hx), some (false, hy) => return some (false, mkApp4 (mkConst ``bor_ff) x y hx hy)
    | _, _ => return none
  | (``Bool.not, #[x]) =>
    match ← bBool cx x with
    | some (true, hx) => return some (false, mkApp2 (mkConst ``bnot_ff) x hx)
    | some (false, hx) => return some (true, mkApp2 (mkConst ``bnot_tt) x hx)
    | none => return none
  | (``Decidable.decide, #[p, inst]) =>
    match ← bProp cx p with
    | some (true, h) => return some (true, mkApp3 (mkConst ``dec_tt') p inst h)
    | some (false, h) => return some (false, mkApp3 (mkConst ``dec_ff') p inst h)
    | none => return none
  | (``ite, #[α, c, inst, a, b]) => bIte cx α c inst a b bProp bBool boolE
  | (``cond, #[α, c, a, b]) =>
    match ← bBool cx c with
    | some (true, hc) =>
      let some (v, ha) ← bBool cx a | return none
      return some (v, mkAppN (mkConst ``cond_val_tt) #[α, c, a, b, boolE v, hc, ha])
    | some (false, hc) =>
      let some (v, hb) ← bBool cx b | return none
      return some (v, mkAppN (mkConst ``cond_val_ff) #[α, c, a, b, boolE v, hc, hb])
    | none => return none
  | (``BEq.beq, #[ty, _, a, b]) =>
    unless (← whnfR ty).isConstOf ``Nat do return none
    let some (x, ha) ← bNat cx a | return none
    let some (y, hb) ← bNat cx b | return none
    let rflV (v : Bool) := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (boolE v)
    return some (x == y, mkExpectedPropHint (mkAppN (mkConst (if x == y then ``beq_val_tt else ``beq_val_ff)) #[a, b, mkNatLit x, mkNatLit y, ha, hb, rflV (x == y)])
      (← mkEq e (boolE (x == y))))
  | (``List.any, #[α, l, f]) =>
    -- one element at a time
    let l' ← whnf l
    match l'.getAppFnArgs with
    | (``List.nil, _) => return some (false, mkExpectedPropHint (mkApp2 (mkConst ``any_nil_val) α f) (← mkEq e (boolE false)))
    | (``List.cons, #[_, x, xs]) =>
      let e' := mkApp2 (mkConst ``Bool.or) (mkApp f x).headBeta (mkApp3 e.getAppFn α xs f)
      let some (v, h) ← bBool cx e' | return none
      let step := mkExpectedPropHint (mkApp4 (mkConst ``any_cons_val) α f x xs) (← mkEq e e')
      return some (v, ← mkEqTrans step h)
    | _ => return none
  | _ =>
    let some e' ← tStep? e | return none
    let some (v, h) ← bBool cx e' | return none
    return some (v, mkExpectedPropHint h (← mkEq e (boolE v)))

/-- The number that a term is, by the same evaluation. -/
partial def bNat (cx : BCx) (e : Expr) : MetaM (Option (Nat × Expr)) := do
  let e := e.consumeMData
  if (← cx.fuel.get) == 0 then return none
  cx.fuel.modify (· - 1)
  if let some n := e.nat? <|> e.rawNatLit? then return some (n, ← mkEqRefl e)
  if !e.hasFVar then
    let some n ← closedNat? e | return none
    return some (n, mkExpectedPropHint (← mkEqRefl e) (← mkEq e (mkNatLit n)))
  match e.getAppFnArgs with
  | (``ite, #[α, c, inst, a, b]) => bIte cx α c inst a b bProp bNat mkNatLit
  | (``cond, #[α, c, a, b]) =>
    match ← bBool cx c with
    | some (true, hc) =>
      let some (v, ha) ← bNat cx a | return none
      return some (v, mkAppN (mkConst ``cond_val_tt) #[α, c, a, b, mkNatLit v, hc, ha])
    | some (false, hc) =>
      let some (v, hb) ← bNat cx b | return none
      return some (v, mkAppN (mkConst ``cond_val_ff) #[α, c, a, b, mkNatLit v, hc, hb])
    | none => return none
  | (``List.foldl, _) =>
    let one (e : Expr) : MetaM (Option (Nat × Expr)) := do
      let some e' ← tStep? e | return none
      let some (v, h) ← bNat cx e' | return none
      return some (v, mkExpectedPropHint h (← mkEq e (mkNatLit v)))
    -- a fold over many runs: its value at the lower bound of the argument, if no run starts between the bounds
    let fast : MetaM (Option (Nat × Expr)) := do
      let some (c, f) ← runsFold? e 256 | return none
      let (lo, hi) ← termBounds c cx.inputs cx.hyps
      let some (B, hB) := hi | return none
      let (A, hA) := lo.getD (0, mkApp (mkConst ``Nat.zero_le) c)
      let some k0 ← closedNat? f.k0 | return none
      let boolT := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
      -- the value after each stretch
      let mut ks := #[k0]
      for (C, _, _) in f.parts do
        let step := mkAppN (mkConst ``runStep) #[f.α, f.lo, f.v, mkRawNatLit A]
        match ← quickWhnf (mkApp4 (mkConst ``apart) f.α f.lo (mkRawNatLit A) (mkRawNatLit B) |> (mkApp · C)) with
        | .ok r => unless r.isConstOf ``Bool.true do
          note fun _ => return s!"bounds: runs start between {A} and {B}"
          return none
        | .error _ => return none
        ks := ks.push (← kernelNat (mkAppN (mkConst ``List.foldl [Level.zero, Level.zero]) #[mkConst ``Nat, f.α, step, mkRawNatLit ks.back!, C]))
      let n := ks.back!
      let ty (k : Nat) (L : Expr) : Expr := mkAppN (mkConst ``RunsBetw) #[f.α, f.lo, f.v, mkRawNatLit A, mkRawNatLit B, mkRawNatLit k, mkRawNatLit n, L]
      let nil := mkApp (mkConst ``List.nil [Level.zero]) f.α
      let mut h := mkExpectedPropHint (mkAppN (mkConst ``RunsBetw.nil) #[f.α, f.lo, f.v, mkRawNatLit A, mkRawNatLit B, mkRawNatLit n]) (ty n nil)
      for i in (List.range f.parts.size).reverse do
        let (C, R, W) := f.parts[i]!
        let R := if i + 1 < f.parts.size then R else nil
        let r := mkAppN (mkConst ``RunsBetw.more) #[f.α, f.lo, f.v, mkRawNatLit A, mkRawNatLit B, mkRawNatLit ks[i]!, mkRawNatLit ks[i + 1]!, mkRawNatLit n, C, R, boolT, h]
        let r ← auxThm (ty ks[i]! W) r
        h := r
      let hAll := mkExpectedPropHint h (ty k0 f.L)
      return some (n, mkExpectedPropHint (← mkEqTrans f.prf (mkApp3 hAll c hA hB)) (← mkEq e (mkNatLit n)))
    match ← (try fast catch _ => pure none) with
    | some r => return some r
    -- a run at a time
    | none => one e
  | _ =>
    let some e' ← tStep? e | return none
    let some (v, h) ← bNat cx e' | return none
    return some (v, mkExpectedPropHint h (← mkEq e (mkNatLit v)))
end

/-- For a condition: a proof of it or of its negation, if bounds of the numbers in it decide it. -/
def boundsDecide (c : Expr) (inputs : Array Range) : MetaM (Option (Bool × Expr)) := do
  bProp { inputs, hyps := #[], cache := ← IO.mkRef {}, fuel := ← IO.mkRef 200000 } c

/-- Proof of `P` from its truth table over at most `maxBits` input bits. `hyps` are proofs of facts that may be used.
`narrow e` gives a bound `e < 2 ^ k` that is better than the width, `upper e` the bound `e ≤ U`. With `blk` the block rule must apply. -/
partial def truthProve (P : Expr) (hyps : Array Expr) (narrow : Expr → MetaM (Option (Nat × Expr)) := fun _ => return none) (maxBits : Nat := 20)
    (upper : Expr → MetaM (Option (Nat × Expr)) := fun _ => return none) (blk : Bool := false) (runs : Bool := true) : MetaM (Option Expr) := do
  try core P hyps narrow maxBits upper blk (blk && runs) catch ex => do
    let why ← ex.toMessageData.toString
    note fun _ => return s!"tt: {why}"
    -- a list of runs that is no step function of the input itself: read once more, a comparison at a time
    if blk && runs && why.startsWith "runs:" then truthProve P hyps narrow maxBits upper blk (runs := false) else return none
where
 core (P : Expr) (hyps : Array Expr) (narrow : Expr → MetaM (Option (Nat × Expr))) (maxBits : Nat) (upper : Expr → MetaM (Option (Nat × Expr))) (blk runs : Bool) : MetaM (Option Expr) := do
  let act : TM (Nat × Array (Nat × Expr)) := do
    let g ← rProp P
    modify fun s => { s with fixed := true }
    let mut hs := #[]
    for h in hyps do
      let saved ← get
      let ty ← instantiateMVars (← inferType h)
      -- with the block rule a fact about a value from a table is left out: it follows from the table, whose truth table would be needed whole
      if blk && Auto.hasTab ty then continue
      try hs := hs.push (← rProp ty, h) catch _ => set saved
    return (g, hs)
  let r ← try some <$> act.run { narrow, limit := maxBits, runs, prove := fun p => do
    if maxBits ≤ 16 then return none
    if let some h ← truthProve p #[] narrow 16 then return some h
    let vs := (collectFVars {} (← instantiateMVars p)).fvarSet
    let near ← hyps.filterM fun h => do
      let ws := (collectFVars {} (← instantiateMVars (← inferType h))).fvarIds
      return ws.size > 0 && ws.all vs.contains
    if near.isEmpty then return none else truthProve p near narrow 16 } catch ex => do
    note fun _ => return s!"tt: {← ex.toMessageData.toString}"
    pure none
  let some ((g, hs), st) := r | return none
  let N := st.bits
  note fun _ => return s!"tt: bits {N}, nodes {st.nodes.size}, facts {hs.size}"
  let M := maskT N
  let mE := mkRawNatLit M
  let nE := mkRawNatLit N
  let natTy := mkConst ``Nat
  let mut off := 0
  let mut offs := #[]
  for a in st.atoms do offs := offs.push off; off := off + a.w
  let twoPow (k : Nat) : MetaM Expr := mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit k]
  let exv ← withLocalDeclD `a natTy fun a => do
    let hMty ← mkEq (mkApp2 (mkConst ``Nat.testBit) mE a) (mkConst ``true)
    withLocalDeclD `hM hMty fun hM => do
    withLocalDeclD `hN (← mkAppM ``LT.lt #[a, ← twoPow N]) fun hN => do
    let decls ← (st.atoms.zip offs).mapM fun (at_, o) => do
      let ty ← mkEq (← mkAppM ``HMod.hMod #[← mkAppM ``HDiv.hDiv #[a, ← twoPow o], ← twoPow at_.w]) at_.e
      return (`h, fun _ => pure ty)
    withLocalDeclsD decls fun has => do
      let mut vals : Array TVal := #[]
      let tab (n : Nat) : List Nat × Expr := ([n], mkRawNatLit n)
      -- with `blk`: values read from a table at an index of many bits, block by block; the nodes below them are not needed
      let blkVals : Std.HashMap Nat TVal ← if blk then blockVals st N a hN (has.getD 0 a) upper (#[g] ++ hs.map (·.1)) else pure {}
      if blk && blkVals.isEmpty then throwError "no table at an index of many bits"
      -- only nodes that are needed
      let mut need : Std.HashSet Nat := {g}
      for (h, _) in hs do need := need.insert h
      for i in (List.range st.nodes.size).reverse do
        if need.contains i && !blkVals.contains i then for j in st.nodes[i]!.args do need := need.insert j
      for i in [0:st.nodes.size] do
        if !need.contains i then vals := vals.push { le := mE, h := mE }; continue
        if let some v := blkVals[i]? then vals := vals.push v; continue
        let n := st.nodes[i]!
        let v (j : Nat) : TVal := vals[n.args[j]!]!
        let x (j : Nat) : Expr := st.nodes[n.args[j]!]!.e
        let bin (nm : Name) (l : List Nat) (withM : Bool) : TVal :=
          let le := listE l
          let base := if withM then #[a, mE] else #[a]
          let h := mkAppN (mkConst nm) (base ++ #[(v 0).le, (v 1).le, le, x 0, x 1] ++ (if withM then #[hM] else #[]) ++ #[(v 0).h, (v 1).h, tRfl])
          { l, le, h }
        let r : TVal ← (fun (x : MetaM TVal) => x) <| do match n.k with
          | .lit k =>
            let w := if k == 0 then 0 else k.log2 + 1
            let l := litL M w k; let le := listE l
            pure { l, le, h := mkAppN (mkConst ``TV.lit) #[a, mE, le, n.e, hM, mkRawNatLit w, tRfl, tRfl] }
          | .atom j =>
            let l := varL N offs[j]! st.atoms[j]!.w; let le := listE l
            pure { l, le, h := mkAppN (mkConst ``TV.var) #[a, le, n.e, mkRawNatLit st.atoms[j]!.w, nE, mkRawNatLit offs[j]!, hN, has[j]!, tRfl, tRfl] }
          | .add => pure (bin ``TV.add (trimAdd (addL 0 (v 0).l (v 1).l)) false)
          | .mul => pure (bin ``TV.mul (mulL (v 0).l (v 1).l) false)
          | .and => pure (bin ``TV.and (andL (v 0).l (v 1).l) false)
          | .or => pure (bin ``TV.or (orL (v 0).l (v 1).l) false)
          | .xor => pure (bin ``TV.xor (xorL (v 0).l (v 1).l) false)
          | .shl => pure (bin ``TV.shl (shlL (v 0).l 1 M (v 1).l) true)
          | .shr => pure (bin ``TV.shr (shrL (v 0).l 1 M (v 1).l) true)
          | .sub =>
            let k := max (v 0).l.length (v 1).l.length
            let l := maskL (Nat.xor M (ltL M 0 (v 0).l (v 1).l)) ((addL M (v 0).l (notL M k (v 1).l)).take k)
            let le := listE l
            pure { l, le, h := mkAppN (mkConst ``TV.sub) #[a, mE, (v 0).le, (v 1).le, le, x 0, x 1, hM, mkRawNatLit k, (v 0).h, (v 1).h, tRfl, tRfl] }
          | .ite =>
            let l := muxL M (v 0).l.head! (v 1).l (v 2).l; let le := listE l
            let inst := n.e.getAppArgs[2]!
            pure { l, le, h := mkAppN (mkConst ``TV.ite) #[a, mE, (v 1).le, (v 2).le, le, x 1, x 2, (v 0).le, x 0, inst, hM, (v 0).h, (v 1).h, (v 2).h, tRfl] }
          | .mod k =>
            let l := (v 0).l.take k; let le := listE l
            pure { l, le, h := mkAppN (mkConst ``TV.mod) #[a, (v 0).le, le, x 0, n.e.appArg!, mkRawNatLit k, (v 0).h, tRfl, tRfl] }
          | .div k =>
            let l := (v 0).l.drop k; let le := listE l
            pure { l, le, h := mkAppN (mkConst ``TV.div) #[a, (v 0).le, le, x 0, n.e.appArg!, mkRawNatLit k, (v 0).h, tRfl, tRfl] }
          | .tab f _ _ _ _ =>
            let X := trimL (v 0).l; let k := X.length
            let low := (X.takeWhile (· == 0)).length
            if k - low > 12 then throwError "table index of {k} bits"
            let XE := listE X
            let hx := mkAppN (mkConst ``TV.trim) #[a, x 0, (v 0).le, XE, mkRawNatLit k, (v 0).h, tRfl, tRfl]
            if low > 0 && low < k then
              let m := mkRawNatLit (2 ^ low)
              let mul (y : Expr) := mkApp2 (mkConst ``Nat.mul) y m
              let X' := X.drop low; let XE' := listE X'
              let x' ← mkAppM ``HDiv.hDiv #[x 0, m]
              let hx' := mkAppN (mkConst ``TV.div) #[a, XE, XE', x 0, m, mkRawNatLit low, hx, tRfl, tRfl]
              let c ← tabOf a mE hM (mkLambda `y .default natTy (mkApp f (mul (.bvar 0))).headBeta) X' x' XE' hx'
              return ← pure { c with h := mkAppN (mkConst ``TV.tabLow) #[a, x 0, m, XE, c.le, f, mkRawNatLit low, hx, tRfl, tRfl, c.h] }
            tabOf a mE hM f X (x 0) XE hx
          | .runs f => runsVal N a hN f n.e (v 0) (x 0)
          | .cast h =>
            let c := v 0
            if n.prop then pure { c with h := mkAppN (mkConst ``TP.cast) #[a, c.le, x 0, n.e, c.h, h] }
            else pure { c with h := mkAppN (mkConst ``TV.cast) #[a, c.le, x 0, n.e, c.h, h] }
          | .same => pure { v 0 with h := mkExpectedPropHint (v 0).h (mkApp3 (mkConst (if n.prop then ``TP else ``TV)) a (v 0).le n.e) }
          | .ptrue => pure { l := [M], le := mE, h := mkAppN (mkConst ``TP.tt) #[a, mE, hM] }
          | .pfalse => pure { l := [0], le := mkRawNatLit 0, h := mkApp (mkConst ``TP.ff) a }
          | .peq => let (l, le) := tab (Nat.xor M (neL (v 0).l (v 1).l)); pure (cmp ``TP.eq a mE hM l le (v 0) (v 1) (x 0) (x 1))
          | .plt => let (l, le) := tab (ltL M 0 (v 0).l (v 1).l); pure (cmp ``TP.lt a mE hM l le (v 0) (v 1) (x 0) (x 1))
          | .ple => let (l, le) := tab (Nat.xor M (ltL M 0 (v 1).l (v 0).l)); pure (cmp ``TP.le a mE hM l le (v 0) (v 1) (x 0) (x 1))
          | .pnot =>
            let (l, le) := tab (Nat.xor M (v 0).l.head!)
            pure { l, le, h := mkAppN (mkConst ``TP.not) #[a, mE, le, (v 0).le, x 0, hM, (v 0).h, tRfl] }
          | .pand => let (l, le) := tab (Nat.land (v 0).l.head! (v 1).l.head!); pure { l, le, h := mkAppN (mkConst ``TP.and) #[a, le, (v 0).le, (v 1).le, x 0, x 1, (v 0).h, (v 1).h, tRfl] }
          | .por => let (l, le) := tab (Nat.lor (v 0).l.head! (v 1).l.head!); pure { l, le, h := mkAppN (mkConst ``TP.or) #[a, le, (v 0).le, (v 1).le, x 0, x 1, (v 0).h, (v 1).h, tRfl] }
          | .pimp => let (l, le) := tab (Nat.lor (Nat.xor M (v 0).l.head!) (v 1).l.head!); pure { l, le, h := mkAppN (mkConst ``TP.imp) #[a, mE, le, (v 0).le, (v 1).le, x 0, x 1, hM, (v 0).h, (v 1).h, tRfl] }
          | .piff => let (l, le) := tab (Nat.xor M (Nat.xor (v 0).l.head! (v 1).l.head!)); pure { l, le, h := mkAppN (mkConst ``TP.iff) #[a, mE, le, (v 0).le, (v 1).le, x 0, x 1, hM, (v 0).h, (v 1).h, tRfl] }
        -- with many input bits each node with much arithmetic is a theorem of its own: the kernel keeps the numbers of one check until its end
        let heavy : Bool := n.k matches .peq | .plt | .ple | .add | .sub | .mul | .ite | .shl | .shr | .tab ..
        let r ← if N > 20 && heavy then do
            let stmt := mkApp3 (mkConst (if n.prop then ``TP else ``TV)) a r.le n.e
            pure { r with h := ← auxThm stmt r.h }
          else pure r
        vals := vals.push r
      -- facts
      let mut cur := vals[g]!; let mut p := P
      let mut used := #[]
      if cur.l.head! != M then
        for (hi, h) in hs do
          let t := vals[hi]!
          if t.l.head! == M then continue
          let l := Nat.lor (Nat.xor M t.l.head!) cur.l.head!
          let le := mkRawNatLit l
          let q ← instantiateMVars (← inferType h)
          cur := { l := [l], le, h := mkAppN (mkConst ``TP.imp) #[a, mE, le, t.le, cur.le, q, p, hM, t.h, cur.h, tRfl] }
          p := mkForall `h .default q p
          used := used.push h
      if cur.l.head! != M then
        if ← isTracingEnabledFor `RV2Lean.contract then
          let bad := Nat.xor M cur.l.head!
          let i := bad.log2
          let mut s := s!"tt: false for"
          for (at_, o) in st.atoms.zip offs do s := s ++ s!" {← ppExpr at_.e} = {i >>> o % 2 ^ at_.w}"
          let s2 := s; note fun _ => return s2
        return none
      let r := mkAppN (mkConst ``TP.get) #[a, mE, cur.le, p, hM, cur.h, tRfl]
      let r := mkAppN r used.reverse
      return some (← mkLambdaFVars (#[a, hM, hN] ++ has) r)
  note fun _ => return s!"{← IO.monoMsNow} tt: nodes done"
  let some body := exv | return none
  -- the assignment
  let mut aE := mkRawNatLit 0
  let mut hlt ← mkAppM ``Nat.lt_of_lt_of_le #[← mkDecideProof (← mkAppM ``LT.lt #[mkRawNatLit 0, mkNatLit 1]), ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit 1, ← twoPow 0])]
  let mut n := 0
  let mut hsA : Array Expr := #[]
  for at_ in st.atoms.reverse do
    let w := mkNatLit at_.w
    let r := aE
    hsA := #[mkAppN (mkConst ``pack_head) #[at_.e, r, w, at_.h]] ++ (← hsA.mapIdxM fun _ h => mkAppM ``pack_tail #[at_.h, h] >>= fun f => pure f)
    hlt := mkAppN (mkConst ``pack_lt) #[at_.e, r, w, mkNatLit n, at_.h, hlt]
    n := n + at_.w
    aE := ← mkAppM ``HAdd.hAdd #[at_.e, ← mkAppM ``HMul.hMul #[← twoPow at_.w, r]]
  let hltA := mkExpectedPropHint hlt (← mkAppM ``LT.lt #[aE, ← twoPow N])
  let hM ← mkAppM ``maskT_bit #[hltA]
  let hM := mkExpectedPropHint hM (← mkEq (mkApp2 (mkConst ``Nat.testBit) mE aE) (mkConst ``true))
  let hsB ← (hsA.zip (st.atoms.zip offs)).mapM fun (h, at_, o) => do
    return mkExpectedPropHint h (← mkEq (← mkAppM ``HMod.hMod #[← mkAppM ``HDiv.hDiv #[aE, ← twoPow o], ← twoPow at_.w]) at_.e)
  return some (mkAppN body (#[aE, hM, hltA] ++ hsB))
 trimAdd (l : List Nat) := l
 /-- A fold over sorted runs at the whole assignment. -/
 runsVal (N : Nat) (a hN : Expr) (f : RunsFold) (e : Expr) (vx : TVal) (x : Expr) : MetaM TVal := do
    -- the argument must be the input itself
    let X := varL N 0 N
    unless vx.l == X do throwError "runs: the argument is not the input"
    let some k0 ← closedNat? f.k0 | throwError "runs: first value"
    note fun _ => return s!"{← IO.monoMsNow} tt: runs: start, {f.parts.size} stretches"
    -- the runs of each stretch as numbers
    let mut rs : Array (Array (Nat × Nat)) := #[]
    for (C, _, _) in f.parts do
      let n := (← listCells C).size
      let p ← kernelNat (mkApp4 (mkConst ``packRuns) f.α f.lo f.v C)
      rs := rs.push <| (Array.range n).map fun i => ((p >>> (128 * i)) % 2 ^ 64, (p >>> (128 * i + 64)) % 2 ^ 64)
    if rs.any (·.isEmpty) then throwError "runs: an empty stretch"
    let H := 2 ^ N
    let mut last := 0
    for r in rs do for (s, _) in r do
      if s < last then throwError "runs: not in order"
      last := s
    if last > H then throwError "runs: a start beyond the inputs"
    let a0 := (rs[0]?.bind (·[0]?)).elim H (·.1)
    let w := rs.foldl (fun w r => r.foldl (fun w (_, v) => max w (if v == 0 then 0 else v.log2 + 1)) w) (if k0 == 0 then 1 else k0.log2 + 1)
    -- the planes of each stretch from its first start on, then all
    let start (i : Nat) : Nat := if h : i < rs.size then rs[i][0]!.1 else H
    let mut slices : Array (List Nat) := #[]
    for i in [0:rs.size] do
      let r := rs[i]!
      let hi := start (i + 1)
      slices := slices.push <| (List.range w).map fun b => Id.run do
        let mut p := 0
        for j in (List.range r.size).reverse do
          let (s, v) := r[j]!
          let len := (if j + 1 < r.size then r[j + 1]!.1 else hi) - s
          p := (if v.testBit b then 2 ^ len - 1 else 0) + p <<< len
        return p
    let l := (List.range w).map fun b => Id.run do
      let mut p := 0
      for i in (List.range rs.size).reverse do p := slices[i]![b]! + p <<< (start (i + 1) - start i)
      return (if k0.testBit b then 2 ^ a0 - 1 else 0) + p <<< a0
    let le := listE l
    let two ← mkAppM ``HPow.hPow #[mkNatLit 2, mkRawNatLit N]
    let boolT := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
    let nil := mkApp (mkConst ``List.nil [Level.zero]) f.α
    let at_ (s : Nat) (L : Expr) : Expr := mkAppN (mkConst ``RunsAt) #[f.α, f.lo, f.v, le, two, mkRawNatLit s, L]
    let mut h := mkExpectedPropHint (mkAppN (mkConst ``RunsAt.nil) #[f.α, f.lo, f.v, le, two]) (at_ H nil)
    for i in (List.range rs.size).reverse do
      let (C, R, W) := f.parts[i]!
      let S := listE slices[i]!
      let s := mkRawNatLit (start i); let hi := mkRawNatLit (start (i + 1))
      let hc ← auxThm (← mkEq (mkAppN (mkConst ``runsOk) #[f.α, f.lo, f.v, le, S, s, hi, C]) (mkConst ``true)) boolT
      let R' := if i + 1 < rs.size then R else nil
      let r := mkAppN (mkConst ``RunsAt.more) #[f.α, f.lo, f.v, le, two, s, hi, C, R', S, hc, mkExpectedPropHint h (at_ (start (i + 1)) R')]
      h := mkExpectedPropHint r (at_ (start i) W)
    let hAll := mkExpectedPropHint h (at_ a0 f.L)
    note fun _ => return s!"{← IO.monoMsNow} tt: runs: checked"
    let prf := mkAppN (mkConst ``TV.runs) #[f.α, a, mkRawNatLit N, mkRawNatLit a0, x, f.k0, e, vx.le, le, f.lo, f.v, f.L, hN, vx.h, boolT, hAll, boolT, f.prf]
    let prf ← auxThm (mkApp3 (mkConst ``TV) a le e) prf
    return { l, le, h := prf }
 /-- `f x` where the tables `X` stand for `x`. -/
 tabOf (a mE hM f : Expr) (X : List Nat) (x XE hx : Expr) : MetaM TVal := do
    let k := X.length
    let mut vs := #[]
    for j in [0:2 ^ k] do
      let some n ← closedNat? (mkApp f (mkRawNatLit j)).headBeta | throwError "table entry"
      vs := vs.push n
    let w := vs.foldl (fun w n => max w (if n == 0 then 0 else n.log2 + 1)) 1
    let natTy := mkConst ``Nat
    let M := mE.rawNatLit?.get!
    let P := vs.foldr (fun n p => n + p * 2 ^ w) 0
    -- entries from one packed number
    let vl := vs.toList
    let base := vs[0]!
    let rows := (List.range k).map fun j => Nat.xor base vs[2 ^ j]!
    if k > 2 && (List.range (2 ^ k)).all fun i => linTab base rows i == vs[i]! then
      let _ := vl
      let l := linL M w (litL M w base) rows X; let le := listE l
      return ← pure { l, le, h := mkAppN (mkConst ``TV.tabLin) #[a, mE, x, mkRawNatLit w, XE, le, hM, hx, f, mkRawNatLit k, mkRawNatLit base, listE rows, tRfl, tRfl, tRfl] }
    let getN (i : Nat) := (P >>> (w * i)) % 2 ^ w
    let get := mkLambda `i .default natTy (mkApp2 (mkConst ``Nat.mod) (mkApp2 (mkConst ``Nat.shiftRight) (mkRawNatLit P) (mkApp2 (mkConst ``Nat.mul) (mkRawNatLit w) (.bvar 0))) (mkRawNatLit (2 ^ w)))
    let l := tabL M w getN X.reverse 0; let le := listE l
    pure { l, le, h := mkAppN (mkConst ``TV.tab) #[a, mE, XE, le, x, mkRawNatLit w, get, hM, hx, f, mkRawNatLit k, tRfl, tRfl, tRfl] }
 cmp (nm : Name) (a mE hM : Expr) (l : List Nat) (le : Expr) (v0 v1 : TVal) (x0 x1 : Expr) : TVal :=
    { l, le, h := mkAppN (mkConst nm) #[a, mE, v0.le, v1.le, x0, x1, le, hM, v0.h, v1.h, tRfl] }

/-- The bounds of a number `x < 2 ^ 32` that the facts of the goal imply, by halves. -/
def rangeOf (cx : Auto.Cx) (facts : Array (Expr × Expr)) (x : Expr) : MetaM (Option Range) := do
  let ask (p : Expr) := Auto.settle cx facts p
  let some h ← ask (Auto.leN x (mkNatLit (2 ^ 32 - 1))) | return none
  let mut hi := 2 ^ 32 - 1
  let mut hhi := h
  let mut no := 0
  let mut more := true
  -- most often it is all or nothing
  match ← ask (Auto.leN x (mkNatLit 0)) with
  | some h => hi := 0; hhi := h
  | none =>
    if (← ask (Auto.leN x (mkNatLit (2 ^ 32 - 2)))).isNone then more := false
    while more && no + 1 < hi do
      let m := (no + hi) / 2
      match ← ask (Auto.leN x (mkNatLit m)) with
      | some h => hi := m; hhi := h
      | none => no := m
  let mut lo := 0
  let mut hlo := mkApp (mkConst ``Nat.zero_le) x
  let mut top := hi + 1
  if let some h ← ask (Auto.leN (mkNatLit 1) x) then
    lo := 1
    hlo := h
    while lo + 1 < top do
      let m := (lo + top) / 2
      match ← ask (Auto.leN (mkNatLit m) x) with
      | some h => lo := m; hlo := h
      | none => top := m
  let le (a b h : Expr) : Expr := mkExpectedPropHint h (Auto.leN a b)
  return some { x, lo, hlo := le (mkNatLit lo) x hlo, hi, hhi := le x (mkNatLit hi) hhi }

/-- The inputs in a term: the numbers of its words of 64 bits that are variables. -/
partial def inputsOf (e : Expr) : Array Expr := Id.run do
  let mut out := #[]
  let mut seen : Std.HashSet Expr := {}
  let mut todo := #[e]
  while !todo.isEmpty do
    let t := todo.back!
    todo := todo.pop
    if seen.contains t then continue
    seen := seen.insert t
    if t.isFVar then out := out.push t
    match t with
    | .app f a => todo := (todo.push f).push a
    | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push t).push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return out

/-! ### A goal that hangs on one value of a table and one number of the contract

The result is made from a value `R` that was read from a table at an index of many bits, the contract makes it from a number `u`
that it computes from the same input. Neither the work on `R` nor that on `u` needs the input: once `R = u` is proved (by
truth tables, for all inputs at once), the goal is one about a single number below a small bound, and the kernel tries them all. -/

/-- A value read from a constant table. -/
def isTabRead (e : Expr) : Bool := e.isAppOfArity ``V.tab 3

/-- Evaluates `e` far enough that inputs occur only inside parts that `stop` accepts, and values read from tables. The parts of a
term come first, so what is a function of an accepted number stays folded. -/
partial def expose (stop : Expr → MetaM Bool) (e : Expr) (fuel : Nat := 64) : MetaM Expr := do
  let e := e.consumeMData
  if !e.hasFVar then return e
  if fuel == 0 || e.isFVar then throwError "cut: an input outside of numbers"
  if isTabRead e then return e
  if ← stop e then return e
  let saved ← saveState
  let r? ← (do
    unless e.isApp do throwError "cut: no application"
    let f := e.getAppFn
    if f.hasFVar then throwError "cut: an input in a function"
    let args ← e.getAppArgs.mapM fun a => if a.hasFVar then expose stop a (fuel - 1) else pure a
    return some (mkAppN f args) : MetaM (Option Expr)) <|> (do saved.restore; return none)
  if let some r := r? then return r
  let some e' ← tStep? e | throwError "cut: an input outside of numbers"
  expose stop e' (fuel - 1)

/-- The values read from tables in a term, evaluated as far as they show. -/
partial def tabReads (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if !e.hasFVar || e.hasLooseBVars then acc else
  let acc := if isTabRead e && !acc.contains e then acc.push e else acc
  match e with
  | .app f a => tabReads a (tabReads f acc)
  | .mdata _ b => tabReads b acc
  | _ => acc

/-- The Boolean term of a goal `b = true`. -/
def boolGoal? (P : Expr) : Option Expr :=
  match P.consumeMData.eq? with
  | some (_, b, t) => if t.isConstOf ``true then some b else none
  | none => none

/-- For a conditional term whose condition is one about inputs that bounds decide: the branch that counts, and the proof that the term
equals it. -/
def chosen? (e : Expr) (inputs : Array Range) : MetaM (Option (Expr × Expr)) := do
  let cx : BCx := { inputs, hyps := #[], cache := ← IO.mkRef {}, fuel := ← IO.mkRef 2000 }
  -- values, not propositions
  if (← inferType (← inferType e)) != .sort 1 then return none
  match e.getAppFnArgs with
  | (``ite, #[α, c, inst, a, b]) =>
    if !c.hasFVar || Auto.hasTab c then return none
    match ← bProp cx c with
    | some (true, h) => return some (a, mkAppN (mkConst ``ite_val_pos) #[α, c, inst, a, b, a, h, ← mkEqRefl a])
    | some (false, h) => return some (b, mkAppN (mkConst ``ite_val_neg) #[α, c, inst, a, b, b, h, ← mkEqRefl b])
    | none => return none
  | (``cond, #[α, c, a, b]) =>
    if !c.hasFVar || Auto.hasTab c then return none
    match ← bBool cx c with
    | some (true, h) => return some (a, mkAppN (mkConst ``cond_val_tt) #[α, c, a, b, a, h, ← mkEqRefl a])
    | some (false, h) => return some (b, mkAppN (mkConst ``cond_val_ff) #[α, c, a, b, b, h, ← mkEqRefl b])
    | none => return none
  | _ => return none

/-- `expose`, where a condition that the bounds of the inputs decide goes first: only its branch is read. Gives the term and, for each
condition, the equation of the term before and after with its proof. `reset` runs before each round. -/
def exposeChosen (inputs : Array Range) (stop : Expr → MetaM Bool) (reset : MetaM Unit) (b : Expr) : MetaM (Option (Expr × Array (Expr × Expr))) := do
  let mut cur := b
  let mut steps : Array (Expr × Expr) := #[]
  for _ in [0:16] do
    let picked ← IO.mkRef (none : Option (Expr × Expr × Expr))
    let stop' (e : Expr) : MetaM Bool := do
      if (← picked.get).any (·.1 == e) then return true
      if ← stop e then return true
      if (← picked.get).isNone && !e.hasLooseBVars then
        if let some r ← chosen? e inputs then
          picked.set (some (e, r))
          return true
      return false
    reset
    let c := cur
    let some c' ← (try some <$> expose stop' c catch _ => pure none) | return none
    let some (e, br, h) ← picked.get | return some (c', steps)
    let F ← withLocalDeclD `z (← inferType e) fun z => mkLambdaFVars #[z] (c'.replace fun s => if s == e then some z else none)
    steps := steps.push (← mkEq c (mkApp F br).headBeta, ← mkCongrArg F h)
    cur := (mkApp F br).headBeta
  return none

/-- The proof of `b = true` from that of the last term of `exposeChosen`. -/
def beforeChoice (steps : Array (Expr × Expr)) (prf : Expr) : MetaM Expr :=
  steps.foldrM (fun (ty, h) prf => mkEqTrans (mkExpectedPropHint h ty) prf) prf

/-- As described above. -/
def cutProve (P : Expr) (hyps : Array Expr) (inputs : Array Range) (narrow upper : Expr → MetaM (Option (Nat × Expr))) : MetaM (Option Expr) := do
  let some b := boolGoal? P | return none
  let rds := tabReads b
  if rds.isEmpty then return none
  let saved ← saveState
  try
    let boolT := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
    let natTy := mkConst ``Nat
    for R in rds do
      -- inputs to try: one word, as far as the facts let it go
      let #[xv] := (collectFVars {} R).fvarIds | continue
      let x := mkFVar xv
      let some wx ← isBV? (← xv.getType) | continue
      let mut U := 2 ^ wx - 1
      if let some r := inputs.find? (·.x == mkApp2 (mkConst ``BitVec.toNat) (mkNatLit wx) x) then U := min U r.hi
      let at_ (i : Nat) : Expr :=
        let v := if i < 8 then U * i / 8 else (U * i / 24 + 7919 * i * i + 37) % (U + 1)
        mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit wx) (mkRawNatLit v)
      let rv ← (Array.range 24).mapM fun i => kernelNat (R.replaceFVar x (at_ i))
      if rv.all (· == rv[0]!) then continue
      -- numbers of the contract that have the values of `R` at these inputs
      let found ← IO.mkRef (none : Option Expr)
      let seen ← IO.mkRef ({} : Std.HashMap Expr Bool)
      let stop (e : Expr) : MetaM Bool := do
        let ok ← (do
          if let some r := (← seen.get)[e]? then return r
          unless (← whnfR (← inferType e)).isConstOf ``Nat do return false
          for i in [0:24] do
            unless (← kernelNat (e.replaceFVar x (at_ i))) == rv[i]! do return false
          return true : MetaM Bool) <|> pure false
        seen.modify (·.insert e ok)
        if ok && (e.find? isTabRead).isNone && (← found.get).isNone then found.set (some e)
        return ok
      let some (b', steps) ← exposeChosen inputs stop (found.set none) b | continue
      let some u ← found.get | continue
      -- `Q R u` with nothing else that depends on the input
      let some Q ← withLocalDeclD `r natTy fun r => withLocalDeclD `y natTy fun y => do
          let Q ← mkLambdaFVars #[r, y] (b'.replace fun e => if e == R then some r else if e == u then some y else none)
          return if Q.hasFVar then none else some Q | continue
      -- the bound that the context has, or the largest value seen, rounded up
      let mut n := 2 ^ ((rv.foldl max 1).log2 + 1)
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if let (``LT.lt, #[_, _, a, c]) := (← instantiateMVars d.type).getAppFnArgs then
          if a == R then if let some k := c.nat? <|> c.rawNatLit? then
            if k ≤ 2 * n then n := k
      if n > 4096 then continue
      let hQ ← withLocalDeclD `y natTy fun y => do
        mkLambdaFVars #[y] (mkApp2 Q y y).headBeta
      -- the small goal first: it is cheap
      let small := mkApp2 (mkConst ``allB) (mkRawNatLit n) hQ
      match ← quickWhnf small with
      | .ok r => unless r.isConstOf ``Bool.true do
        note fun _ => return s!"cut: the goal about one number below {n} is false"
        continue
      | .error _ => throwError "cut: evaluation failed"
      let hS ← auxThm (← mkEq small (mkConst ``true)) boolT
      let nE := mkRawNatLit n
      let eq ← mkEq R u
      let lt ← mkAppM ``LT.lt #[R, mkNatLit n]
      let some hE ← truthProve (mkApp2 (mkConst ``And) eq lt) hyps narrow 22 upper (blk := true) | throwError "cut: the values are not equal"
      let hE ← auxThm (mkApp2 (mkConst ``And) eq lt) hE
      let enc := mkLambda `y .default natTy (.bvar 0)
      let r := mkAppN (mkConst ``cut_value) #[natTy, Q, enc, R, R, u, nE, ← mkEqRefl R, hE, hS]
      note fun _ => return s!"cut: one number below {n}"
      return some (mkExpectedPropHint (← beforeChoice steps (mkExpectedPropHint r (← mkEq b' (mkConst ``true)))) P)
    throwError "cut: no value of a table equals a number of the contract"
  catch ex =>
    saved.restore
    note fun _ => return s!"{← ex.toMessageData.toString}"
    return none

/-- A goal `b = true` where bounds decide the numbers of the contract that depend on an input: with those numbers it is closed. -/
def boundsProve (P : Expr) (inputs : Array Range) : MetaM (Option Expr) := do
  let some b := boolGoal? P | return none
  unless (tabReads b).isEmpty do return none
  let saved ← saveState
  try
    let nums ← IO.mkRef (#[] : Array (Expr × Nat × Expr))
    let stop (e : Expr) : MetaM Bool := do
      unless e.isAppOf ``ite || e.isAppOf ``cond || e.isAppOf ``List.foldl do return false
      unless (← whnfR (← inferType e)).isConstOf ``Nat do return false
      if (← nums.get).any (·.1 == e) then return true
      let some (n, h) ← bNat { inputs, hyps := #[], cache := ← IO.mkRef {}, fuel := ← IO.mkRef 2000 } e | return false
      nums.modify (·.push (e, n, h))
      return true
    let some (b', chosen) ← exposeChosen inputs stop (nums.set #[]) b | throwError "bounds: an input outside of numbers"
    -- one number after the other
    let us ← nums.get
    let mut cur := b'
    let mut steps : Array (Expr × Expr × Nat × Expr) := #[]
    for (u, n, h) in us do
      let c := cur
      let Q ← withLocalDeclD `y (mkConst ``Nat) fun y => do mkLambdaFVars #[y] (c.replace fun e => if e == u then some y else none)
      steps := steps.push (Q, u, n, h)
      cur := Q.bindingBody!.instantiate1 (mkNatLit n)
    if cur.hasFVar then throwError "bounds: the input stays"
    match ← quickWhnf cur with
    | .ok r => unless r.isConstOf ``Bool.true do throwError "bounds: false"
    | .error _ => throwError "bounds: evaluation failed"
    note fun _ => return s!"bounds: numbers of the contract {us.toList.map (·.2.1)}"
    let mut prf := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
    for (Q, u, n, h) in steps.reverse do prf := mkAppN (mkConst ``cut_number) #[Q, u, mkNatLit n, h, prf]
    return some (mkExpectedPropHint (← beforeChoice chosen (mkExpectedPropHint prf (← mkEq b' (mkConst ``true)))) P)
  catch ex =>
    saved.restore
    note fun _ => return s!"{← ex.toMessageData.toString}"
    return none

/-- The end of a path of a run that has read a table at an index with many values. The contract is evaluated as it stands. -/
elab "contract_truth" : tactic => do
  startEnv.set (some (← getEnv))
  let g ← Auto.writeOut (← getMainGoal)
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let (cx, facts) ← Auto.leafCx
    let mut ranges : Array Range := #[]
    note fun _ => return s!"goal {(toString (← ppExpr t)).take 600}, {(inputsOf t).size} variables"
    for v in inputsOf t do
      if (← whnfR (← inferType v)).isAppOf ``BitVec then
        if let some r ← rangeOf cx facts (← mkAppM ``BitVec.toNat #[v]) then ranges := ranges.push r
    let rs := ranges
    note fun _ => return s!"{← IO.monoMsNow} inputs: {rs.map fun r => (r.lo, r.hi)}"
    -- beyond every number that the contract compares the input with
    if !Auto.hasTab t then
      if let some (true, h) ← boundsDecide t ranges then
        g.assign (← auxThm t h)
        note fun _ => return s!"{← IO.monoMsNow} closed by bounds"
        return
    let upper (e : Expr) : MetaM (Option (Nat × Expr)) := return (rs.find? (·.x == e)).map fun r => (r.hi, r.hhi)
    let narrow (e : Expr) : MetaM (Option (Nat × Expr)) := do
      let some r := rs.find? (·.x == e) | return none
      let k := if r.hi == 0 then 1 else r.hi.log2 + 1
      let h := mkAppN (mkConst ``Nat.lt_of_le_of_lt) #[e, mkNatLit r.hi, mkNatLit (2 ^ k), r.hhi, ← mkDecideProof (Auto.ltN (mkNatLit r.hi) (mkNatLit (2 ^ k)))]
      return some (k, mkExpectedPropHint h (← mkAppM ``LT.lt #[e, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit k]]))
    let bits := rs.foldl (fun n r => n + (if r.hi == 0 then 1 else r.hi.log2 + 1)) 0
    let hyps := rs.map (·.hhi) ++ rs.map (·.hlo) ++ (facts.filter fun (t, _) => !Auto.hasTab t && (inputsOf t).size > 0 && !t.isAppOf ``Eq).map (·.2)
    let few := 0 < bits && bits ≤ 22
    let h? ← if few && Auto.hasTab t then truthProve t hyps narrow 22 upper (blk := true) else pure none
    let h? ← if h?.isSome || !few || bits > 20 then pure h? else truthProve t hyps narrow 20
    -- a value from a table and a number that the contract computes: equal, then one small number
    let h? ← if h?.isSome then pure h? else cutProve t hyps ranges narrow upper
    -- no table: numbers of the contract that bounds decide
    let h? ← if h?.isSome then pure h? else boundsProve t ranges
    let some h := h? | throwError "contract_truth: open, {bits} input bits"
    g.assign (← auxThm t h)
    note fun _ => return s!"{← IO.monoMsNow} closed by a truth table"
  replaceMainGoal []

end RV2Lean.Contract.Truth
