import Lean
import RV2Lean.ContractLoop
import RV2Lean.ContractFold
import RV2Lean.ContractTable

/-! The tactic that runs a function symbolically. It is a search program: it chooses lemmas
from `ContractRun`, `ContractMeets` and `ContractNorm` and the kernel checks the proof that
comes out. A mistake here can only make a proof fail. -/
open Lean Meta Elab Tactic

/-- `set_option trace.RV2Lean.contract true` says which late rule closed a leaf. -/
initialize registerTraceClass `RV2Lean.contract
/-- which loops have a summary, and why others have none -/
initialize registerTraceClass `RV2Lean.loop

namespace RV2Lean.Contract.Auto

deriving instance ToExpr for Machine.RiscV.Instr

def nm (s : String) : Name := `RV2Lean.Contract.N ++ s.toName
def vn (s : String) : Name := `RV2Lean.Contract.V ++ s.toName
def lit (n : Nat) : Expr := .lit (.natVal n)
def nat : Expr := .const ``Nat []
def lem (s : String) (xs : Array Expr) : Expr := mkAppN (.const (nm s) []) xs
def two32 : Nat := 4294967296

def litOf? : Expr → Option Nat
  | .lit (.natVal n) => some n
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal n))) _ => some n
  | _ => none

/-- Also `2 ^ 64` and the like. -/
def numOf? (e : Expr) : Option Nat :=
  match litOf? e with
  | some n => some n
  | none => if e.isAppOfArity ``HPow.hPow 6 then
      match litOf? (e.getArg! 4), litOf? (e.getArg! 5) with
      | some x, some y => some (x ^ y)
      | _, _ => none
    else none

def reflNat (x : Expr) : Expr := mkApp2 (.const ``Eq.refl [1]) nat x
def reflTrue : Expr := mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true [])
def reflFalse : Expr := mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.false [])
def eqNat (a b : Expr) : Expr := mkApp3 (.const ``Eq [1]) nat a b
def symNat (a b h : Expr) : Expr := mkApp4 (.const ``Eq.symm [1]) nat a b h

def hinted (type pf : Expr) : Expr := mkApp2 (.const ``id [0]) type pf

/-- Raw literals print and compare well in the kernel. The arithmetic tactics want `OfNat`. -/
def numeral (n : Nat) : Expr := mkNatLit n

def binNat (op cls inst : Name) (a b : Expr) : Expr :=
  mkAppN (.const op [0, 0, 0]) #[nat, nat, nat, mkApp2 (.const cls [0]) nat (.const inst []), a, b]
def addN := binNat ``HAdd.hAdd ``instHAdd ``instAddNat
def subN := binNat ``HSub.hSub ``instHSub ``instSubNat
def mulN := binNat ``HMul.hMul ``instHMul ``instMulNat
def divN := binNat ``HDiv.hDiv ``instHDiv ``Nat.instDiv
def modN := binNat ``HMod.hMod ``instHMod ``Nat.instMod
def ltN (a b : Expr) : Expr := mkApp4 (.const ``LT.lt [0]) nat (.const ``instLTNat []) a b
def leN (a b : Expr) : Expr := mkApp4 (.const ``LE.le [0]) nat (.const ``instLENat []) a b
def notE (a : Expr) : Expr := .app (.const ``Not []) a

/-- A value and a proof that it equals the term asked about. `none` stands for `rfl`. -/
abbrev Res := Expr × Option Expr

/-- Native mirror of `Tr`, with its term. -/
inductive TN where
  | nil
  | node (l : TN) (v : Option Expr) (r : TN) (e : Expr)
  deriving Inhabited

def TN.expr : TN → Expr
  | .nil => .const ``Tr.nil []
  | .node _ _ _ e => e
def optE : Option Expr → Expr
  | none => .app (.const ``Option.none [0]) nat
  | some x => mkApp2 (.const ``Option.some [0]) nat x
def TN.mk (l : TN) (v : Option Expr) (r : TN) : TN :=
  .node l v r (mkApp3 (.const ``Tr.node []) l.expr (optE v) r.expr)
partial def TN.get (t : TN) (k : Nat) : Option Expr :=
  match t with
  | .nil => none
  | .node l v r _ => if k = 0 then v else if k % 2 = 1 then l.get (k / 2) else r.get (k / 2 - 1)
partial def TN.put (t : TN) (k : Nat) (x : Expr) : TN :=
  let (l, v, r) := match t with
    | .nil => (TN.nil, none, TN.nil)
    | .node l v r _ => (l, v, r)
  if k = 0 then .mk l (some x) r else if k % 2 = 1 then .mk (l.put (k / 2) x) v r
  else .mk l v (r.put (k / 2 - 1) x)
partial def TN.keys (t : TN) (base step : Nat) : List Nat :=
  match t with
  | .nil => []
  | .node l v r _ => (if v.isSome then [base] else []) ++ l.keys (base + step) (2 * step) ++
      r.keys (base + 2 * step) (2 * step)
def TN.top (t : TN) : Nat := (t.keys 0 1).foldl (fun a b => max a (b + 1)) 0

inductive Where where
  | stack
  | region (k : Nat)
  | data (k : Nat)
  deriving BEq, Inhabited, Repr

/-- A path: symbolic state, path facts and values known on it. Proofs under the path condition
use bound variable 0 for its proof. -/
structure St where
  pc : Nat
  regs : TN
  mem : Array TN
  P : Expr
  facts : Array Expr := #[]
  known : Array (Expr × Nat × Nat × Expr) := #[]
  fits : Array (Nat × Nat × Nat × Expr) := #[]
  /-- the state is at the head of a loop, before the iteration that the run looks at -/
  atHead : Bool := false
  /-- the loops the path is in: first and last instruction, length, and the number of the saved state at the first arrival -/
  heads : List (Nat × Nat × Nat × Nat) := []
  /-- the branches that this path has split at, one entry for each time -/
  opens : List Nat := []
  /-- how many of them only skip a few computing instructions -/
  dias : Nat := 0
  /-- the path stayed in a loop at a branch that was open for this many times, and the premises were not asked yet -/
  ask : Nat := 0
  /-- the registers have their names for this arrival at the head of a loop -/
  named : Bool := false
  /-- the product of the numbers of values for which this path was split on an input -/
  fan : Nat := 1
  deriving Inhabited

/-- A change of the start bytes of a block by a store at a place that is not a constant. `fn` gives all bytes after it. -/
inductive Layer where
  /-- the low `n` bytes of `x` from `j` on -/
  | over (j : Expr) (n : Nat) (x fn : Expr)
  /-- `i` values of `s` bytes each from `off` on, given by the function `v` -/
  | fill (off : Expr) (s : Nat) (i v fn : Expr)
  deriving Inhabited
def Layer.fn : Layer → Expr
  | .over _ _ _ f | .fill _ _ _ _ f => f

/-- A memory block as the tactic knows it. -/
structure Block where
  kind : Where
  expr : Expr
  here : Expr
  base : Nat := 0
  size : Option Nat := none
  len : Expr
  byte : Nat → Expr
  /-- the block at the call, and the changes since then, the newest first -/
  orig : Expr := default
  layers : List Layer := []
  deriving Inhabited

def listE (bs : Array Block) : Expr :=
  let objT := Expr.const ``Obj []
  bs.foldr (fun b l => mkApp3 (.const ``List.cons [0]) objT b.expr l) (.app (.const ``List.nil [0]) objT)
/-- Byte `j` at the call of a region that is a variable. -/
def Block.first? (b : Block) (j : Expr) : Option Expr := do
  guard (b.kind matches .region _)
  let v := b.byte 0
  guard (v.isApp && v.appArg!.isAppOfArity ``List.getD 4)
  return .app v.appFn! (mkAppN v.appArg!.getAppFn (v.appArg!.getAppArgs.set! 2 j))
/-- The start bytes of a block, as a function. -/
def Block.start (b : Block) : Expr :=
  match b.layers with
  | l :: _ => l.fn
  | [] => match b.first? (.bvar 0) with
    | some v => .lam `j nat v .default
    | none => .app (.const ``Obj.start []) b.orig
def Block.push (b : Block) (l : Layer) : Block := {b with layers := l :: b.layers, expr := mkApp2 (.const ``Obj.put []) b.orig l.fn}

/-- What one iteration does, as a guess from trial runs. -/
structure Plan where
  /-- growth of each register per iteration, `none`: anything -/
  grow : Array (Option Nat)
  /-- for each block, the place of the first store and the number of bytes -/
  stores : Array (Option (Expr × Nat))
  /-- the value stored in iteration `i`, as a function -/
  vals : Array (Option Expr)
  /-- what holds at the head after `i` iterations, as functions -/
  invs : Array Expr := #[]
  /-- few iterations follow -/
  short : Bool := false
  /-- the count is a number, and small enough to unroll -/
  small : Bool := false
  /-- a number that the index doesn't pass, and the member of `invs` that it comes from. `i ≤ limit` is the last of `invs`. -/
  limit : Option (Nat × Nat) := none
  deriving Inhabited

/-- The loop that the run is inside of, in iteration `i`. -/
structure LoopIn where
  head : Nat
  last : Nat
  again : Expr
  i : Expr
  /-- proofs of the plan's `invs` for `i` -/
  invs : Array Expr
  plan : Plan
  /-- the state at the head -/
  st : St
  blocks : Array Block
  /-- a proof that the bound on the index is at most the plan's `limit`, under the path condition at the head -/
  most : Expr := default

/-- A run of one iteration that is thrown away. It collects the states that arrive at the head again. -/
structure Trial where
  head : Nat
  last : Nat
  /-- accesses may be outside of their block -/
  lax : Bool
  fuel : IO.Ref Nat
  back : IO.Ref (Array (St × Array Block))
  out : IO.Ref Nat

structure Cx where
  T : Expr
  target : Target
  contract : Expr
  input : Expr
  ptrsE : Expr
  s : Expr
  entry : Expr
  E : Expr
  ok : Expr
  back : Expr
  backEven : Expr
  sp : Expr
  room : Expr
  top : Expr
  size : Expr
  above : Nat
  memLen : Expr
  ptrs : Array Expr
  roomR : Array Expr
  regions : Array Expr
  scalars : Array Expr
  blocks : Array Block
  hpre : Expr
  facts : Array (Expr × Expr)
  bounds : Std.HashMap Expr (Nat × Expr)
  fetches : IO.Ref (Std.HashMap Nat (Nat × Machine.RiscV.Instr × Expr × Expr))
  shapes : IO.Ref (Std.HashMap Nat Expr)
  leaf : Syntax
  dry : Bool := false
  maxSteps : Nat := 60000
  /-- the run at the call -/
  E0 : Expr := default
  ok0 : Expr := default
  /-- indices of the loops with a summary on this path -/
  index : Array Expr := #[]
  loop : Option LoopIn := none
  trial : Option Trial := none
  /-- the run by rounds: branches over a few computing instructions are joined, and registers get names at the heads of loops -/
  fold : Bool := false
  /-- don't look for a place where a run by rounds could help -/
  noFold : Bool := false
  /-- the names: for each, its bound and its equation, with their proofs -/
  names : Array (Expr × Expr) := #[]
  /-- the second run: summaries come first, and inputs with many values are not split on -/
  eager : Bool := false
  /-- stop when the splits on inputs multiply, so that the second run starts early -/
  watch : Bool := false
  /-- set when a path is at the head of a loop that a summary could be about -/
  saw : IO.Ref Bool
  /-- regions in which a fact names the first 0, each with the term for its place -/
  firsts : Array (Expr × Expr) := #[]

structure Stats where
  steps : Nat := 0
  paths : Nat := 0
  calls : Nat := 0
  deep : Nat := 0
  dirty : Std.HashSet Nat := {}
  fresh : Std.HashSet Nat := {}
  ubs : Std.HashMap Expr (Nat × Expr) := {}
  roots : Std.HashMap Expr (Array Expr) := {}
  omegaMs : Nat := 0
  note : String := ""
  leafMs : Nat := 0
  /-- loops with a summary, and plans that were tried -/
  loops : Nat := 0
  trials : Nat := 0
  /-- branches of loops that were unrolled although they have a plan for a summary -/
  spared : Nat := 0
  loopsAt : Std.HashMap Nat (Option (Nat × Nat)) := {}
  /-- saved states at the heads of loops, and their number -/
  snaps : Std.HashMap Nat (St × Cx) := {}
  snapNo : Nat := 0
  plans : Std.HashMap Nat Plan := {}
  /-- trial runs so far for a branch -/
  asked : Std.HashMap Nat Nat := {}
  /-- branches joined and names given in the run by rounds, and paths that the premises exclude -/
  joined : Nat := 0
  named : Nat := 0
  cut : Nat := 0
  /-- in the run by rounds, the round from which on the premises are asked again whether they exclude another one -/
  askFrom : Nat := 0
  /-- the last plan found no way back to the head: on this path the loop ends at once -/
  idle : Bool := false
  /-- tables that were read at an index without a small range: block, place and length, with the number and the proof that the block
  holds it; the largest entry for a length and a distance of entries, with its proof; and how many such reads there were -/
  tabs : Std.HashMap (Nat × Nat × Nat) (Expr × ByteArray × Expr) := {}
  tops : Std.HashMap ((Nat × Nat × Nat) × (Nat × Nat × Nat)) (Nat × Expr) := {}
  tables : Nat := 0

abbrev M := ReaderT Cx (StateRefT Stats MetaM)

/-- A line on standard error while the run goes on, if the variable `RV2LEAN_NOTES` is set. Messages of Lean come only at the end,
and a run that is stopped at the time limit shows none. Numbers and plain words only. -/
def noteLine (s : Unit → String) : IO Unit := do
  if (← IO.getEnv "RV2LEAN_NOTES").isSome then
    let line := s!"note {(← IO.monoMsNow) % 10000000} {s ()}"
    -- from a thread of its own: the streams of the thread that elaborates are kept for the messages
    discard <| IO.asTask (prio := .dedicated) (IO.eprintln line)
def note (s : Unit → String) : M Unit := do
  let t ← get
  noteLine fun _ => s!"steps {t.steps} paths {t.paths} omega {t.calls}: {s ()}"

def St.reg (st : St) (r : Nat) : Expr := (st.regs.get r).getD (lit 0)
def projs (n : Nat) (e : Expr) : Expr := n.fold (fun _ _ e => .proj ``And 0 e) e
/-- The proof of path fact `k` from the proof of the whole condition. -/
def St.factProof (st : St) (k : Nat) (p : Expr) : Expr :=
  .proj ``And 1 (projs (st.facts.size - 1 - k) p)
/-- A proof made at depth `d`, used at the present depth. -/
def St.lift (st : St) (d : Nat) (f : Expr) : Expr := .app f (projs (st.facts.size - d) (.bvar 0))
def under (st : St) (body : Expr) : Expr := .lam `p st.P body .default

/-- `x ? n` or `n ? x` for a constant `n`, read as `x ≠ n`, `x = n`, `x < n` or `n ≤ x`. The last part turns a
proof of the fact into one of the comparison. -/
inductive Cmp where
  | eq (n : Nat)
  | ne (n : Nat)
  | lt (n : Nat)
  | ge (n : Nat)

def compared (c : Expr) : Option (Expr × Cmp) :=
  let two (a b : Expr) (l : Nat → Cmp) (r : Nat → Cmp) : Option (Expr × Cmp) := match litOf? a, litOf? b with
    | none, some n => some (a, l n)
    | some n, none => some (b, r n)
    | _, _ => none
  match c.not? with
  | some f => match f.getAppFn.constName?, f.getAppArgs with
    | some ``Eq, #[_, a, b] => two a b .ne .ne
    | some ``V.ltu, #[a, b] => two a b .ge fun n => .lt (n + 1)
    | _, _ => none
  | none => match c.getAppFn.constName?, c.getAppArgs with
    | some ``Eq, #[_, a, b] => two a b .eq .eq
    | some ``Ne, #[_, a, b] => two a b .ne .ne
    | some ``V.ltu, #[a, b] => two a b .lt fun n => .ge (n + 1)
    | some ``LT.lt, #[_, _, a, b] => two a b .lt fun n => .ge (n + 1)
    | some ``LE.le, #[_, _, a, b] => two a b (fun n => .lt (n + 1)) .ge
    | _, _ => none

def ceilPow (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1

def leProof (a b : Nat) : Expr := mkApp3 (.const ``Nat.le_of_ble_eq_true []) (lit a) (lit b) reflTrue

/-! ## Bounds -/

partial def ub (x : Expr) : M (Nat × Expr) := do
  if let some r := (← read).bounds[x]? then return r
  if let some r := (← get).ubs[x]? then return r
  let r ← go
  modify fun s => {s with ubs := s.ubs.insert x r}
  return r
where
  raise (x h : Expr) (m n : Nat) : Expr := if m = n then h else lem "lt_trans" #[x, lit m, lit n, h, reflTrue]
  capped (r : Nat × Expr) (g : Nat → Expr → Nat × Expr) (d : Nat × Expr) : Nat × Expr :=
    let t := g r.1 r.2; if t.1 < d.1 then t else d
  go : M (Nat × Expr) := do
    if let some n := litOf? x then return (n + 1, lem "lt_lit" #[x, lit (n+1), reflTrue])
    let f := x.getAppFn
    let a := x.getAppArgs
    let w (s : String) (xs : Array Expr) : Nat × Expr := (two32, lem s xs)
    match f.constName? with
    | some ``V.byte => return (256, lem "lt_byte" a)
    | some ``V.tab =>
      let some n := litOf? a[1]! | throwError "no bound for {x}"
      let m := 2 ^ (8 * n)
      return (m, mkAppN (.const ``lt_tab []) (a ++ #[lit m, reflNat (lit m)]))
    | some ``V.sltu => return (2, lem "lt_sltu" a)
    | some ``V.slt => return (2, lem "lt_slt" a)
    | some ``V.slti => return (2, lem "lt_slti" a)
    | some ``V.add =>
      let d := w "lt_add" a
      match litOf? a[1]! with
      | some c => return capped (← ub a[0]!) (fun m h => (m + c, lem "lt_add'" #[a[0]!, a[1]!, lit m, lit (m+c), h, reflNat (lit (m+c))])) d
      | none =>
        let (n, k) ← ub a[1]!
        return capped (← ub a[0]!) (fun m h => (m + n - 1, lem "lt_add2" #[a[0]!, a[1]!, lit m, lit n, lit (m + n - 1), h, k, reflNat (lit (m + n - 1))])) d
    | some ``V.sub => return w "lt_sub" a
    | some ``V.mul =>
      let (n, k) ← ub a[1]!
      return capped (← ub a[0]!) (fun m h => let q := (m - 1) * (n - 1) + 1
        (q, lem "lt_mul2" #[a[0]!, a[1]!, lit m, lit n, lit q, h, k, reflNat (lit q)])) (w "lt_mul" a)
    | some ``V.shl =>
      let d := w "lt_shl" a
      match litOf? a[1]! with
      | some c => return capped (← ub a[0]!) (fun m h => let n := (m - 1) * 2 ^ (c % 32) + 1
          (n, lem "lt_shl'" #[a[0]!, a[1]!, lit m, lit n, h, reflNat (lit n)])) d
      | none => return d
    | some ``V.shr =>
      let (m, h) ← ub a[0]!
      match litOf? a[1]! with
      | some c => let n := (m - 1) / 2 ^ (c % 32) + 1
                  return (n, lem "lt_shr" #[a[0]!, a[1]!, lit m, lit n, h, reflNat (lit n)])
      | none => return (two32, mkApp3 (.const ``V.shr_lt []) a[0]! a[1]! (raise a[0]! h m two32))
    | some ``V.sra => let (m, h) ← ub a[0]!; return w "lt_sra" #[a[0]!, a[1]!, raise a[0]! h m two32]
    | some ``V.and =>
      let (m, h) ← ub a[0]!
      let (n, k) ← ub a[1]!
      if n ≤ m then return (n, lem "lt_and" #[a[1]!, lit n, a[0]!, k])
      else return (m, lem "lt_and'" #[a[0]!, lit m, a[1]!, h])
    | some ``V.or | some ``V.xor =>
      let (m, h) ← ub a[0]!
      let (n, k) ← ub a[1]!
      let e := ceilPow (max m n)
      let q := 2 ^ e
      return (q, lem (if f.constName! == ``V.or then "lt_or" else "lt_xor")
        #[a[0]!, a[1]!, lit q, lit e, raise a[0]! h m q, raise a[1]! k n q, reflNat (lit q)])
    | some ``V.cat =>
      let z (i : Nat) := litOf? a[i]! == some 0
      if z 1 && z 2 && z 3 then return (256, lem "lt_cat1" #[a[0]!])
      if z 2 && z 3 then return (65536, lem "lt_cat2" #[a[0]!, a[1]!])
      if z 3 then return (16777216, lem "lt_cat3" #[a[0]!, a[1]!, a[2]!])
      return w "lt_cat" a
    | some ``V.mulhu =>
      let (m, h) ← ub a[0]!
      let (n, k) ← ub a[1]!
      return w "lt_mulhu" #[a[0]!, a[1]!, raise a[0]! h m two32, raise a[1]! k n two32]
    | some ``V.mulh => return w "lt_mulh" a
    | some ``V.mulhsu => return w "lt_mulhsu" a
    | some ``V.div => return w "lt_div32" a
    | some ``V.divu => let (m, h) ← ub a[0]!; return w "lt_divu" #[a[0]!, a[1]!, raise a[0]! h m two32]
    | some ``V.remu => let (m, h) ← ub a[0]!; return w "lt_remu" #[a[0]!, a[1]!, raise a[0]! h m two32]
    | some ``V.rem => let (m, h) ← ub a[0]!; return w "lt_rem" #[a[0]!, a[1]!, raise a[0]! h m two32]
    | some ``V.sx8 => let (m, h) ← ub a[0]!; return w "lt_sx8" #[a[0]!, raise a[0]! h m 256]
    | some ``V.sx16 => let (m, h) ← ub a[0]!; return w "lt_sx16" #[a[0]!, raise a[0]! h m 65536]
    | some ``byteAt => return (256, lem "lt_byteAt" a)
    | some ``V.len =>
      let (m, h) ← ub a[0]!
      let k := ceilPow m
      return (k + 1, lem "len_le" #[a[0]!, lit k, lit (2 ^ k), raise a[0]! h m (2 ^ k), reflNat (lit (2 ^ k))])
    | some ``V.ones =>
      let (m, h) ← ub a[0]!
      unless 0 < m && m ≤ 65 do throwError "no bound for {x}"
      let q := lit (2 ^ (m - 1))
      return (2 ^ (m - 1), lem "lt_ones" #[a[0]!, lit (m - 1), q, h, reflNat q])
    | some ``look => return w "lt_look" a
    | some ``V.sel =>
      let (m, h) ← ub a[3]!
      let (n, k) ← ub a[4]!
      let q := max m n
      return (q, mkAppN (.const ``lt_sel []) #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, lit q, raise a[3]! h m q, raise a[4]! k n q])
    | some ``ite =>
      unless a.size == 5 && a[0]! == nat do throwError "no bound for {x}"
      let (m, h) ← ub a[3]!
      let (n, k) ← ub a[4]!
      let q := max m n
      return (q, mkAppN (.const ``N.lt_ite []) #[a[1]!, a[2]!, a[3]!, a[4]!, lit q, raise a[3]! h m q, raise a[4]! k n q])
    | some ``BitVec.toNat =>
      match litOf? a[0]! with
      | some 8 => return (256, lem "lt_bv8" #[a[1]!])
      | some 64 => return (2 ^ 64, lem "lt_bv64" #[a[1]!])
      | _ => throwError "no bound for {x}"
    | some ``HMod.hMod =>
      let some m := litOf? a[5]! | throwError "no bound for {x}"
      let d := (m, lem "lt_mod" #[lit m, a[4]!, reflTrue])
      try
        let (n, h) ← ub a[4]!
        return if n < m then (n, lem "lt_mod'" #[a[4]!, lit n, lit m, h]) else d
      catch _ => return d
    | some ``HMul.hMul =>
      unless a[0]! == nat do throwError "no bound for {x}"
      let (m, h) ← ub a[4]!
      let (n, k) ← ub a[5]!
      let q := (m - 1) * (n - 1) + 1
      return (q, lem "lt_prod" #[a[4]!, a[5]!, lit m, lit n, lit q, h, k, reflNat (lit q)])
    | some ``HAdd.hAdd =>
      unless a[0]! == nat do throwError "no bound for {x}"
      let (m, h) ← ub a[4]!
      let (n, k) ← ub a[5]!
      return (m + n - 1, lem "lt_sum" #[a[4]!, a[5]!, lit m, lit n, lit (m + n - 1), h, k, reflNat (lit (m + n - 1))])
    | some ``HDiv.hDiv =>
      let some m := litOf? a[5]! | throwError "no bound for {x}"
      let (n, h) ← ub a[4]!
      let k := (n - 1) / m + 1
      return (k, lem "lt_div" #[a[4]!, lit n, lit m, lit k, h, reflNat (lit k)])
    | _ => throwError "no bound for {x}"

def below (x : Expr) (n : Nat) : M (Option Expr) := do
  try
    let (m, h) ← ub x
    if m = n then return some h
    if m < n then return some (lem "lt_trans" #[x, lit m, lit n, h, reflTrue])
    return none
  catch _ => return none
def small (x : Expr) : M Expr := do
  match ← below x two32 with
  | some h => return h
  | none => throwError "value may not fit a word: {x}"

/-! ## Normal forms -/

def v2 (op : String) (a b : Expr) : Expr := mkApp2 (.const (vn op) []) a b
def cat4 (a b c d : Expr) : Expr := mkApp4 (.const ``V.cat []) a b c d

def evalOp (op : String) (a b : Nat) : Option Nat :=
  match op with
  | "add" => V.add a b | "sub" => V.sub a b | "and" => V.and a b | "or" => V.or a b | "xor" => V.xor a b
  | "shl" => V.shl a b | "shr" => V.shr a b | "sra" => V.sra a b | "sltu" => V.sltu a b | "slt" => V.slt a b
  | "mul" => V.mul a b | "mulh" => V.mulh a b | "mulhsu" => V.mulhsu a b | "mulhu" => V.mulhu a b
  | "div" => V.div a b | "divu" => V.divu a b | "rem" => V.rem a b | "remu" => V.remu a b
  | "byte" => V.byte a b
  | _ => none

/-- `a = m`, then `m` rewritten to `r.1`. -/
def chain (a m : Expr) (h : Option Expr) (r : Res) : Res :=
  match h, r.2 with
  | none, _ => r
  | some h, none => (r.1, some h)
  | some h, some k => (r.1, some (lem "trans3" #[a, m, r.1, h, k]))

def nat2 : Expr := .forallE `a nat (.forallE `b nat nat .default) .default
def congr2 (f a b : Expr) (ra rb : Res) : Option Expr :=
  match ra.2, rb.2 with
  | none, none => none
  | ha, hb => some (lem "two" #[f, a, b, ra.1, rb.1, ha.getD (reflNat a), hb.getD (reflNat b)])

def isV (op : String) (x : Expr) : Option (Expr × Expr) :=
  match x with
  | .app (.app (.const n _) a) b => if n == vn op then some (a, b) else none
  | _ => none
def isCat (x : Expr) : Option (Expr × Expr × Expr × Expr) :=
  match x with
  | .app (.app (.app (.app (.const n _) a) b) c) d => if n == ``V.cat then some (a, b, c, d) else none
  | _ => none

/-- `x` as four bytes, with a proof of `x = V.cat ..`. -/
def asCat (x : Expr) : M (Option ((Expr × Expr × Expr × Expr) × Option Expr)) := do
  if let some c := isCat x then return some (c, none)
  if let some n := litOf? x then
    return some ((lit (n % 256), lit (n / 256 % 256), lit (n / 65536 % 256), lit (n / 16777216 % 256)), some (reflNat x))
  if let some h ← below x 256 then return some ((x, lit 0, lit 0, lit 0), some (lem "to_cat" #[x, h]))
  return none

/-- Read a sum as `k * (x / c)`: the divisor, the factor and the proof. -/
partial def quotient (x hx e : Expr) : Option (Nat × Nat × Expr) :=
  if e.isAppOfArity ``HDiv.hDiv 6 then do
    guard (e.getArg! 4 == x)
    let c ← litOf? (e.getArg! 5)
    return (c, 1, lem "quot_one" #[x, lit c])
  else if let some (a, b) := isV "add" e then do
    let (c, m, h) ← quotient x hx a
    let (c', n, g) ← quotient x hx b
    guard (c == c' && m + n ≤ c)
    return (c, m + n, lem "quot_add" #[x, a, b, lit c, lit m, lit n, lit (m + n), h, g, reflNat (lit (m + n)), hx, leProof (m + n) c])
  else do
    let (l, a, be, f) ← match isV "shl" e, isV "mul" e with
      | some (a, be), _ => some ("quot_shl", a, be, fun n => 2 ^ (n % 32))
      | _, some (a, be) => some ("quot_mul", a, be, fun n => n)
      | _, _ => none
    let n ← litOf? be
    let (c, m, h) ← quotient x hx a
    let k := m * f n
    guard (k ≤ c)
    return (c, k, lem l #[x, a, lit c, lit m, be, lit k, h, reflNat (lit k), hx, leProof k c])

/-- Read `y` as `x` with every bit copied to the `k - 1` places below it: `x`, `k` and the proof. -/
partial def smeared (e : Expr) : Expr × Nat × Expr :=
  let step (y s : Expr) (l : String) : Option (Expr × Nat × Expr) := do
    let (y', ke) ← isV "shr" s
    let k ← litOf? ke
    guard (y' == y && k < 32)
    let (x, k', h) := smeared y
    guard (k == k')
    return (x, k + k, lem l #[ke, x, y, lit (k + k), h, reflTrue, reflNat (lit (k + k))])
  let whole : Option (Expr × Nat × Expr) := do
    let (a, b) ← isV "or" e
    step a b "smear_or" <|> step b a "smear_or'"
  whole.getD (e, 1, lem "smear_one" #[e])

mutual
partial def norm (op : String) (x y : Expr) : M Res := do
  let u := v2 op x y
  let stay : Res := (u, none)
  if let (some a, some b) := (litOf? x, litOf? y) then
    if let some c := evalOp op a b then return (lit c, some (reflNat (lit c)))
  let ly := litOf? y
  let lx := litOf? x
  let swap (l : String) : M Res := do
    let r ← norm op y x
    return chain u (v2 op y x) (some (lem l #[x, y])) r
  match op with
  | "add" =>
    if ly == some 0 then return (x, some (lem "add_zero" #[x, ← small x]))
    if lx.isSome then return ← swap "add_swap"
    if let some b := ly then
      if let some (z, ae) := isV "add" x then
        if let some a := litOf? ae then
          let c := (a + b) % two32
          let m := v2 "add" z (lit c)
          let r ← norm "add" z (lit c)
          return chain u m (some (lem "add_lit" #[ae, y, lit c, z, reflNat (lit c)])) r
      return stay
    if let some (z, ae) := isV "add" x then
      if (litOf? ae).isSome then
        let inner := v2 "add" z y
        let r ← norm "add" z y
        let m := v2 "add" inner ae
        let c := congr2 (.const ``V.add []) inner ae r (ae, none)
        let o ← norm "add" r.1 ae
        return chain u m (some (lem "add_left" #[z, ae, y])) (chain m (v2 "add" r.1 ae) c o)
    if let some (z, ae) := isV "add" y then
      if (litOf? ae).isSome then
        let inner := v2 "add" x z
        let r ← norm "add" x z
        let m := v2 "add" inner ae
        let c := congr2 (.const ``V.add []) inner ae r (ae, none)
        let o ← norm "add" r.1 ae
        return chain u m (some (lem "add_right" #[x, ae, z])) (chain m (v2 "add" r.1 ae) c o)
    let cx ← read
    if (cx.ptrs.contains y || y == cx.sp) && !(cx.ptrs.contains x || x == cx.sp) then
      return (v2 "add" y x, some (lem "add_swap" #[x, y]))
    return stay
  | "sub" =>
    if x == y then return (lit 0, some (lem "sub_self" #[x]))
    if ly == some 0 then return (x, some (lem "sub_zero" #[x, ← small x]))
    if let some b := ly then
      let c := (two32 - b) % two32
      let r ← norm "add" x (lit c)
      return chain u (v2 "add" x (lit c)) (some (lem "sub_lit" #[y, lit c, x, reflNat (lit c),
        mkApp3 (.const ``Nat.le_of_ble_eq_true []) y (lit two32) reflTrue])) r
    if let some hx ← below x two32 then
      if let some (c, k, h) := quotient x hx y then
        if k = c then
          let h := lem "sub_quot" #[x, y, lit c, hx, h]
          let r ← normMod x c
          return chain u (modN x (lit c)) (some h) r
    if let some (q, d) := isV "mul" y then
      for (q, d, sw) in [(q, d, false), (d, q, true)] do
        for (op, l) in [("div", "sub_div"), ("divu", "sub_divu")] do
          if let some (n, d') := isV op q then
            if n == x && d' == d then
              let hx ← small x
              let hd ← small d
              let h := if l == "sub_div" then lem l #[x, d, hx, hd] else lem l #[x, d, hx]
              let to := v2 (if op == "div" then "rem" else "remu") x d
              if !sw then return (to, some h)
              let m := v2 "sub" x (v2 "mul" q d)
              let e := lem "two" #[.const ``V.sub [], x, y, x, v2 "mul" q d, reflNat x, lem "mul_swap" #[d, q]]
              return (to, some (lem "trans3" #[u, m, to, e, h]))
    if let some (z, ae) := isV "add" x then
      if (litOf? ae).isSome then
        let inner := v2 "sub" z y
        let r ← norm "sub" z y
        let m := v2 "add" inner ae
        let c := congr2 (.const ``V.add []) inner ae r (ae, none)
        let o ← norm "add" r.1 ae
        return chain u m (some (lem "sub_left" #[z, ae, y, ← small y])) (chain m (v2 "add" r.1 ae) c o)
      if z == y then return (ae, some (lem "sub_cancel" #[y, ae, ← small y, ← small ae]))
      if ae == y then return (z, some (lem "sub_cancel'" #[y, z, ← small y, ← small z]))
    if let some (z, ae) := isV "add" y then
      if let some a := litOf? ae then
        let b := lit ((two32 - a) % two32)
        let inner := v2 "sub" x z
        let r ← norm "sub" x z
        let m := v2 "add" inner b
        let c := congr2 (.const ``V.add []) inner b r (b, none)
        let o ← norm "add" r.1 b
        return chain u m (some (lem "sub_right" #[x, z, ae, b, ← small z, reflNat b, ← small ae]))
          (chain m (v2 "add" r.1 b) c o)
    return stay
  | "and" =>
    if x == y then return (x, some (lem "and_self" #[x]))
    if lx.isSome then return ← swap "and_swap"
    if ly == some 0 then return (lit 0, some (lem "and_zero" #[x]))
    if let some m := ly then
      let k := ceilPow (m + 1)
      if 2 ^ k = m + 1 then
        if let some h ← below x (2 ^ k) then return (x, some (lem "and_id" #[x, y, lit k, reflNat y, h]))
        if m = 255 then
          let r ← norm "byte" x (lit 0)
          return chain u (v2 "byte" x (lit 0)) (some (lem "and_byte" #[x])) r
        if m = 65535 then
          if let some (a, b, c, d) := isCat x then
            let r ← normCat a b (lit 0) (lit 0)
            return chain u (cat4 a b (lit 0) (lit 0)) (some (lem "mask16" #[a, b, c, d])) r
        return chain u (modN x (lit (2 ^ k))) (some (lem "and_mask" #[y, lit k, x, reflNat y])) (← normMod x (2 ^ k))
      let k := ceilPow (two32 - m)
      if k < 32 && 2 ^ k = two32 - m then
        let hx ← small x
        let r0 ← norm "shr" x (lit k)
        let a := v2 "shr" x (lit k)
        let r ← norm "shl" r0.1 (lit k)
        return chain u (v2 "shl" a (lit k)) (some (lem "and_high" #[x, lit k, y, hx, leProof (k + 1) 32, reflNat y]))
          (chain (v2 "shl" a (lit k)) (v2 "shl" r0.1 (lit k)) (congr2 (.const ``V.shl []) a (lit k) r0 (lit k, none)) r)
    return stay
  | "or" =>
    if x == y then return (x, some (lem "or_self" #[x]))
    if ly == some 0 then return (x, some (lem "or_zero" #[x]))
    if lx == some 0 then return (y, some (lem "zero_or" #[y]))
    if let (some ((a, b, c, d), h), some ((a', b', c', d'), h')) := (← asCat x, ← asCat y) then
      let pick (p q : Expr) : Option Res :=
        match litOf? p, litOf? q with
        | some 0, _ => some (q, some (lem "or_r" #[q]))
        | _, some 0 => some (p, some (lem "or_l" #[p]))
        | some m, some n => some (lit (m ||| n), some (reflNat (lit (m ||| n))))
        | _, _ => none
      if let (some r0, some r1, some r2, some r3) := (pick a a', pick b b', pick c c', pick d d') then
        let orN (p q : Expr) := binNat ``HOr.hOr ``instHOrOfOrOp ``Nat.instOrOp p q
        let cx := cat4 a b c d
        let cy := cat4 a' b' c' d'
        let m := v2 "or" cx cy
        let e := congr2 (.const ``V.or []) x y (cx, h) (cy, h')
        let m2 := cat4 (orN a a') (orN b b') (orN c c') (orN d d')
        let e2 := lem "cat_or" #[a, b, c, d, a', b', c', d']
        let m3 := cat4 r0.1 r1.1 r2.1 r3.1
        let e3 := lem "four" #[orN a a', orN b b', orN c c', orN d d', r0.1, r1.1, r2.1, r3.1, r0.2.get!, r1.2.get!, r2.2.get!, r3.2.get!]
        let r ← normCat r0.1 r1.1 r2.1 r3.1
        return chain u m e (chain m m2 (some e2) (chain m2 m3 (some e3) r))
    if lx.isSome then return ← swap "or_swap"
    if let some m := ly then
      let (n, h) ← ub x
      let k := ceilPow n
      if k < 32 && 0 < m && m % 2 ^ k == 0 && m < two32 then
        let h := if n == 2 ^ k then h else lem "lt_trans" #[x, lit n, lit (2 ^ k), h, reflTrue]
        let r ← norm "add" x y
        return chain u (v2 "add" x y) (some (lem "or_high" #[x, lit k, y, h, leProof (k + 1) 32, reflNat y])) r
    -- low bits below a shifted value
    let shifted (e : Expr) : Option (Expr × Nat) := match isV "shl" e with
      | some (z, k) => (litOf? k).map (z, ·)
      | none => none
    if let some (z, k) := shifted x then
      if k < 32 then
        if let some h ← below y (2 ^ k) then
          let r ← norm "add" x y
          return chain u (v2 "add" x y) (some (lem "or_shl" #[z, lit k, y, leProof (k + 1) 32, h])) r
    if let some (z, k) := shifted y then
      if k < 32 then
        if let some h ← below x (2 ^ k) then
          let r ← norm "add" y x
          return chain u (v2 "add" y x) (some (lem "trans3" #[u, v2 "or" y x, v2 "add" y x, lem "or_swap" #[x, y],
            lem "or_shl" #[z, lit k, x, leProof (k + 1) 32, h]])) r
    -- all bits below the highest set bit
    let (z, k, h) := smeared u
    if k > 1 then
      if let some hz ← below z (2 ^ k) then
        let q := lit (2 ^ k)
        return (mkApp (.const ``V.ones []) (mkApp (.const ``V.len []) z), some (lem "smear_ones" #[lit k, z, u, q, h, hz, reflNat q]))
    return stay
  | "xor" =>
    if lx.isSome then return ← swap "xor_swap"
    if let some m := ly then
      let k := ceilPow (m + 1)
      if m > 1 && 2 ^ k = m + 1 then
        if let some h ← below x (2 ^ k) then
          let r ← norm "sub" y x
          return chain u (v2 "sub" y x) (some (lem "xor_mask" #[x, lit k, y, reflNat y, h, lem "lt_lit" #[y, lit two32, reflTrue]])) r
    if x == y then return (lit 0, some (lem "xor_self" #[x]))
    if ly == some 0 then return (x, some (lem "xor_zero" #[x]))
    if lx == some 0 then return (y, some (lem "zero_xor" #[y]))
    return stay
  | "shl" =>
    if ly == some 0 then return (x, some (lem "shl_zero" #[x, ← small x]))
    if let some k := ly then
      if k == 8 || k == 16 || k == 24 then
        if let some ((a, b, c, d), h) ← asCat x then
          let z := lit 0
          let cx := cat4 a b c d
          let m := v2 "shl" cx y
          let e := congr2 (.const ``V.shl []) x y (cx, h) (y, none)
          let t := if k == 8 then (z, a, b, c) else if k == 16 then (z, z, a, b) else (z, z, z, a)
          let r ← normCat t.1 t.2.1 t.2.2.1 t.2.2.2
          return chain u m e (chain m (cat4 t.1 t.2.1 t.2.2.1 t.2.2.2) (some (lem s!"shl{k}" #[a, b, c, d])) r)
      if let some (z, ae) := isV "shl" x then
        if let some a := litOf? ae then
          let c := a % 32 + k % 32
          if c < 32 then
            let r ← norm "shl" z (lit c)
            return chain u (v2 "shl" z (lit c)) (some (lem "shl_shl" #[z, ae, y, lit c, reflNat (lit c), leProof (c + 1) 32])) r
          return (lit 0, some (lem "shl_out" #[z, ae, y, leProof 32 c]))
    return stay
  | "shr" =>
    if ly == some 0 then return (x, some (lem "shr_zero" #[x]))
    if let some k := ly then
      let (m, h) ← ub x
      if m ≤ 2 ^ (k % 32) then
        return (lit 0, some (lem "shr_none" #[x, y, lit m, h, mkApp3 (.const ``Nat.le_of_ble_eq_true []) (lit m) (lit (2 ^ (k % 32))) reflTrue]))
      if k == 8 || k == 16 || k == 24 then
        if let some (a, b, c, d) := isCat x then
          let z := lit 0
          let t := if k == 8 then (b, c, d, z) else if k == 16 then (c, d, z, z) else (d, z, z, z)
          let r ← normCat t.1 t.2.1 t.2.2.1 t.2.2.2
          return chain u (cat4 t.1 t.2.1 t.2.2.1 t.2.2.2) (some (lem s!"shr{k}" #[a, b, c, d])) r
      if let some (z, me) := isV "add" x then
        if let some m := litOf? me then
          let q := 2 ^ (k % 32)
          if m % q == 0 && m + q ≤ two32 then
            if let some h ← below z q then
              return (lit (m / q), some (lem "shr_high" #[z, y, me, lit q, lit (m / q), h, reflNat (lit q), reflNat me, leProof (m + q) two32]))
      if let some (z, me) := isV "mulhu" x then
        if let some mm := litOf? me then
          if k < 32 then
            let two := 2 ^ (32 + k)
            let d := (two + mm - 1) / mm
            if two ≤ d * mm && d * mm ≤ two + 2 ^ k then
              return (divN z (lit d), some (lem "magic" #[z, me, y, lit d, ← small z, leProof (k + 1) 32,
                leProof two (d * mm), leProof (d * mm) (two + 2 ^ k), leProof 1 d]))
      if let some (z, ae) := isV "shr" x then
        if let some a := litOf? ae then
          if a % 32 + k % 32 < 32 then
            let c := a % 32 + k % 32
            let r ← norm "shr" z (lit c)
            return chain u (v2 "shr" z (lit c)) (some (lem "shr_shr" #[z, ae, y, lit c, reflNat (lit c),
              mkApp3 (.const ``Nat.le_of_ble_eq_true []) (lit (c+1)) (lit 32) reflTrue])) r
      if let some (z, ae) := isV "shl" x then
        if let some a := litOf? ae then
          if a == k && k < 32 then
            let q := 2 ^ (32 - k)
            let r ← normMod z q
            return chain u (modN z (lit q)) (some (lem "shl_shr" #[z, y, lit q, reflTrue, reflNat (lit q)])) r
          if a == 16 && k == 24 then
            let r ← norm "byte" z (lit 1)
            return chain u (v2 "byte" z (lit 1)) (some (lem "shl_shr_byte" #[z])) r
          if a < 32 && k < 32 then
            let q := 2 ^ (32 - a)
            let (op, d, l, top) := if k < a then ("shl", a - k, "shl_shr_up", a) else ("shr", k - a, "shl_shr_down", k)
            let m := modN z (lit q)
            let i ← normMod z q
            let r ← norm op i.1 (lit d)
            return chain u (v2 op m (lit d)) (some (lem l #[z, ae, y, lit q, lit d, leProof (top + 1) 32, reflNat (lit q), reflNat (lit top)]))
              (chain (v2 op m (lit d)) (v2 op i.1 (lit d)) (congr2 (.const (vn op) []) m (lit d) i (lit d, none)) r)
    return stay
  | "sra" =>
    if let some h ← below x 2147483648 then
      let r ← norm "shr" x y
      return chain u (v2 "shr" x y) (some (lem "sra_small" #[x, y, h])) r
    if let some (z, ae) := isV "shl" x then
      if litOf? ae == some 24 && ly == some 24 then
        let b ← norm "byte" z (lit 0)
        let i := v2 "byte" z (lit 0)
        let m := mkApp (.const ``V.sx8 []) i
        let c := b.2.map fun h => lem "one" #[.const ``V.sx8 [], i, b.1, h]
        return chain u m (some (lem "shl_sra8" #[z])) (chain m (mkApp (.const ``V.sx8 []) b.1) c (← normExt "sx8" b.1))
      if litOf? ae == some 16 && ly == some 16 then
        let b ← normMod z 65536
        let i := modN z (lit 65536)
        let m := mkApp (.const ``V.sx16 []) i
        let c := b.2.map fun h => lem "one" #[.const ``V.sx16 [], i, b.1, h]
        return chain u m (some (lem "shl_sra16" #[z])) (chain m (mkApp (.const ``V.sx16 []) b.1) c (← normExt "sx16" b.1))
    return stay
  | "mul" =>
    if lx.isSome then return ← swap "mul_swap"
    if ly == some 1 then return (x, some (lem "mul_one" #[x, ← small x]))
    if ly == some 0 then return (lit 0, some (lem "mul_zero" #[x]))
    return stay
  | "mulhu" =>
    if lx.isSome then return ← swap "mulhu_swap"
    if let some mm := ly then
      if mm > 1 then
        let d := (two32 + mm - 1) / mm
        if d * mm ≤ two32 + 1 then
          return (divN x (lit d), some (lem "magic0" #[x, y, lit d, ← small x, leProof two32 (d * mm), leProof (d * mm) (two32 + 1), leProof 1 d]))
    return stay
  | "divu" =>
    match ly with
    | some 0 | none => return stay
    | some c => return (divN x (lit c), some (lem "divu_lit" #[y, x, reflFalse]))
  | "remu" =>
    match ly with
    | some 0 | none => return stay
    | some c => return (modN x (lit c), some (lem "remu_lit" #[y, x, reflFalse]))
  | "byte" =>
    let some k := ly | return stay
    if let some (a, b, c, d) := isCat x then
      let p := #[a, b, c, d][k]!
      if let some h ← below p 256 then
        let o := (#[a, b, c, d].eraseIdx! k)
        return (p, some (lem s!"byte_cat{k}" #[p, o[0]!, o[1]!, o[2]!, h]))
      return stay
    if k == 0 then if let some h ← below x 256 then return (x, some (lem "byte_small" #[x, h]))
    let (m, h) ← ub x
    if m ≤ 256 ^ k then
      return (lit 0, some (lem "byte_high" #[x, y, lit m, h, mkApp3 (.const ``Nat.le_of_ble_eq_true []) (lit m) (lit (256 ^ k)) reflTrue]))
    if let some (z, ae) := isV "shr" x then
      if let some a := litOf? ae then
        if a % 32 % 8 == 0 then
          let j := a % 32 / 8
          let r ← norm "byte" z (lit (j + k))
          return chain u (v2 "byte" z (lit (j + k))) (some (lem "byte_shr" #[z, ae, y, lit j, reflNat (lit (a % 32))])) r
    if let .app (.const n _) z := x then
      if n == vn "sx16" && k < 2 then
        return chain u (v2 "byte" z y) (some (lem "byte_sx16" #[z, y, leProof (k + 1) 2])) (← norm "byte" z y)
      if n == vn "sx8" && k == 0 then
        return chain u (v2 "byte" z y) (some (lem "byte_sx8" #[z])) (← norm "byte" z y)
    if let some (hi, lo) := isV "add" x then if let some (z, ce) := isV "shl" hi then
      if let some c := litOf? ce then
        if 8 * (k + 1) ≤ c % 32 then
          let r ← norm "byte" lo y
          return chain u (v2 "byte" lo y) (some (lem "byte_add_shl" #[z, ce, lo, y, leProof (8 * (k + 1)) (c % 32)])) r
    if x.isAppOfArity ``HMod.hMod 6 then
      let z := x.getArg! 4
      let me := x.getArg! 5
      if let some m := litOf? me then
        if m != 0 && m % 256 ^ (k + 1) == 0 && (← below z two32).isSome then
          let r ← norm "byte" z y
          return chain u (v2 "byte" z y) (some (lem "byte_mod" #[z, me, y, reflNat (lit 0)])) r
    return stay
  | _ => return stay

partial def normMod (x : Expr) (q : Nat) : M Res := do
  if let some n := litOf? x then return (lit (n % q), some (reflNat (lit (n % q))))
  if let some h ← below x q then return (x, some (lem "mod_id" #[x, lit q, h]))
  if q == 256 then
    let r ← norm "byte" x (lit 0)
    return chain (modN x (lit q)) (v2 "byte" x (lit 0)) (some (lem "mod_byte" #[x])) r
  if let some (z, me) := isV "add" x then
    if let some m := litOf? me then
      if q != 0 && two32 % q == 0 && m % q == 0 then
        return chain (modN x (lit q)) (modN z (lit q)) (some (lem "mod_high" #[z, me, lit q, reflNat (lit 0), reflNat (lit 0)])) (← normMod z q)
  if let some (a, b) := isV "xor" x then
    if q == 2 ^ ceilPow q then
      let ra ← normMod a q
      let rb ← normMod b q
      let m := v2 "xor" (modN a (lit q)) (modN b (lit q))
      let r ← norm "xor" ra.1 rb.1
      return chain (modN x (lit q)) m (some (lem "mod_xor" #[a, b, lit q, lit (ceilPow q), reflNat (lit q)]))
        (chain m (v2 "xor" ra.1 rb.1) (congr2 (.const ``V.xor []) (modN a (lit q)) (modN b (lit q)) ra rb) r)
  if (← read).eager && q != 0 then
    -- the bits below a shift, also in the lowest byte: the kind of a header next to a length that is shifted up
    if let some (z, ke) := isV "shl" x then
      if let some k := litOf? ke then
        if 2 ^ (k % 32) % q == 0 then return (lit 0, some (mkAppN (.const (nm "mod_shl") []) #[z, ke, lit q, reflNat (lit 0)]))
    if let some (z, ke) := isV "byte" x then
      if litOf? ke == some 0 && 256 % q == 0 then
        let r ← normMod z q
        if r.2.isSome then return chain (modN x (lit q)) (modN z (lit q)) (some (mkAppN (.const (nm "mod_low") []) #[z, lit q, reflNat (lit 0)])) r
  return (modN x (lit q), none)

partial def normExt (f : String) (x : Expr) : M Res := do
  let u := mkApp (.const (vn f) []) x
  if let some n := litOf? x then
    let r := lit (if f == "sx8" then V.sx8 n else V.sx16 n)
    return (r, some (reflNat r))
  if let some h ← below x (if f == "sx8" then 128 else 32768) then return (x, some (lem s!"{f}_small" #[x, h]))
  return (u, none)

partial def normCat (a b c d : Expr) : M Res := do
  let u := cat4 a b c d
  if let (some p, some q, some r, some s) := (litOf? a, litOf? b, litOf? c, litOf? d) then
    let v := lit (V.cat p q r s)
    return (v, some (reflNat v))
  let z (e : Expr) := litOf? e == some 0
  if z b && z c && z d then
    if let some h ← below a 256 then return (a, some (lem "cat_one" #[a, h]))
  if let some (x, k) := isV "byte" a then
    if litOf? k == some 0 then
      let is (e : Expr) (k : Nat) := match isV "byte" e with
        | some (y, j) => y == x && litOf? j == some k
        | none => false
      if is b 1 && is c 2 && is d 3 then return (x, some (lem "cat_bytes" #[x, ← small x]))
      if is b 1 && z c && z d then
        if let some h ← below x 65536 then return (x, some (lem "cat_bytes2" #[x, h]))
      if is b 1 && is c 2 && z d then
        if let some h ← below x 16777216 then return (x, some (lem "cat_bytes3" #[x, h]))
  return (u, none)
end

/-! ## Linear facts -/

/-- Terms that `omega` treats as variables, with the facts that come with them. -/
structure Om where
  lctx : LocalContext := {}
  atoms : Std.HashMap Expr Expr := {}
  fvars : Array Expr := #[]
  args : Array Expr := #[]
  hyps : Array Expr := #[]
  noisy : Bool := false
  /-- Split sums and reductions into cases instead of using `%`. -/
  split : Bool := false
  /-- Shifted words are numbers that nothing is known about but their bound. -/
  whole : Bool := false

abbrev OM := StateRefT Om M

def orE (a b : Expr) : Expr := mkApp2 (.const ``Or []) a b
def andE (a b : Expr) : Expr := mkApp2 (.const ``And []) a b

/-- The inverse of an odd number modulo `2 ^ 32`. -/
def inverse (m : Nat) : Nat := (List.range 6).foldl (fun x _ => x * ((2 * two32 * two32 + 2 - m * x) % two32) % two32) m

/-- A rotated product with a constant: the test for divisibility that compilers emit. -/
def rotated (e : Expr) : Option Expr := do
  let (hi, lo) ← isV "add" e
  let (y, a) ← isV "shl" hi
  let (y', b) ← isV "shr" lo
  let k ← litOf? b
  let a ← litOf? a
  guard (y == y' && 0 < k && k < 32 && a == 32 - k)
  let (p, c) := match isV "add" y with
    | some (p, ce) => (p, litOf? ce)
    | none => (y, some 0)
  let c ← c
  let (x, me) ← isV "mul" p
  let m ← litOf? me
  guard (m % 2 == 1)
  let d0 := inverse m
  let d := 2 ^ k * d0
  let l := (two32 - 1) / d
  guard (m * d0 % two32 == 1 && c % 2 ^ k == 0 && d < two32)
  let t := c / 2 ^ k
  let one := reflNat (lit 1)
  let le (a b : Nat) := mkApp3 (.const ``Nat.le_of_ble_eq_true []) (lit a) (lit b) reflTrue
  let say (X h : Expr) : Expr :=
    let z := eqNat (modN X (lit d)) (lit 0)
    mkApp2 (.const ``id [0]) (mkApp2 (.const ``Or []) (mkApp2 (.const ``And []) z (eqNat e (divN X (lit d))))
      (mkApp2 (.const ``And []) (notE z) (ltN (lit l) e))) h
  if c == 0 && p == y then
    return say (modN x (lit two32)) <| lem "rot0" #[x, me, b, lit d0, lit d, lit l, one, le 1 k, le (k + 1) 32, reflNat (lit d), reflNat (lit l), le 1 d0]
  return say (modN (addN x (lit (t * d))) (lit two32)) <| lem "rot" #[x, me, lit c, b, lit d0, lit t, lit d, lit l, one, reflNat (lit c), le 1 k, le (k + 1) 32, reflNat (lit d),
    reflNat (lit l), le 1 d0]

def intT : Expr := .const ``Int []

/-- `e = ` the same operation without the reduction modulo `2 ^ 32`, if the bounds allow it. -/
def exact? (e : Expr) : M (Option Expr) := do
  let a := e.getAppArgs
  let get (x : Expr) : M (Option (Nat × Expr)) := do try return some (← ub x) catch _ => return none
  match e.getAppFn.constName? with
  | some ``V.add =>
    let (some (m, h), some (n, k)) := (← get a[0]!, ← get a[1]!) | return none
    if m + n ≤ two32 + 1 then return some (lem "add_exact" #[a[0]!, a[1]!, lit m, lit n, h, k, leProof (m + n) (two32 + 1)]) else return none
  | some ``V.mul =>
    let (some (m, h), some (n, k)) := (← get a[0]!, ← get a[1]!) | return none
    if (m - 1) * (n - 1) < two32 then return some (lem "mul_exact" #[a[0]!, a[1]!, lit m, lit n, h, k, leProof ((m - 1) * (n - 1)) (two32 - 1)]) else return none
  | some ``V.shl =>
    let some c := litOf? a[1]! | return none
    let some (m, h) ← get a[0]! | return none
    let q := (m - 1) * 2 ^ (c % 32)
    if q < two32 then
      -- stated with the power written out
      let p := lem "shl_exact" #[a[0]!, a[1]!, lit m, h, leProof q (two32 - 1)]
      return some (mkApp2 (.const ``id [0]) (eqNat e (mulN a[0]! (lit (2 ^ (c % 32))))) p)
    else return none
  | some ``V.sub =>
    if (litOf? a[0]!).isSome && (litOf? a[1]!).isSome then return none
    let (some h, some k) := (← below a[0]! two32, ← below a[1]! two32) | return none
    return some (lem "sub_or" #[a[0]!, a[1]!, h, k])
  | _ => return none

mutual
/-- A term that stays opaque, as a fresh variable, with the lemmas known about it. -/
partial def atom (e : Expr) (type : Expr := nat) : OM Expr := do
  if let some x := (← get).atoms[e]? then return x
  let id ← mkFreshFVarId
  let x := Expr.fvar id
  modify fun o => {o with
    lctx := o.lctx.mkLocalDecl id (.mkSimple s!"x{o.fvars.size}") type
    atoms := o.atoms.insert e x
    fvars := o.fvars.push x
    args := o.args.push e}
  if type == nat then
    try
      let (m, h) ← ub e
      if m ≤ 2 ^ 64 then addFact (ltN x (numeral m)) h
    catch _ => pure ()
  if (← get).whole && (e.isAppOf ``V.shl || e.isAppOf ``V.shr) then return x
  let a := e.getAppArgs
  let f := e.getAppFn
  match f.constName? with
  | some ``V.add | some ``V.sub | some ``V.mul | some ``V.shl =>
    if let some h := rotated e then lemma h else if let some h ← exact? e then lemma h
    else if f.isConstOf ``V.add then
      if let (some h, some k) := (← (below a[0]! two32 : M _), ← (below a[1]! two32 : M _)) then lemma (lem "add_or" (a ++ #[h, k]))
  | some ``V.sltu => lemma (lem "sltu_or" a)
  | some ``V.slt => lemma (lem "slt_or" a)
  | some ``V.slti => lemma (lem "slti_or" a)
  | some ``V.sra => if let some n := litOf? a[1]! then
      let m := lit (2 ^ (n % 32))
      lemma (lem "sra_lit" #[a[1]!, m, a[0]!, reflNat m])
  | some ``V.sx8 => lemma (lem "sx8_or" a)
  | some ``V.sx16 => lemma (lem "sx16_or" a)
  | some ``V.int => lemma (lem "int_or" a)
  | some ``V.nat => lemma (lem "nat_or" a)
  | some ``V.div => lemma (lem "div_or" a)
  | some ``V.and | some ``V.or | some ``V.xor =>
    if let (some h, some k) := (← (below a[0]! two32 : M _), ← (below a[1]! two32 : M _)) then
      let l := if f.isConstOf ``V.and then "and_or" else if f.isConstOf ``V.or then "or_or" else "xor_or"
      lemma (lem l (a ++ #[h, k]))
  | some ``V.rem => lemma (lem "rem_or" a)
  | some ``V.sel => lemma (mkAppN (.const ``sel_or []) a)
  | some ``V.mulh => lemma (lem "mulh_or" a)
  | some ``V.mulhsu => lemma (lem "mulhsu_or" a)
  | some ``Min.min => if a[0]! == nat then lemma (lem "min_or" #[a[2]!, a[3]!])
  | some ``Max.max => if a[0]! == nat then lemma (lem "max_or" #[a[2]!, a[3]!])
  | some ``Int.tdiv | some ``Int.tmod => lemma (lem "tdiv_or" a)
  | some ``HDiv.hDiv | some ``HMod.hMod =>
    if a[0]! == intT then lemma (lem "ediv_facts" #[a[4]!, a[5]!])
    else if f.isConstOf ``HMod.hMod then
      if let some m := numOf? a[5]! then
        if let some h ← (below a[4]! (m + m) : M _) then
          lemma (mkApp2 (.const ``id [0]) (orE (andE (ltN a[4]! (lit m)) (eqNat e a[4]!)) (andE (leN (lit m) a[4]!) (eqNat (addN e (lit m)) a[4]!)))
            (lem "mod_or" #[a[4]!, lit m, h]))
  | some ``HMul.hMul =>
    if (← get).atoms.contains (mkAppN f (a.extract 0 4 ++ #[a[5]!, a[4]!])) then
      lemma (mkApp2 (.const (if a[0]! == nat then ``Nat.mul_comm else ``Int.mul_comm) []) a[4]! a[5]!)
  | some ``ite => lemma (mkAppN (.const (nm "ite_or") [1]) a)
  | some ``BitVec.toNat =>
    if let some (w, n) := a[1]!.app2? ``BitVec.ofNat then lemma (mkApp2 (.const ``BitVec.toNat_ofNat []) n w)
  | _ => pure ()
  return x

partial def lemma (h : Expr) : OM Unit := do
  let t ← instantiateMVars (← inferType h)
  if let some t' ← prop t then addFact t' h

partial def addFact (type pf : Expr) : OM Unit := do
  let id ← mkFreshFVarId
  modify fun o => {o with
    lctx := o.lctx.mkLocalDecl id (.mkSimple s!"h{o.fvars.size}") type
    fvars := o.fvars.push (.fvar id)
    hyps := o.hyps.push (.fvar id)
    args := o.args.push pf}

/-- A natural number in the words of `omega`. -/
partial def val (e : Expr) : OM Expr := do
  if let some n := numOf? e then return numeral n
  let a := e.getAppArgs
  let w := numeral two32
  let lit1 (k : Nat) := (numOf? a[k]!).isSome
  if (← get).whole && (e.isAppOf ``V.shl || e.isAppOf ``V.shr) then return ← atom e
  if let some h ← exact? e then
    let _ := h
    return ← atom e
  match e.getAppFn.constName? with
  | some ``V.add =>
    if (rotated e).isSome then return ← atom e
    if (← get).split && (litOf? a[1]!).isNone || (← get).split && (← (below a[0]! two32 : M _)).isSome then return ← atom e
    return modN (addN (← val a[0]!) (← val a[1]!)) w
  | some ``V.sub => return modN (subN (addN w (← val a[0]!)) (← val a[1]!)) w
  | some ``V.mul => return modN (← val (mulN a[0]! a[1]!)) w
  | some ``V.mulhu => return divN (← val (mulN a[0]! a[1]!)) w
  | some ``V.shl => match litOf? a[1]! with
    | some k => return modN (mulN (← val a[0]!) (numeral (2 ^ (k % 32)))) w
    | none => atom e
  | some ``V.shr => match litOf? a[1]! with
    | some k => return divN (← val a[0]!) (numeral (2 ^ (k % 32)))
    | none => atom e
  | some ``V.byte => match litOf? a[1]! with
    | some k => return modN (divN (← val a[0]!) (numeral (256 ^ k))) (numeral 256)
    | none => atom e
  | some ``V.cat =>
    let b (x : Expr) (k : Nat) : OM Expr := do
      let m := modN (← val x) (numeral 256)
      return if k = 1 then m else mulN (numeral k) m
    return addN (addN (addN (← b a[0]! 1) (← b a[1]! 256)) (← b a[2]! 65536)) (← b a[3]! 16777216)
  | some ``HAdd.hAdd => if a[0]! == nat then return addN (← val a[4]!) (← val a[5]!) else atom e
  | some ``HSub.hSub => if a[0]! == nat then return subN (← val a[4]!) (← val a[5]!) else atom e
  | some ``HMul.hMul => if a[0]! == nat && (lit1 4 || lit1 5) then return mulN (← val a[4]!) (← val a[5]!) else atom e
  | some ``HDiv.hDiv => if a[0]! == nat && lit1 5 then return divN (← val a[4]!) (← val a[5]!) else atom e
  | some ``HMod.hMod =>
    if a[0]! == nat && (← get).split then
      if let some m := numOf? a[5]! then
        if (← (below a[4]! (m + m) : M _)).isSome then return ← atom e
    if a[0]! == nat && lit1 5 then return modN (← val a[4]!) (← val a[5]!) else atom e
  | some ``HPow.hPow => match litOf? a[4]!, litOf? a[5]! with
    | some x, some y => return numeral (x ^ y)
    | _, _ => atom e
  | _ => atom e

/-- An integer in the words of `omega`. -/
partial def ival (e : Expr) : OM Expr := do
  if let some n := e.int? then return toExpr n
  let a := e.getAppArgs
  let f := e.getAppFn
  let again (k : Nat) : OM Expr := do return mkAppN f (a.extract 0 k ++ #[← ival a[k]!, ← ival a[k+1]!])
  match f.constName? with
  | some ``HAdd.hAdd | some ``HSub.hSub => again 4
  | some ``Neg.neg => return mkAppN f #[a[0]!, a[1]!, ← ival a[2]!]
  | some ``HMul.hMul =>
    let x ← ival a[4]!
    let y ← ival a[5]!
    if x.int?.isSome || y.int?.isSome then return mkAppN f (a.extract 0 4 ++ #[x, y]) else atom e intT
  | some ``HDiv.hDiv | some ``HMod.hMod =>
    let y ← ival a[5]!
    if y.int?.isSome then return mkAppN f (a.extract 0 4 ++ #[← ival a[4]!, y]) else atom e intT
  | some ``Nat.cast => return mkAppN f #[a[0]!, a[1]!, ← val a[2]!]
  | some ``Int.ofNat => return mkApp3 (.const ``Nat.cast [0]) intT (.const ``instNatCastInt []) (← val a[0]!)
  | some ``V.int => match litOf? a[0]! with
    | some n => return toExpr (V.int n)
    | none => atom e intT
  | _ => atom e intT

/-- A proposition in the words of `omega`, or `none`. -/
partial def prop (e : Expr) : OM (Option Expr) := do
  let a := e.getAppArgs
  let f := e.getAppFn
  let two (f : Expr → Expr → Expr) (x y : Expr) : OM (Option Expr) := do return some (f (← val x) (← val y))
  let both (n : Name) : OM (Option Expr) := do
    match ← prop a[0]!, ← prop a[1]! with
    | some x, some y => return some (mkApp2 (.const n []) x y)
    | _, _ => return none
  let ints (k : Nat) (g : Expr) : OM (Option Expr) := do return some (mkAppN g (a.extract 0 k ++ #[← ival a[k]!, ← ival a[k+1]!]))
  match f.constName? with
  | some ``Eq => if a[0]! == nat then two eqNat a[1]! a[2]! else if a[0]! == intT then ints 1 f else return none
  | some ``Ne => if a[0]! == nat then return some (notE (eqNat (← val a[1]!) (← val a[2]!))) else if a[0]! == intT then ints 1 f else return none
  | some ``LT.lt => if a[0]! == nat then two ltN a[2]! a[3]! else if a[0]! == intT then ints 2 f else return none
  | some ``LE.le => if a[0]! == nat then two leN a[2]! a[3]! else if a[0]! == intT then ints 2 f else return none
  | some ``GT.gt => if a[0]! == nat then two ltN a[3]! a[2]! else if a[0]! == intT then ints 2 f else return none
  | some ``GE.ge => if a[0]! == nat then two leN a[3]! a[2]! else if a[0]! == intT then ints 2 f else return none
  | some ``V.ltu => two ltN a[0]! a[1]!
  | some ``V.lts =>
    let f (y : Expr) := modN (addN y (numeral 2147483648)) (numeral two32)
    two (fun x y => ltN (f x) (f y)) a[0]! a[1]!
  | some ``Not => return (← prop a[0]!).map notE
  | some ``And => both ``And
  | some ``Or => both ``Or
  | some ``Iff => both ``Iff
  | some ``True => return some e
  | some ``False => return some e
  | _ => match e with
    | .forallE n x y bi =>
      if y.hasLooseBVars then return none
      match ← prop x, ← prop y with
      | some x, some y => return some (.forallE n x y bi)
      | _, _ => return none
    | _ => return none
end

def callOmega (lctx : LocalContext) (hyps : Array Expr) (g : Expr) : MetaM (Option Expr × String) :=
  withLCtx lctx {} do
    let m ← mkFreshExprMVar g
    let main : MetaM (Option Expr × String) := do
      let some mv ← m.mvarId!.falseOrByContra | return (some (← instantiateMVars m), "")
      mv.withContext do
        let new := (← getLCtx).foldl (init := hyps) fun acc d =>
          if lctx.contains d.fvarId || d.isImplementationDetail then acc else acc.push d.toExpr
        Omega.omega new.toList mv {}
      return (some (← instantiateMVars m), "")
    tryCatchRuntimeEx main fun e => return (none, ← e.toMessageData.toString)

/-- Prove `goal` from facts by `omega`, over fresh variables. -/
def linear (facts : Array (Expr × Expr)) (goal : Expr) (noisy := false) (split := false) (whole := false) : M (Option Expr) := do
  let t0 ← IO.monoMsNow
  let r ← (do
    let go : OM (Option Expr) := do
      let some g ← prop goal | return none
      for (t, h) in facts do
        if let some t' ← prop t then addFact t' h
      let o ← get
      let (pf?, t) ← callOmega o.lctx o.hyps g
      if o.noisy then modifyThe Stats fun s => {s with note := t}
      let some pf := pf? | return none
      if pf.hasMVar then return none
      let f := o.lctx.mkLambda o.fvars pf
      return some (mkAppN f o.args)
    go.run' {noisy, split, whole})
  let t1 ← IO.monoMsNow
  modify fun s => {s with calls := s.calls + 1, omegaMs := s.omegaMs + (t1 - t0)}
  return r

/-- Inputs that a term speaks about. -/
partial def rootsOf (e : Expr) : M (Array Expr) := do
  if let some r := (← get).roots[e]? then return r
  let r ← go e
  modify fun s => {s with roots := s.roots.insert e r}
  return r
where
  go (e : Expr) : M (Array Expr) := do
    if (litOf? e).isSome then return #[]
    let a := e.getAppArgs
    match e.getAppFn.constName? with
    | some n =>
      if n == ``BitVec.toNat || n == ``List.length || n == ``look || n == ``byteAt then return #[e]
      let mut out := #[]
      for x in a do
        for y in ← rootsOf x do unless out.contains y do out := out.push y
      return out
    | none =>
      if let .forallE _ x y _ := e then
        let mut out ← rootsOf x
        for r in ← rootsOf y do unless out.contains r do out := out.push r
        return out
      return if e.isFVar then #[e] else #[]

/-- The facts that share inputs with the goal, directly or through other facts. -/
def relevant (facts : Array (Expr × Expr)) (goal : Expr) : M (Array (Expr × Expr)) := do
  let mut want := Std.HashSet.ofArray (← rootsOf goal)
  let mut fs : Array (Expr × Expr) := #[]
  let mut rest := #[]
  for (t, h) in facts do rest := rest.push (t, h, ← rootsOf t)
  let mut grew := true
  while grew do
    grew := false
    let mut later := #[]
    for (t, h, rs) in rest do
      if rs.isEmpty || rs.any want.contains then
        fs := fs.push (t, h)
        for r in rs do want := want.insert r
        grew := true
      else later := later.push (t, h, rs)
    rest := later
  return fs

/-- The equations that define the names in the goal, and the facts about nothing else. -/
def direct (facts : Array (Expr × Expr)) (goal : Expr) : M (Array (Expr × Expr)) := do
  let mut want := Std.HashSet.ofArray (← rootsOf goal)
  let mut grew := true
  while grew do
    grew := false
    for (t, _) in facts do
      let some (_, x, v) := t.app3? ``Eq | continue
      if x.isFVar && want.contains x then
        for r in ← rootsOf v do
          unless want.contains r do
            want := want.insert r
            grew := true
  let mut fs : Array (Expr × Expr) := #[]
  for (t, h) in facts do
    if (← rootsOf t).all want.contains then fs := fs.push (t, h)
  return fs

/-- The facts about the goal's inputs and the inputs that share a fact with them. -/
def close (facts : Array (Expr × Expr)) (goal : Expr) : M (Array (Expr × Expr)) := do
  let first := Std.HashSet.ofArray (← rootsOf goal)
  let mut want := first
  for (t, _) in facts do
    let rs ← rootsOf t
    if rs.size ≤ 3 && rs.any first.contains then for r in rs do want := want.insert r
  let mut fs := #[]
  for (t, h) in facts do
    if (← rootsOf t).all want.contains then fs := fs.push (t, h)
  return fs

/-! ## Known values -/

/-- Rebuild a value with the values known on this path. Proofs use bound variable 0. -/
partial def reval (st : St) (e : Expr) (force := false) : M Res := do
  if st.known.isEmpty && !force then return (e, none)
  if (litOf? e).isSome then return (e, none)
  for (x, n, d, f) in st.known do
    if x == e then return (lit n, some (st.lift d f))
  let a := e.getAppArgs
  let f := e.getAppFn
  match f.constName? with
  | some n =>
    if n == ``V.cat then
      let r ← a.mapM (reval st · force)
      if !force && r.all (·.2.isNone) then return (e, none)
      let g (i : Nat) := r[i]!.2.getD (reflNat a[i]!)
      let h := lem "four" #[a[0]!, a[1]!, a[2]!, a[3]!, r[0]!.1, r[1]!.1, r[2]!.1, r[3]!.1, g 0, g 1, g 2, g 3]
      let h := if r.all (·.2.isNone) then none else some h
      return chain e (cat4 r[0]!.1 r[1]!.1 r[2]!.1 r[3]!.1) h (← normCat r[0]!.1 r[1]!.1 r[2]!.1 r[3]!.1)
    if n == ``V.sx8 || n == ``V.sx16 then
      let r ← reval st a[0]! force
      match r.2 with
      | none => if force then return ← normExt (n.getString!) r.1 else return (e, none)
      | some h => return chain e (.app f r.1) (some (lem "one" #[f, a[0]!, r.1, h])) (← normExt (n.getString!) r.1)
    if n == ``V.len || n == ``V.ones then
      let r ← reval st a[0]! force
      let v : Res := match litOf? r.1 with
        | some x => let v := lit (if n == ``V.len then V.len x else V.ones x); (v, some (reflNat v))
        | none => (.app f r.1, none)
      return chain e (.app f r.1) (r.2.map fun h => lem "one" #[f, a[0]!, r.1, h]) v
    if n.getPrefix == `RV2Lean.Contract.V && a.size == 2 && n != ``V.slti then
      let x ← reval st a[0]! force
      let y ← reval st a[1]! force
      match congr2 f a[0]! a[1]! x y with
      | none => if force then return ← norm n.getString! x.1 y.1 else return (e, none)
      | h => return chain e (mkApp2 f x.1 y.1) h (← norm n.getString! x.1 y.1)
    if n == ``HMod.hMod || n == ``HDiv.hDiv then
      let x ← reval st a[4]! force
      if x.2.isNone && !force then return (e, none)
      let g := mkAppN f (a.extract 0 4)
      let h := congr2 g a[4]! a[5]! x (a[5]!, none)
      let e' := mkApp2 g x.1 a[5]!
      let some m := litOf? a[5]! | return (e', h)
      if n == ``HMod.hMod then return chain e e' h (← normMod x.1 m)
      match litOf? x.1 with
      | some v => return chain e e' h (lit (v / m), some (reflNat (lit (v / m))))
      | none => return (e', h)
    return (e, none)
  | none => return (e, none)

/-- Powers and entries of constant lists whose index is known on this path, each with its value. -/
partial def lookups (st : St) (facts : Array (Expr × Expr)) (goal p : Expr) : M (Array (Expr × Expr)) := do
  if st.known.isEmpty then return #[]
  let mut out := #[]
  let mut seen : Std.HashSet Expr := {}
  let mut todo := #[goal] ++ facts.map (·.1)
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    if seen.contains e || e.hasLooseBVars then continue
    seen := seen.insert e
    let index? := if e.isAppOfArity ``HPow.hPow 6 && e.getArg! 0 == nat && (numOf? (e.getArg! 4)).isSome then some 5
      else if e.isAppOfArity ``List.getD 4 && e.getArg! 0 == nat && !(e.getArg! 1).hasFVar then some 2 else none
    match index? with
    | some k =>
      let x := e.getArg! k
      if (litOf? x).isSome then continue
      let (n, some h) ← reval st x | continue
      let some i := litOf? n | continue
      let at' (x : Expr) := mkAppN e.getAppFn (e.getAppArgs.set! k x)
      let v ← if k == 5 then pure (some ((numOf? (e.getArg! 4)).get! ^ i)) else entry (e.getArg! 1) i (e.getArg! 3)
      let some v := v | continue
      let t := eqNat e (lit v)
      let f := Expr.lam `x nat (at' (.bvar 0)) .default
      out := out.push (t, hinted t (mkApp6 (.const ``congrArg [1, 1]) nat nat x n f (h.instantiate1 p)))
    | none => for a in e.getAppArgs do todo := todo.push a
  return out
where
  entry (l : Expr) (i : Nat) (d : Expr) : M (Option Nat) := do
    match l.app3? ``List.cons, i with
    | some (_, x, _), 0 => return numOf? x
    | some (_, _, t), i + 1 => entry t i d
    | none, _ => return if l.isAppOf ``List.nil then numOf? d else none

/-- What a fact that compares a byte of a region with 0 says about the first 0 there. -/
def firstFact (firsts : Array (Expr × Expr)) (t h : Expr) : Option (Expr × Expr) := do
  let (neg, e) := match t.not? with
    | some e => (true, e)
    | none => match t.app3? ``Ne with
      | some (_, a, b) => (true, eqNat a b)
      | none => (false, t)
  let (_, x, z) ← e.app3? ``Eq
  guard (litOf? z == some 0 && x.isAppOfArity ``BitVec.toNat 2 && x.appArg!.isAppOfArity ``List.getD 4)
  let l := x.appArg!.getArg! 1
  let j := x.appArg!.getArg! 2
  let (_, idx) ← firsts.find? (·.1 == l)
  let len := mkApp2 (.const ``List.length [0]) (mkApp (.const ``BitVec []) (numeral 8)) l
  if neg then return (orE (leN len idx) (notE (eqNat j idx)), mkAppN (.const ``idx_ne []) #[l, j, h])
  return (orE (leN len j) (leN idx j), mkAppN (.const ``idx_le []) #[l, j, h])

/-- A proof of `goal` under the path condition, in terms of bound variable 0. Only facts that
share inputs with the goal, directly or through other facts, are used. -/
def prove? (st : St) (goal : Expr) : M (Option Expr) := do
  let cx ← read
  withLocalDeclD `p st.P fun p => do
    let mut all := cx.facts
    for k in [0:st.facts.size] do all := all.push (st.facts[k]!, st.factProof k p)
    if cx.eager && !cx.firsts.isEmpty then
      let mut more := #[]
      for (t, h) in all do
        if let some x := firstFact cx.firsts t h then more := more.push x
      all := all ++ more
    let fs ← relevant (all ++ (← lookups st all goal p)) goal
    -- with summaries there are many facts about loops: those about the goal's own inputs settle most questions
    let near ← if cx.eager then close fs goal else pure #[]
    let shifts := cx.eager && (goal.find? fun e => e.isAppOf ``V.shl || e.isAppOf ``V.shr).isSome
    -- bounds alone are often enough, and give the shortest proofs
    let r ← if cx.eager then linear #[] goal (whole := shifts) else pure none
    let r ← if r.isNone && shifts then linear near goal (whole := true) else pure r
    let r ← if r.isNone && cx.eager && near.size < fs.size then linear near goal else pure r
    let r ← if r.isSome then pure r else linear fs goal
    -- a dry run needs the answer only
    if cx.dry && cx.eager then return r.map fun _ => default
    match r with
    | none => return none
    | some h => return some (h.abstract #[p])


/-! ## Steps -/

def symE (st : St) : Expr :=
  let trT := .const ``Tr []
  let mem := st.mem.foldr (fun t l => mkApp3 (.const ``List.cons [0]) trT t.expr l) (.app (.const ``List.nil [0]) trT)
  mkApp3 (.const ``Sym.mk []) (lit st.pc) st.regs.expr mem
def memE (st : St) : Expr := (symE st).appArg!
def goalE (E : Expr) (st : St) : Expr := mkApp3 (.const ``Goal []) E st.P (symE st)

def someE (ty x : Expr) : Expr := mkApp2 (.const ``Option.some [0]) ty x
def pairT (a b : Expr) : Expr := mkApp2 (.const ``Prod [0, 0]) a b
def pairE (ta tb a b : Expr) : Expr := mkApp4 (.const ``Prod.mk [0, 0]) ta tb a b
def reflSome (ty x : Expr) : Expr := mkApp2 (.const ``Eq.refl [1]) (.app (.const ``Option [0]) ty) (someE ty x)

/-- A theorem of its own for `pf : type`, over the free variables in it. `mkAuxTheorem` would check the
term twice, first with the slower checker of `MetaM`. The kernel may work in the background, unless `now` is set. -/
def addTheorem (type pf : Expr) (now := false) : MetaM Expr := do
  let mut vars := Lean.collectFVars (Lean.collectFVars {} type) pf
  let mut k := 0
  while k < vars.fvarIds.size do
    vars := Lean.collectFVars vars (← vars.fvarIds[k]!.getType)
    k := k + 1
  let lctx ← getLCtx
  let xs := (vars.fvarIds.filterMap lctx.find?).qsort (·.index < ·.index) |>.map (·.toExpr)
  let name ← mkAuxDeclName `part
  let decl := .thmDecl { name, levelParams := [], type := ← mkForallFVars xs type, value := ← mkLambdaFVars xs pf }
  if now then withOptions (Elab.async.set · false) (addDecl decl) else addDecl decl
  return mkAppN (.const name []) xs

def aux (type pf : Expr) : M Expr := do
  if (← read).dry then return pf
  let r ← addTheorem type pf
  return r

def fetchAt (pc : Nat) : M (Nat × Machine.RiscV.Instr × Expr × Expr) := do
  let cx ← read
  if let some r := (← cx.fetches.get)[pc]? then return r
  let some (w, i) := fetch cx.target.code pc | throwError "no instruction at {pc}"
  let iE := toExpr i
  let ty := pairT nat (.const ``Machine.RiscV.Instr [])
  let v := pairE nat (.const ``Machine.RiscV.Instr []) (lit w) iE
  let type := mkApp3 (.const ``Eq [1]) (.app (.const ``Option [0]) ty)
    (mkApp2 (.const ``fetch []) (.app (.const ``Target.code []) cx.T) (lit pc)) (someE ty v)
  let pf ← aux type (reflSome ty v)
  let r := (w, i, iE, pf)
  cx.fetches.modify (·.insert pc r)
  return r

def natFn : Expr := .forallE `a nat nat .default

/-- `reads (reg R) = some v` for the instruction at `pc`. It is one theorem for all register files, so that
the kernel looks into the instruction once and not at each visit. `v` is given for the register file `bvar 0`. -/
def reading (st : St) (reads : Expr → Expr) (ty v : Expr) : M Expr := do
  let cx ← read
  let R := mkApp (.const ``reg []) st.regs.expr
  if cx.dry then return default
  let thm ← match (← cx.shapes.get)[st.pc]? with
    | some thm => pure thm
    | none =>
      let type := Expr.forallE `g natFn (mkApp3 (.const ``Eq [1]) (.app (.const ``Option [0]) ty) (reads (.bvar 0)) (someE ty v)) .default
      let thm ← addTheorem type (.lam `g natFn (reflSome ty v) .default)
      cx.shapes.modify (·.insert st.pc thm)
      pure thm
  return .app thm R

/-- The registers of an unknown register file `bvar 0`. -/
def anyRegs : TN := (List.range 32).foldl (fun t r => t.put r (.app (.bvar 0) (lit r))) .nil

/-- Either a way to go on, with the wrapper for the proof, or a finished proof. -/
inductive Next where
  | go (st : St) (wrap : Expr → Expr)
  | done (pf : Expr)
  deriving Inhabited

def fact (st : St) (c : Expr) : St :=
  {st with P := mkApp2 (.const ``And []) st.P c, facts := st.facts.push c}

/-- Record `x = n` for the newest path fact, of type `x = n` or `n = x`. -/
def learn (st : St) : St :=
  let d := st.facts.size
  let c := st.facts.back!
  match c.app3? ``Eq with
  | some (_, a, b) =>
    let p : Expr := .proj ``And 1 (.bvar 0)
    match litOf? a, litOf? b with
    | none, some n => {st with known := st.known.push (a, n, d, under st p)}
    | some n, none => {st with known := st.known.push (b, n, d, under st (symNat a b p))}
    | _, _ => st
  | none => st

/-- The same comparison with constants on one side: `y = 5` for `V.add y 3 = 8`, and `j = k` for `V.add p j = V.add p k`. -/
def solved (c : Expr) : Option Expr := do
  let (neg, c) := match c.not? with
    | some f => (true, f)
    | none => (false, c)
  let sides (a b : Expr) : Option (Expr × Expr) := match isV "add" a, isV "add" b with
    | some (z, x), some (z', y) => if z == z' then some (x, y) else none
    | some (z, k), none => do
      let k ← litOf? k
      let n ← litOf? b
      guard (k ≤ n)
      return (z, lit (n - k))
    | none, some (z, k) => do
      let k ← litOf? k
      let n ← litOf? a
      guard (k ≤ n)
      return (lit (n - k), z)
    | none, none => none
  match c.getAppFn.constName?, c.getAppArgs with
  | some ``Eq, #[_, a, b] => let (a, b) ← sides a b; return if neg then notE (eqNat a b) else eqNat a b
  | some ``Ne, #[_, a, b] => let (a, b) ← sides a b; return notE (eqNat a b)
  | some ``V.ltu, #[a, b] => let (a, b) ← sides a b; return if neg then leN b a else ltN a b
  | _, _ => none

/-- Keep the path condition short. The newest fact may make older ones about the same value redundant, and a value
that is not the least or the greatest one left moves the bound. A loop that counts up to an input then has a
condition of constant size. The wrapper goes back to the longer condition. -/
def tidy (E : Expr) (st : St) : M (St × (Expr → Expr)) := do
  let same : St × (Expr → Expr) := (st, id)
  -- the end of an iteration goes back to the condition at its start
  if (← read).trial.isSome || (← read).loop.isSome then return same
  let some c0 := st.facts.back? | return same
  let mut c := c0
  let mut cPf : Option Expr := none
  if let some c' := solved c0 then
    if let some h ← prove? st c' then
      c := c'
      cPf := some h
  let some (x, new) := compared c | return same
  let last := st.facts.size - 1
  let mut lo := 0
  let top ← match (← read).bounds[x]? with
    | some (n, _) => pure n
    | none => try pure (← ub x).1 catch _ => pure two32
  let mut hi := top
  let mut old : Array Nat := #[]
  let mut gone : Array Nat := #[]
  for k in [0:last] do
    if let some (y, r) := compared st.facts[k]! then
      if y == x then
        old := old.push k
        match r with
        | .lt n => hi := min hi n
        | .ge n => lo := max lo n
        | .ne n => gone := gone.push n
        | .eq _ => return same
  if old.isEmpty && cPf.isNone then return same
  -- the facts to keep, each by its number or with a proof of its own under the old condition
  let mut merged : Array Expr := #[]
  match new with
  | .eq _ => pure ()
  | .ne n => gone := gone.push n
  | .lt n => hi := min hi n
  | .ge n => lo := max lo n
  while lo < hi && gone.contains lo do lo := lo + 1
  while lo < hi && gone.contains (hi - 1) do hi := hi - 1
  let mut middle := false
  if let .ne n := new then
    if lo ≤ n && n < hi then
      -- other facts may rule out the few values below
      if n - lo > 4 && gone.size > 3 then middle := true
      else if (← prove? st (leN (lit (n + 1)) x)).isNone then middle := true
      else lo := n + 1
  if middle && cPf.isNone then return same
  let mut isEq := new matches .eq _
  if !isEq && lo + 1 == hi then
    isEq := true
    c := eqNat x (lit lo)
    let some h ← prove? st c | return same
    cPf := some h
  unless isEq do
    if middle then merged := #[c] else
    if lo != 0 then merged := merged.push (leN (lit lo) x)
    if hi != top then merged := merged.push (ltN x (lit hi))
  let hyp : Expr := .bvar 0
  let blocks := (← read).blocks
  let mut Q : Expr := .const ``True []
  let mut pf : Expr := .const ``True.intro []
  let mut st' : St := {st with facts := #[], known := #[], fits := #[], P := Q}
  let add (Q pf t h : Expr) : Expr × Expr := (mkApp2 (.const ``And []) Q t, mkApp4 (.const ``And.intro []) Q t pf h)
  let mut keep : Array (Expr × Expr) := #[]
  for (k, m, d, f) in st.fits do
    unless st.fits.any fun (k', m', _) => k' == k && m' > m do
      keep := keep.push (leN (lit m) blocks[k + 1]!.len, st.lift d f)
  for k in [0:last] do
    let stale := old.contains k && !middle && (isEq || match compared st.facts[k]! with
      | some (_, .ne n) => n < lo || hi ≤ n
      | _ => true)
    -- `fits` holds the lengths already
    let len := (compared st.facts[k]!).any fun (y, r) => r matches .ge _ && blocks.any fun b => b.kind matches .region _ && b.len == y
    unless stale || len do keep := keep.push (st.facts[k]!, st.factProof k hyp)
  if isEq then keep := keep.push (c, cPf.getD (st.factProof last hyp))
  for t in merged do
    let some h ← prove? st t | return same
    keep := keep.push (t, h)
  for (t, h) in keep do
    if st'.facts.contains t then continue
    (Q, pf) := add Q pf t h
    st' := learn {st' with P := Q, facts := st'.facts.push t}
  for (k, m, _, _) in st.fits do
    let t := leN (lit m) blocks[k + 1]!.len
    if let some i := st'.facts.findIdx? (· == t) then
      unless st'.fits.any fun (k', _) => k' == k do
        st' := {st' with fits := st'.fits.push (k, m, st'.facts.size, .lam `p st'.P (st'.factProof i (.bvar 0)) .default)}
  let imp := .lam `p st.P pf .default
  let final := st'
  return (final, fun k => mkAppN (.const ``Goal.weaken []) #[E, st.P, final.P, symE final, imp, k])

/-- After something new is known, rewrite the registers. -/
def refresh (E : Expr) (st : St) : M (St × (Expr → Expr)) := do
  let mut st := st
  let mut ws : Array (Expr → Expr) := #[]
  for r in [1:32] do
    let v := st.reg r
    let (v', h?) ← reval st v
    if let some h := h? then
      let st' := {st with regs := st.regs.put r v'}
      let sy := symE st
      let args := #[E, st.P, lit st.pc, st.regs.expr, sy.appArg!, lit r, v',
        mkApp3 (.const ``Nat.le_of_ble_eq_true []) (lit (r + 1)) (lit 32) reflTrue, under st h]
      ws := ws.push fun k => mkAppN (.const ``Goal.name []) (args.push k)
      st := st'
  return (st, fun k => ws.foldr (fun w k => w k) k)

def aluOf (st : St) (pc : Nat) (i : Machine.RiscV.Instr) : Option (Nat × (Sum Nat (String × Expr × Expr))) :=
  let g (r : Machine.RiscV.Reg) := st.reg r.val
  let im (x : Int) := lit (Machine.RiscV.unsigned x)
  let r3 (op : String) (rd a b : Machine.RiscV.Reg) := some (rd.val, .inr (op, g a, g b))
  let ri (op : String) (rd a : Machine.RiscV.Reg) (x : Int) := some (rd.val, .inr (op, g a, im x))
  let sh (op : String) (rd a : Machine.RiscV.Reg) (n : Nat) := some (rd.val, .inr (op, g a, lit n))
  match i with
  | .lui rd n => some (rd.val, .inl (n * 4096 % two32))
  | .auipc rd n => some (rd.val, .inl ((pc + n * 4096) % two32))
  | .addi rd a x => ri "add" rd a x
  | .slti rd a x => ri "slti" rd a x
  | .sltiu rd a x => ri "sltu" rd a x
  | .xori rd a x => ri "xor" rd a x
  | .ori rd a x => ri "or" rd a x
  | .andi rd a x => ri "and" rd a x
  | .slli rd a n => sh "shl" rd a n
  | .srli rd a n => sh "shr" rd a n
  | .srai rd a n => sh "sra" rd a n
  | .add rd a b => r3 "add" rd a b
  | .sub rd a b => r3 "sub" rd a b
  | .sll rd a b => r3 "shl" rd a b
  | .slt rd a b => r3 "slt" rd a b
  | .sltu rd a b => r3 "sltu" rd a b
  | .xor rd a b => r3 "xor" rd a b
  | .srl rd a b => r3 "shr" rd a b
  | .sra rd a b => r3 "sra" rd a b
  | .or rd a b => r3 "or" rd a b
  | .and rd a b => r3 "and" rd a b
  | .mul rd a b => r3 "mul" rd a b
  | .mulh rd a b => r3 "mulh" rd a b
  | .mulhsu rd a b => r3 "mulhsu" rd a b
  | .mulhu rd a b => r3 "mulhu" rd a b
  | .div rd a b => r3 "div" rd a b
  | .divu rd a b => r3 "divu" rd a b
  | .rem rd a b => r3 "rem" rd a b
  | .remu rd a b => r3 "remu" rd a b
  | _ => none

/-- A value that is one of the inputs again on this path, such as a length that was shifted into a header byte and is read back.
Values at a few numbers suggest it, and the facts of the path must prove it. Only for the run with summaries: there the input stays open,
and a long term for it hides the bound of the next loop. -/
def asInput (st : St) (u : Expr) (r : Res) : M Res := do
  let cx ← read
  unless cx.eager && r.1.isApp && !r.1.isAppOf ``BitVec.toNat && (litOf? r.1).isNone do return r
  let mut one : Option Expr := none
  for v in cx.scalars do
    let x := mkApp2 (.const ``BitVec.toNat []) (numeral 64) v
    if (r.1.find? (· == x)).isSome then
      if one.isSome then return r
      one := some x
  let some x := one | return r
  let rest := r.1.replace fun e => if e == x then some (lit 0) else none
  if rest.hasFVar || rest.hasLooseBVars then return r
  let empty : St := { pc := 0, regs := .nil, mem := #[], P := .const ``True [] }
  for n in [1, 2, 5, 11] do
    let at' := r.1.replace fun e => if e == x then some (lit n) else none
    unless litOf? (← reval empty at' (force := true)).1 == some n do return r
  let some h ← prove? st (eqNat r.1 x) | return r
  return chain u r.1 r.2 (x, some h)

/-- Parts of an address that are neither a block's start nor constant. -/
partial def loose (cx : Cx) (e : Expr) : List Expr :=
  if (litOf? e).isSome || cx.ptrs.contains e || e == cx.sp then [] else
  match isV "add" e with
  | some (a, b) => loose cx a ++ loose cx b
  | none => match isV "shl" e, isV "mul" e with
    | some (a, k), _ | _, some (a, k) => if (litOf? k).isSome then [a] else [e]
    | _, _ => [e]

/-- An input in `e` that has few values. Running once for each value keeps loops concrete. -/
partial def few (e : Expr) : M (Option Expr) := do
  if (litOf? e).isSome || (← read).index.contains e then return none
  if let some (n, _) := (← read).bounds[e]? then return if n ≤ (if (← read).eager then 8 else 66) then some e else none
  let a := e.getAppArgs
  match e.getAppFn.constName? with
  | some n =>
    let xs := if n.getPrefix == `RV2Lean.Contract.V then a else if n == ``HMod.hMod || n == ``HDiv.hDiv then #[a[4]!, a[5]!]
      else if n == ``Eq || n == ``Ne then a.extract 1 3 else if n == ``Not then a else #[]
    for x in xs do if let some r ← few x then return some r
    return none
  | none => return none

inductive Place where
  | known (block j : Nat) (proof : Expr) (fits : Expr)
  | split (e : Expr)


/-- An input with few values that the facts about `e` depend on, the one with the fewest first. -/
partial def governing (st : St) (e : Expr) : M (Option Expr) := do
  let cx ← read
  let facts := cx.facts ++ st.facts.map (·, default)
  for fs in [← direct facts (eqNat e e), ← relevant facts (eqNat e e)] do
    let mut best : Option (Nat × Expr) := none
    let mut seen : Std.HashSet Expr := {}
    let mut todo := fs.map (·.1)
    while !todo.isEmpty do
      let x := todo.back!
      todo := todo.pop
      if seen.contains x || x.hasLooseBVars then continue
      seen := seen.insert x
      if let some (n, _) := cx.bounds[x]? then
        if n ≤ 66 && !st.known.any (·.1 == x) && (best.map fun b => decide (n < b.1)).getD true then best := some (n, x)
      for a in x.getAppArgs do todo := todo.push a
    if let some (_, x) := best then return some x
  return none

/-- `m ≤ length of region k` under the path condition. -/
def regionFits (st : St) (k m : Nat) : M (Expr × St) := do
  let cx ← read
  let b := cx.blocks[k + 1]!
  for (k', m', d, f) in st.fits do
    if k' == k && m ≤ m' then
      return (mkAppN (.const ``Nat.le_trans []) #[lit m, lit m', b.len, leProof m m', st.lift d f], st)
  if let some h ← prove? st (leN (lit m) b.len) then
    -- find the most that can be shown now, so that a run over a region asks once
    let mut lo := m
    let mut hl := h
    let mut hi := m + 1
    while hi ≤ 4096 do
      match ← prove? st (leN (lit hi) b.len) with
      | some h => lo := hi; hl := h; hi := hi * 2
      | none => break
    while lo + 1 < hi && hi ≤ 4096 do
      let q := (lo + hi) / 2
      match ← prove? st (leN (lit q) b.len) with
      | some h => lo := q; hl := h
      | none => hi := q
    let st := {st with fits := st.fits.push (k, lo, st.facts.size, under st hl)}
    return (mkAppN (.const ``Nat.le_trans []) #[lit m, lit lo, b.len, leProof m lo, hl], st)
  let some h ← prove? st (leN (lit m) b.len) | throwError "region {k} may be shorter than {m} bytes at pc {st.pc}"
  -- a little more than asked, so that a run over a region needs few proofs
  return (h, {st with fits := st.fits.push (k, m, st.facts.size, under st h)})

def locate (st : St) (a : Expr) (n : Nat) : M (Place × St) := do
  let cx ← read
  if let some v := litOf? a then
    for h : i in [0:cx.blocks.size] do
      let b := cx.blocks[i]
      if let .data _ := b.kind then
        if let some z := b.size then
          if b.base ≤ v && v + n ≤ b.base + z then
            let j := v - b.base
            -- the kernel's own arithmetic, which it doesn't use on terms with variables such as `b`
            let at' := lem "at_data" #[b.expr, lit b.base, lit j, a, reflNat (lit b.base), reflNat a]
            return (.known i j at' (leProof (j + n) z), st)
    throwError "address {v} is outside the file's data at pc {st.pc}"
  let (root, c) := match isV "add" a with
    | some (b, ce) => match litOf? ce with
      | some c => (b, some c)
      | none => (a, none)
    | none => (a, none)
  let cE := lit (c.getD 0)
  if root == cx.sp then
    let N := cx.target.frame
    let j := (c.getD 0 + N) % two32
    unless j + n ≤ N + cx.above do throwError "stack access at offset {j} of {N + cx.above} at pc {st.pc}"
    modify fun s => {s with deep := max s.deep (N - j)}
    let fits := leProof (j + n) (N + cx.above)
    let pf := match c with
      | some _ => lem "at_stack" #[cx.sp, cE, lit N, lit j, lit n, lit cx.above, cx.memLen, cx.room, cx.top, cx.size,
          reflNat (lit j), reflTrue, leProof (N + 1) two32, fits]
      | none => lem "at_stack0" #[cx.sp, lit N, cx.room]
    return (.known 0 j pf fits, st)
  if let some k := cx.ptrs.findIdx? (· == root) then
    let j := c.getD 0
    let (fits, st) ← try regionFits st k (j + n) catch ex =>
      match ← governing st cx.blocks[k + 1]!.len with
      | some x => return (.split x, st)
      | none => throw ex
    let len := cx.blocks[k + 1]!.len
    let pf := match c with
      | some _ => lem "at_region" #[root, cE, lit n, len, cx.memLen, cx.roomR[k]!, cx.size, reflTrue, fits]
      | none => reflNat root
    return (.known (k + 1) j pf fits, st)
  match loose cx a with
  | e :: es =>
    -- the part with the smallest bound first
    let mut best := e
    let mut bb ← (do try pure (← ub e).1 catch _ => pure (2 ^ 64))
    for e in es do
      let b ← (do try pure (← ub e).1 catch _ => pure (2 ^ 64))
      if b < bb then best := e; bb := b
    return (.split best, st)
  | [] => throwError "address {a} not understood at pc {st.pc}"

/-- A read at an unknown place of a region that was not written: the address is `p + j` for a
plain number `j`, and the byte is `r.getD j 0`. -/
def readAnywhere (st : St) (a : Expr) : M (Option (Nat × Expr × Expr × Expr)) := do
  let cx ← read
  let (body, c) := match isV "add" a with
    | some (b, ce) => match litOf? ce with
      | some c => (b, c)
      | none => (a, 0)
    | none => (a, 0)
  let some (p, x) := isV "add" body | return none
  let some k := cx.ptrs.findIdx? (· == p) | return none
  unless cx.blocks[k + 1]!.byte 0 |>.appArg!.isAppOf ``List.getD do return none
  if let .node .. := st.mem[k + 1]! then return none
  let b := cx.blocks[k + 1]!
  let j := if c = 0 then x else if c < 2147483648 then addN x (lit c) else subN x (lit (two32 - c))
  let some fits ← prove? st (leN (addN j (lit 1)) b.len) | return none
  let some at' ← prove? {st with facts := st.facts} (eqNat a (addN p j)) | return none
  return some (k + 1, j, at', fits)

/-- Least `k ≤ cap` with a proof of `e < k`. -/
def leastBound (st : St) (e : Expr) (cap : Nat) : M (Option (Nat × Expr)) := do
  let ask (k : Nat) := prove? st (ltN e (lit k))
  let some h ← ask cap | return none
  let mut lo := 0
  let mut hi := cap
  let mut best := h
  while lo + 1 < hi do
    let m := (lo + hi) / 2
    match ← ask m with
    | some h => hi := m; best := h
    | none => lo := m
  return some (hi, best)

/-- Terms inside `e` with few values, for when `e` itself has many. -/
partial def smaller (e : Expr) : M (Array (Nat × Expr)) := do
  let mut out := #[]
  for a in e.getAppArgs do
    if (litOf? a).isSome || !((← inferType a) == nat) then continue
    if let some (n, _) ← (do try pure (some (← ub a)) catch _ => pure none) then
      if n ≤ 66 then out := out.push (n, a)
    out := out ++ (← smaller a)
  return out

/-- A term to split on and its range `lo ≤ e < lo + n`. -/
def interval (st : St) (e : Expr) : M (Option (Expr × Nat × Nat × Expr × Expr)) := do
  let cap := 1100
  if let some (n, h) ← leastBound st e cap then return some (e, 0, n, default, h)
  -- a high range, such as the last values before the wrap
  if let some (m, _) ← (do try pure (some (← ub e)) catch _ => pure none) then
    if let some h0 ← prove? st (leN (lit cap) e) then
      let mut lo := cap
      let mut hl := h0
      let mut hi := m
      while lo + 1 < hi do
        let q := (lo + hi) / 2
        match ← prove? st (leN (lit q) e) with
        | some h => lo := q; hl := h
        | none => hi := q
      let mut n := 1
      while n < cap do
        if let some h ← prove? st (ltN e (addN (lit lo) (lit n))) then return some (e, lo, n, hl, h)
        n := n * 2
  let small := (← smaller e).qsort (fun a b => a.1 < b.1)
  if let some (_, x) := small[0]? then
    if let some (n, h) ← leastBound st x 66 then return some (x, 0, n, default, h)
  return none

structure CondInfo where
  cond : Expr
  off : Nat
  yes : Expr
  no : Expr
  noPf : Expr → Expr
  decided : Option Bool
  proof : Expr := default

def condOf (st : St) (i : Machine.RiscV.Instr) : Option CondInfo :=
  let g (r : Machine.RiscV.Reg) := st.reg r.val
  let o (d : Int) := Machine.RiscV.unsigned d
  let eqv (a b : Expr) (d : Int) (neg : Bool) : CondInfo :=
    let e := eqNat a b
    let ne := mkApp3 (.const ``Ne [1]) nat a b
    let dec : Option (Bool × Expr) := match litOf? a, litOf? b with
      | some x, some y => if x = y then some (true, reflNat a) else some (false, lem "eq_f" #[a, b, reflFalse])
      | _, _ => if a == b then some (true, reflNat a) else
        -- two places in one block
        match isV "add" a, isV "add" b with
        | some (x, p), some (y, q) => match litOf? p, litOf? q with
          | some m, some n => if x == y && m ≠ n && m < two32 && n < two32 then
              some (false, lem "add_ne" #[x, p, q, lem "lt_lit" #[p, lit two32, reflTrue], lem "lt_lit" #[q, lit two32, reflTrue], reflFalse]) else none
          | _, _ => none
        | _, _ => none
    if neg then
      { cond := ne, off := o d, yes := ne, no := e, noPf := fun h => lem "not_ne" #[a, b, h]
        decided := dec.map (!·.1)
        proof := match dec with
          | some (true, h) => lem "nn" #[a, b, h]
          | some (false, h) => h
          | none => default }
    else { cond := e, off := o d, yes := e, no := notE e, noPf := id, decided := dec.map (·.1), proof := (dec.map (·.2)).getD default }
  let cmp (s : Bool) (a b : Expr) (d : Int) (neg : Bool) : CondInfo :=
    let c := mkApp2 (.const (if s then ``V.lts else ``V.ltu) []) a b
    let dec : Option (Bool × Expr) := match litOf? a, litOf? b with
      | some x, some y =>
        let r := if s then decide (V.lts x y) else decide (V.ltu x y)
        let l := (if s then "lts" else "ltu") ++ (if r then "_t" else "_f")
        some (r, lem l #[a, b, if r then reflTrue else reflFalse])
      | _, _ => none
    if neg then
      { cond := notE c, off := o d, yes := notE c, no := c
        noPf := fun h => mkApp2 (.const ``Classical.byContradiction []) c h
        decided := dec.map (!·.1)
        proof := match dec with
          | some (true, h) => lem "nnn" #[c, h]
          | some (false, h) => h
          | none => default }
    else { cond := c, off := o d, yes := c, no := notE c, noPf := id, decided := dec.map (·.1), proof := (dec.map (·.2)).getD default }
  match i with
  | .beq a b d => some (eqv (g a) (g b) d false)
  | .bne a b d => some (eqv (g a) (g b) d true)
  | .blt a b d => some (cmp true (g a) (g b) d false)
  | .bge a b d => some (cmp true (g a) (g b) d true)
  | .bltu a b d => some (cmp false (g a) (g b) d false)
  | .bgeu a b d => some (cmp false (g a) (g b) d true)
  | _ => none

def branchTy : Expr := pairT (.sort 0) nat
def loadTy : Expr := pairT nat (pairT nat (pairT nat (.forallE `a nat nat .default)))
def storeTy : Expr := pairT nat (pairT nat nat)

/-- Byte `j` of a block at the call. If the code writes to the data around it, the second run takes the byte as unknown: a counter
that goes up before it is set to 0 must not make the theorem depend on its start value. Otherwise the value in the file is used, and the
theorem may need it as a premise. -/
def atCall (b : Block) (j : Nat) : M Expr := do
  let cx ← read
  let .data d := b.kind | return b.byte j
  if cx.dry && cx.eager && (← get).dirty.contains d then
    return mkApp2 (.const ``byteAt []) (mkApp (.const ``Machine.RiscV.State.memory []) cx.s) (addN (lit b.base) (lit j))
  modify fun s => {s with fresh := s.fresh.insert d}
  return b.byte j

/-- The words of the memory cells of a load. -/
def cells (st : St) (o j n : Nat) : M (Array Expr) := do
  let b := (← read).blocks[o]!
  (Array.range 4).mapM fun k => do
    if k < n then
      match st.mem[o]!.get (j + k) with
      | some v => pure v
      | none =>
        atCall b (j + k)
    else pure (lit 0)

def addrOf (st : St) (a : Machine.RiscV.Reg) (d : Int) : M (Expr × Res) := do
  let x := st.reg a.val
  let y := lit (Machine.RiscV.unsigned d)
  return (v2 "add" x y, ← norm "add" x y)

/-- The single value that comparisons with constants on this path leave for `x`, as a guess. -/
def onlyValue (st : St) (x : Expr) : M (Option Nat) := do
  let mut lo := 0
  let mut hi := 1024
  if let some (n, _) := (← read).bounds[x]? then hi := min hi n
  let mut gone : Std.HashSet Nat := {}
  for f in st.facts do
    if let some (y, r) := compared f then
      if y == x then
        match r with
        | .lt n => hi := min hi n
        | .ge n => lo := max lo n
        | .ne n => gone := gone.insert n
        | .eq _ => pure ()
  let left := (List.range' lo (hi - lo)).filter fun n => !gone.contains n
  match left with
  | [n] => return some n
  | _ => return none

/-- The blocks lie where they did at the call. Said block by block: a comparison of the lists as a whole would compare their bytes. -/
def spansE (bs : Array Block) : Expr := Id.run do
  let first := bs.map fun b => {b with expr := b.orig}
  let mut pf := mkApp2 (.const ``Eq.refl [1]) (mkApp (.const ``List [0]) (pairT nat nat))
    (mkApp4 (.const ``List.map [0, 0]) (.const ``Obj []) (pairT nat nat) (.const ``Obj.span []) (.app (.const ``List.nil [0]) (.const ``Obj [])))
  for k' in [0:bs.size] do
    let k := bs.size - 1 - k'
    let b := bs[k]!
    let (as, as') := (listE (bs.extract (k + 1) bs.size), listE (first.extract (k + 1) bs.size))
    pf := if b.layers.isEmpty then mkAppN (.const ``spans_keep []) #[b.orig, as, as', pf]
      else mkAppN (.const ``spans_put []) #[b.orig, b.start, as, as', pf]
  return pf

/-- The function `f` with the recorded values of `t`. -/
def dressed (t : TN) (f : Expr) : Expr :=
  let ks := t.keys 0 1
  if ks.isEmpty then f else
  let j := Expr.bvar 0
  .lam `j nat (ks.foldr (init := f.beta #[j]) fun k e =>
    mkApp5 (.const ``ite [1]) nat (eqNat j (lit k)) (mkApp2 (.const ``instDecidableEqNat []) j (lit k)) (t.get k).get! e) .default

/-- The path arrived at the caller: state the leaf and hand it to the leaf tactic. -/
def finishPath (st : St) (absurd := false) : M Expr := do
  let cx ← read
  note fun _ => s!"end of a path at {st.pc}, facts {st.facts.size}, names {cx.names.size / 2}{if absurd then ", for a contradiction" else ""}"
  unless absurd do modify fun s => {s with paths := s.paths + 1}
  for r in saved do
    if absurd then break
    let want := mkApp2 (.const ``look []) cx.s (toExpr r)
    unless st.reg r.val == want do throwError "register x{r.val} is not restored: {st.reg r.val}"
  if cx.dry then return default
  let R := st.regs.expr
  let Mx := memE st
  let a := st.reg 10
  let b := st.reg 11
  let bv8 := mkApp (.const ``BitVec []) (numeral 8)
  let listT := mkApp (.const ``List [0]) bv8
  -- inputs that the path leaves only one value
  let mut pins : Array (Expr × Expr) := #[]
  for v in cx.scalars do
    let x := mkApp2 (.const ``BitVec.toNat []) (numeral 64) v
    if st.known.any fun (y, _) => y == x then continue
    if let some n ← onlyValue st x then
      if let some h ← prove? st (eqNat x (lit n)) then pins := pins.push (eqNat x (lit n), h)
  let changed := !cx.index.isEmpty
  -- how much of each region to spell out
  let mut terms := #[a, b] ++ st.facts ++ cx.names.map (·.1)
  for t in st.mem do for k in t.keys 0 1 do terms := terms.push (t.get k).get!
  let filled := (cx.blocks.extract 1 (cx.regions.size + 1)).filterMap fun b => if b.layers.isEmpty then none else some b.start
  let mut views : Array (Nat × Bool × Expr) := #[]
  for h : k in [0:cx.regions.size] do
    let r := cx.regions[k]
    let blk := cx.blocks[k + 1]!
    let mut m := st.mem[k + 1]!.top
    let mut loose := filled.any fun f => (f.find? fun e => e.isAppOfArity ``List.getD 4 && e.getArg! 1 == r).isSome
    if !blk.layers.isEmpty then
      views := views.push (0, false, leProof 0 0)
      continue
    for t in terms do
      let mut todo := [t]
      let mut seen : Std.HashSet Expr := {}
      while !todo.isEmpty do
        let e := todo.head!
        todo := todo.tail!
        if seen.contains e then continue
        seen := seen.insert e
        if e.isAppOfArity ``List.getD 4 && e.getArg! 1 == r then
          match litOf? (e.getArg! 2) with
          | some j => m := max m (j + 1)
          | none => loose := true
        else if let .app f x := e then todo := f :: x :: todo
    if loose && st.mem[k + 1]!.top == 0 then
      views := views.push (0, false, leProof 0 0)
      continue
    let whole (n : Nat) : M (Option Expr) := prove? st (eqNat blk.len (lit n))
    match ← whole (max m (blk.size.getD m)) with
    | some h => views := views.push (max m (blk.size.getD m), true, h)
    | none =>
      if m = 0 then views := views.push (0, false, leProof 0 0) else
      let (h, _) ← regionFits st k m
      views := views.push (m, false, h)
  let mkList (l : Array Expr) (tail : Expr) : Expr := l.foldr (fun x t => mkApp3 (.const ``List.cons [0]) bv8 x t) tail
  let nil := mkApp (.const ``List.nil [0]) bv8
  let mut firsts : Array Expr := #[]
  let mut firstPf : Array Expr := #[]
  let mut lasts : Array Expr := #[]
  let mut getds : Array Expr := #[]
  let mut drops : Array Expr := #[]
  let append (l t : Expr) := mkAppN (.const ``HAppend.hAppend [0, 0, 0]) #[listT, listT, listT,
    mkApp2 (.const ``instHAppendOfAppend [0]) listT (mkApp (.const ``List.instAppend [0]) bv8), l, t]
  let mut lists : Array (Expr × Expr) := #[]
  for h : k in [0:cx.regions.size] do
    let r := cx.regions[k]
    let blk := cx.blocks[k + 1]!
    let (m, all, _) := views[k]!
    let gs := (Array.range m).map fun j => (blk.byte j).appArg!
    getds := getds ++ gs
    let t := mkApp3 (.const ``List.drop [0]) bv8 (lit m) r
    let now := (Array.range m).map fun j =>
      match st.mem[k + 1]!.get j with
      | some v => mkApp2 (.const ``BitVec.ofNat []) (numeral 8) v
      | none => mkApp2 (.const ``BitVec.ofNat []) (numeral 8) (blk.byte j)
    let l0 := mkList gs nil
    let l1 := mkList now nil
    lists := lists.push (l0, l1)
    if all then
      firsts := firsts.push l0
      lasts := lasts.push l1
    else if m = 0 then
      firsts := firsts.push r
      lasts := lasts.push (if blk.layers.isEmpty then r else mkApp2 (.const ``mout []) blk.len (dressed st.mem[k + 1]! blk.start))
    else
      drops := drops.push t
      firsts := firsts.push (append l0 t)
      lasts := lasts.push (append l1 t)
    let pf := if all then lem "first_all" #[r, lit m, views[k]!.2.2]
      else if m = 0 then mkApp2 (.const ``Eq.refl [1]) listT r
      else mkAppN (.const ``first_cons []) #[r, lit m, views[k]!.2.2]
    firstPf := firstPf.push pf
  let lnil := mkApp (.const ``List.nil [0]) listT
  let lcons (x t : Expr) := mkApp3 (.const ``List.cons [0]) listT x t
  -- proofs that the regions before and after have the forms chosen
  let mut hl := mkApp2 (.const ``Eq.refl [1]) (mkApp (.const ``List [0]) listT) lnil
  let mut rest := lnil
  let mut restNow := lnil
  let mut rgEq := mkApp2 (.const ``Eq.refl [1]) (mkApp (.const ``List [0]) listT) lnil
  let mut restFirst := lnil
  for k' in [0:cx.regions.size] do
    let k := cx.regions.size - 1 - k'
    let r := cx.regions[k]!
    let (m, all, h) := views[k]!
    let l1 := lists[k]!.2
    let blk := cx.blocks[k + 1]!
    let refl := mkApp2 (.const ``Eq.refl [1]) listT l1
    if changed then
      let start := mkApp2 (.const ``startOf []) (listE cx.blocks) (lit (k + 1))
      let hs := mkApp2 (.const ``Eq.refl [1]) natFn start
      if !cx.blocks[k + 1]!.layers.isEmpty then
        let t := st.mem[k + 1]!
        if t.top != 0 then
          let two := pairT nat nat
          let ks := (t.keys 0 1).foldr (fun k l => mkApp3 (.const ``List.cons [0]) two (pairE nat nat (lit k) (t.get k).get!) l) (.app (.const ``List.nil [0]) two)
          let g := dressed t blk.start
          let mut kept := Expr.const ``True.intro []
          let mut tail := Expr.app (.const ``List.nil [0]) two
          for k in (t.keys 0 1).reverse do
            let v := (t.get k).get!
            let p := pairE nat nat (lit k) v
            kept := mkAppN (.const ``keeps_cons []) #[t.expr, lit k, v, tail, reflSome nat v, kept]
            tail := mkApp3 (.const ``List.cons [0]) two p tail
          hl := mkAppN (.const ``lastOn_dress []) #[listE cx.blocks, Mx, lit (k + 1), r, blk.start, g, rest, restNow, ks, hs, reflTrue, kept,
            mkApp2 (.const ``Eq.refl [1]) natFn g, hl]
        else hl := mkAppN (.const ``lastOn_fill []) #[listE cx.blocks, Mx, lit (k + 1), r, cx.blocks[k + 1]!.start, rest, restNow, hs,
          mkApp2 (.const ``Eq.refl [1]) (.const ``Tr []) (.const ``Tr.nil []), hl]
      else
        let last0 := mkApp2 (.const ``Eq.refl [1]) (mkApp (.const ``List [0]) listT) lnil
        let h1 := if all then lem "last_all" #[Mx, lit (k + 1), lit m, r, lnil, lnil, l1, h, refl, last0]
          else if m = 0 then mkAppN (.const ``last_same []) #[Mx, lit (k + 1), r, lnil, lnil, reflTrue, last0]
          else mkAppN (.const ``last_cons []) #[Mx, lit (k + 1), lit m, r, lnil, lnil, l1, h, reflTrue, refl, last0]
        hl := mkAppN (.const ``lastOn_old []) #[listE cx.blocks, Mx, lit (k + 1), r, lasts[k]!, rest, restNow, hs, h1, hl]
    else hl := if all then lem "last_all" #[Mx, lit (k + 1), lit m, r, rest, restNow, l1, h, refl, hl]
      else if m = 0 then mkAppN (.const ``last_same []) #[Mx, lit (k + 1), r, rest, restNow, reflTrue, hl]
      else mkAppN (.const ``last_cons []) #[Mx, lit (k + 1), lit m, r, rest, restNow, l1, h, reflTrue, refl, hl]
    rgEq := mkAppN (.const (nm "cons_congr") []) #[listT, r, firsts[k]!, rest, restFirst, firstPf[k]!, rgEq]
    rest := lcons r rest
    restNow := lcons lasts[k]! restNow
    restFirst := lcons firsts[k]! restFirst
  let sc := cx.input.getArg! 0
  let inOf (rg : Expr) := mkApp2 (.const ``CC2Lean.In.mk []) sc rg
  let bv64 := mkApp (.const ``BitVec []) (numeral 64)
  let res := match cx.target.face.returns with
    | none => mkApp2 (.const ``BitVec.ofNat []) (numeral 64) (lit 0)
    | some k => if k.bytes = 8 then mkApp2 (.const ``BitVec.ofNat []) (numeral 64) (addN a (mulN (lit two32) b))
        else mkApp2 (.const ``BitVec.ofNat []) (numeral 64) (modN a (lit (256 ^ k.bytes)))
  let _ := bv64
  let isTrue (x : Expr) := mkApp3 (.const ``Eq [1]) (.const ``Bool []) x (.const ``Bool.true [])
  let preOf (rg : Expr) := isTrue (mkApp2 (.const ``CC2Lean.Contract.pre []) cx.contract (inOf rg))
  let postOf (rg : Expr) := isTrue (mkApp3 (.const ``CC2Lean.Contract.post []) cx.contract (inOf rg)
    (mkApp2 (.const ``CC2Lean.Out.mk []) res restNow))
  -- the leaf as a closed statement over the inputs and the bytes named above
  let facts := cx.facts ++ (Array.range st.facts.size).map fun k => (st.facts[k]!, st.factProof k (.bvar 0))
  let lens := (Array.range cx.regions.size).filterMap fun k =>
    let (m, all, h) := views[k]!
    let len := cx.blocks[k + 1]!.len
    if all then some (eqNat len (lit m), h) else if m = 0 then none else
      some (eqNat (mkApp2 (.const ``List.length [0]) bv8 (mkApp3 (.const ``List.drop [0]) bv8 (lit m) cx.regions[k]!)) (subN len (lit m)),
        mkApp3 (.const ``List.length_drop [0]) bv8 (lit m) cx.regions[k]!)
  -- In the run by rounds, a premise of the contract that chooses between cases stands in the leaf only as the contract writes it. A
  -- second copy in the form of the run's facts would have to be matched with the names a second time.
  let cases (t : Expr) : Bool := (t.find? fun e => e.isAppOfArity ``ite 5 && e.getArg! 0 != nat).isSome
  let facts := if !cx.fold then facts else facts.filter fun (t, _) => !cases t
  let facts := facts ++ lens ++ pins
  let facts := if cx.eager then facts ++ facts.filterMap fun (t, h) => firstFact cx.firsts t h else facts
  let facts := facts ++ cx.names
  let facts := if cx.fold then facts.push (.const ``ByRounds [], .const ``True.intro []) else facts
  let abs := getds ++ drops
  -- Values get names, so that no step of the leaf evaluates them inside the contract.
  let mut vals : Array Expr := #[]
  let simple (e : Expr) : Bool := (litOf? e).isSome || e.isAppOf ``BitVec.toNat || e.isFVar
  if cx.target.face.returns.isSome && !absurd then
    if !simple a then vals := vals.push a
    if cx.target.face.returns == some .u64 || cx.target.face.returns == some .i64 then
      if !simple b && !vals.contains b then vals := vals.push b
  for (_, l1) in lists do
    if absurd then break
    let mut l := l1
    while l.isAppOfArity ``List.cons 3 do
      let v := (l.getArg! 1).appArg!
      if !simple v && !vals.contains v then vals := vals.push v
      l := l.getArg! 2
  let names := vals.mapIdx fun i _ => Expr.fvar ⟨.num `leafval i⟩
  let swap (e : Expr) : Expr := e.replace fun x => (vals.findIdx? (· == x)).map (names[·]!)
  let bare := postOf restFirst
  let post' := mkApp3 bare.getAppFn (bare.getArg! 0) (mkApp3 (bare.getArg! 1).getAppFn ((bare.getArg! 1).getArg! 0) ((bare.getArg! 1).getArg! 1)
    (swap ((bare.getArg! 1).getArg! 2))) (bare.getArg! 2)
  -- a path that the premises exclude has nothing to show but that
  let post' := if absurd then .const ``False [] else post'
  let stmt := (Array.range vals.size).foldr (init := post') fun i acc =>
    .forallE (.mkSimple s!"x{i}") nat ((Expr.forallE `hx (eqNat names[i]! vals[i]!) acc .default).abstract #[names[i]!]) .default
  let stmt := facts.foldr (fun (t, _) acc => .forallE `f t acc .default) stmt
  let stmt := Expr.forallE `hpre (preOf restFirst) stmt .default
  let mut stmt := stmt
  let mut n := abs.size
  let kinds := getds.map (fun _ => bv8) ++ drops.map (fun _ => listT)
  for k in [0:abs.size] do
    let i := abs.size - 1 - k
    let body := stmt.replace fun e => if e == abs[i]! then some (.fvar ⟨`leafvar⟩) else none
    stmt := .forallE (.mkSimple (if i < getds.size then s!"b{i}" else s!"t{i - getds.size}")) kinds[i]! (body.abstract #[.fvar ⟨`leafvar⟩]) .default
    n := n - 1
  -- the usual form of numerals, which the simplifier expects
  stmt := stmt.replace fun e => match e with
    | .lit (.natVal n) => some (numeral n)
    | _ => if e.isAppOfArity ``OfNat.ofNat 3 then some e else none
  let used := (← stmt |> collectFVarsOf)
  let type ← mkForallFVars used stmt
  let t0 ← IO.monoMsNow
  let m ← withLCtx {} {} (mkFreshExprMVar type)
  -- In the run by rounds a leaf that stays open must be an exception and leave no message: the first way then runs
  -- to its end. In the first way an open leaf is an error message of the leaf tactic, as it always was.
  let strict : MetaM (List MVarId × Lean.Elab.Term.State) :=
    (Lean.Elab.Term.withoutErrToSorry (Lean.Elab.Term.withSynthesize
      (Lean.Elab.Tactic.run m.mvarId! (Lean.Elab.Tactic.withoutRecover (Lean.Elab.Tactic.evalTactic cx.leaf))))).run {} {}
  let (left, _) ← (tryCatchRuntimeEx (if absurd || cx.fold then strict else Lean.Elab.runTactic m.mvarId! cx.leaf) fun ex => do
    throwError "leaf at end of path {(← get).paths} open:\n{ex.toMessageData}")
  unless left.isEmpty do throwError "leaf at end of path {(← get).paths} open:\n{type}"
  -- an error that the tactic has only reported must stop the first run too, so that the second one can start
  if cx.watch && (← cx.saw.get) && (← instantiateMVars m).hasSorry then throwError "leaf at end of path {(← get).paths} open"
  let thm ← tryCatchRuntimeEx (do aux type (← instantiateMVars m)) fun ex => throwError "check of a leaf: {ex.toMessageData}"
  modify fun s => {s with leafMs := s.leafMs + 0}
  let t1 ← IO.monoMsNow
  modify fun s => {s with leafMs := s.leafMs + (t1 - t0)}
  let listlist := mkApp (.const ``List [0]) listT
  let boolT := Expr.const ``Bool []
  -- cast the contract between the two forms of the regions
  let prePf := mkApp6 (.const ``Eq.trans [1]) boolT
    (preOf restFirst |>.getArg! 1) (preOf rest |>.getArg! 1) (.const ``Bool.true [])
    (mkApp6 (.const ``congrArg [1, 1]) listlist boolT restFirst rest
      (.lam `rg listlist (preOf (.bvar 0) |>.getArg! 1) .default)
      (mkApp4 (.const ``Eq.symm [1]) listlist rest restFirst rgEq)) cx.hpre
  let main := mkAppN thm (used ++ abs ++ #[prePf] ++ facts.map (·.2) ++ vals.flatMap fun v => #[v, reflNat v])
  if absurd then return mkApp4 (.const ``Goal.absurd []) cx.E st.P (symE st) (under st main)
  let postPf := mkApp6 (.const ``Eq.trans [1]) boolT
    (postOf rest |>.getArg! 1) (postOf restFirst |>.getArg! 1) (.const ``Bool.true [])
    (mkApp6 (.const ``congrArg [1, 1]) listlist boolT rest restFirst
      (.lam `rg listlist (postOf (.bvar 0) |>.getArg! 1) .default) rgEq) main
  -- registers and untouched data
  let regEq (r : Nat) := reflNat (st.reg r)
  let ks := [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
  let eqR (r : Nat) := eqNat (mkApp2 (.const ``reg []) R (lit r)) (mkApp2 (.const ``look []) cx.s (toExpr (Fin.ofNat 32 r)))
  let rec both : List Nat → Expr × Expr
    | [] => (.const ``True [], .const ``True.intro [])
    | [r] => (eqR r, regEq r)
    | r :: rs => let (t, h) := both rs; (andE (eqR r) t, mkApp4 (.const ``And.intro []) (eqR r) t (regEq r) h)
  let kept := lem "kept" #[R, cx.s, (both ks).2]
  let nr := cx.regions.size
  let trT := Expr.const ``Tr []
  let dataT := Expr.const ``Data []
  let mut clean := Expr.const ``True.intro []
  let mut cleanT := Expr.const ``True []
  let dataE (d : Data) := mkApp3 (.const ``Data.mk []) (mkApp3 (.const ``Seg.mk []) (lit d.seg.base) (lit d.seg.size) (lit d.seg.bits)) (toExpr d.loaded) (toExpr d.written)
  let _ := (dataT, dataE)
  for k' in [0:cx.target.data.length] do
    let k := cx.target.data.length - 1 - k'
    let d := cx.target.data[k]!
    let l := isTrue (toExpr d.written)
    let r := mkApp3 (.const ``Eq [1]) trT (st.mem[1 + nr + k]!.expr) (.const ``Tr.nil [])
    let h := if d.written then mkApp3 (.const ``Or.inl []) l r reflTrue
      else mkApp3 (.const ``Or.inr []) l r (mkApp2 (.const ``Eq.refl [1]) trT (.const ``Tr.nil []))
    unless d.written || st.mem[1 + nr + k]!.top == 0 do throwError "data block {k} is written but not declared"
    clean := mkApp4 (.const ``And.intro []) (orE l r) cleanT h clean
    cleanT := andE (orE l r) cleanT
  if changed then
    let l := listE cx.blocks
    let mut same := Expr.const ``True.intro []
    let mut ds := mkApp (.const ``List.nil [0]) dataT
    for k' in [0:cx.target.data.length] do
      let k := cx.target.data.length - 1 - k'
      let d := cx.target.data[k]!
      let at' := lit (1 + nr + k)
      same := if d.written then mkAppN (.const ``clean_yes []) #[l, Mx, cx.s, at', dataE d, ds, reflTrue, same]
        else mkAppN (.const ``clean_no []) #[l, Mx, cx.s, at', dataE d, ds, mkApp2 (.const ``Eq.refl [1]) trT (.const ``Tr.nil []),
          reflSome (.const ``Obj []) cx.blocks[1 + nr + k]!.expr, same]
      ds := mkApp3 (.const ``List.cons [0]) dataT (dataE d) ds
    return mkAppN (.const ``finishOn []) #[cx.T, cx.contract, cx.input, cx.ptrsE, cx.s, st.P, R, Mx, a, b, restNow, l, cx.entry,
      reflNat a, reflNat b, under st hl, under st kept, spansE cx.blocks, same, under st postPf]
  return mkAppN (.const ``finish []) #[cx.T, cx.contract, cx.input, cx.ptrsE, cx.s, st.P, R, Mx, a, b, restNow, cx.entry,
    reflNat a, reflNat b, under st hl, under st kept, clean, under st postPf]
where
  collectFVarsOf (e : Expr) : M (Array Expr) := do
    let s := (Lean.collectFVars {} e).fvarIds
    let lctx ← getLCtx
    let ds := s.filterMap lctx.find?
    return (ds.qsort fun a b => a.index < b.index).map (·.toExpr)

inductive Quick where
  | ask
  | open
  | no (fact : Nat)

/-- A test of an input against one constant after another. Asking `omega` each time would cost
more and more, so look for the same fact first and ask only when no value is left. -/
def ruledOut (st : St) (c : Expr) : M Quick := do
  if st.facts.size < 12 then return .ask
  let some (_, x, n) := c.app3? ``Eq | return .ask
  let some _ := litOf? n | return .ask
  let some (m, _) := (← read).bounds[x]? | return .ask
  let c' := notE c
  if let some k := st.facts.findIdx? (· == c') then return .no k
  let gone := st.facts.foldl (init := 0) fun k f => match f.not? with
    | some g => match g.app3? ``Eq with
      | some (_, y, _) => if y == x then k + 1 else k
      | none => k
    | none => k
  if gone + 1 ≥ m then return .ask
  if st.facts.any fun f => (f.find? (· == x)).isSome && f.not?.isNone then return .ask
  return .open

/-- Decide a condition that depends on one bit length only. It has one truth value for all lengths up to some `h`, or from
some `h` on, and the facts put the number on that side. The kernel checks the lengths one by one. -/
def byLength (st : St) (c : Expr) : M (Option (Bool × Expr)) := do
  let some L := c.find? fun e => e.isAppOfArity ``V.len 1 | return none
  let x := L.appArg!
  let at' (i : Expr) : Expr := c.replace fun e => if e == L then some i else none
  if (at' (lit 0)).hasFVar then return none
  let (n, hn) ← ub L
  if n > 65 then return none
  let mut vals : Array Bool := #[]
  for i in [0:n] do
    let p := at' (lit i)
    let d := mkApp2 (.const ``Decidable.decide []) p (← synthInstance (.app (.const ``Decidable []) p))
    let .ok v := Kernel.whnf (← getEnv) {} d | return none
    vals := vals.push (v.isConstOf ``Bool.true)
  let all (from? : Option Nat) (n : Nat) (yes : Bool) : M Expr := do
    let stmt ← withLocalDeclD `i nat fun i => do
      let p := at' i
      let p := if yes then p else notE p
      let p := match from? with
        | some h => .forallE `g (ltN (numeral h) i) p .default
        | none => p
      mkForallFVars #[i] (.forallE `h (ltN i (numeral n)) p .default)
    let inst ← synthInstance (.app (.const ``Decidable []) stmt)
    addTheorem stmt (mkApp3 (.const ``of_decide_eq_true []) stmt inst reflTrue) (now := true)
  for yes in [true, false] do
    let bad := (Array.range n).filter fun i => vals[i]! != yes
    let some b := bad[0]? | return some (yes, mkApp2 (← all none n yes) L hn)
    if 0 < b then
      let q := lit (2 ^ (b - 1))
      if let some h ← prove? st (ltN x q) then
        return some (yes, mkApp2 (← all none b yes) L (lem "len_le" #[x, lit (b - 1), q, h, reflNat q]))
    let t := bad.back!
    if t + 1 < n then
      let q := lit (2 ^ t)
      if let some h ← prove? st (leN q x) then
        return some (yes, mkApp3 (← all (some t) n yes) L hn (lem "len_gt" #[x, lit t, q, h, reflNat q]))
  return none

/-! ## Loops

A loop with an open count is unrolled, one path for each count, unless that may take more than `unrollLimit` iterations.
Then trial runs of one iteration suggest what an iteration does, and an induction proves it (`count_up`). A trial run is an
ordinary run that is thrown away. A wrong guess makes the proof fail.

A summary comes last: the run looks for one only at a branch inside of a loop that neither the facts nor an input with few
values decide. It then goes back to the state at the head of the loop, which it saved there. -/

/-- A loop with at most so many iterations is unrolled. -/
def unrollLimit : Nat := 64

initialize restartId : InternalExceptionId ← registerInternalExceptionId `rvLoopRestart
def restart (k : Nat) : Exception := .internal restartId (KVMap.empty.setNat `state k)
/-- The splits on inputs on one path multiply to more than this: about as many paths as fit in five minutes. -/
def fanLimit : Nat := 2000
def isTooWide : Exception → Bool
  | .internal id m => id == restartId && m.contains `wide
  | _ => false
def restartOf? : Exception → Option Nat
  | .internal id m => if id == restartId && m.contains `state then some (m.getNat `state 0) else none
  | _ => none

/-- The last of the next instructions that jumps back to `pc`, and the number of instructions up to it. A body that calls a
function or has more than a few branches has no summary. This is read off the code, before any trial run. -/
def loopAt (pc : Nat) : M (Option (Nat × Nat)) := do
  if let some r := (← get).loopsAt[pc]? then return r
  let r := go (← read).target.code
  modify fun s => {s with loopsAt := s.loopsAt.insert pc r}
  return r
where
  go (g : Seg) : Option (Nat × Nat) := Id.run do
    if pc < g.base || g.base + g.size ≤ pc then return none
    -- a short piece of the code, since each fetch shifts all of it
    let w : Seg := ⟨pc, min 256 (g.base + g.size - pc), g.bits >>> (8 * (pc - g.base)) % 2 ^ 2048⟩
    let mut a := pc
    let mut last : Option (Nat × Nat × Nat) := none
    let mut branches := 0
    for n in [1:65] do
      let some (k, i) := fetch w a | break
      match i with
      | .beq _ _ d | .bne _ _ d | .blt _ _ d | .bge _ _ d | .bltu _ _ d | .bgeu _ _ d =>
        branches := branches + 1
        if V.add a (Machine.RiscV.unsigned d) == pc then last := some (a, n, branches)
      | .jal rd d =>
        if rd.val != 0 then break
        if V.add a (Machine.RiscV.unsigned d) == pc then last := some (a, n, branches)
      | .jalr .. => break
      | _ => pure ()
      a := a + k
    let some (e, n, k) := last | return none
    return if k ≤ 4 then some (e, n) else none

/-- Save the state at the first arrival at the head of a loop, and forget the loops that the path has left. -/
def enter (st : St) : M (St × Option Nat) := do
  let cx ← read
  if cx.trial.isSome || cx.loop.isSome then return (st, none)
  let st := if st.heads.isEmpty then st else {st with heads := st.heads.filter fun (h, l, _) => h ≤ st.pc && st.pc ≤ l}
  let some (last, len) ← loopAt st.pc | return (st, none)
  cx.saw.set true
  if st.heads.any (·.1 == st.pc) then return (st, none)
  let k := (← get).snapNo
  let st := {st with heads := (st.pc, last, len, k) :: st.heads}
  modify fun s => {s with snapNo := k + 1, snaps := s.snaps.insert k (st, cx)}
  return (st, some k)

/-- The run over blocks with other start bytes. -/
def Cx.withBlocks (cx : Cx) (bs : Array Block) : M Cx := do
  let objT := Expr.const ``Obj []
  let l := listE bs
  let E := mkApp2 (.const ``Env.on []) cx.E0 l
  let ok ← if cx.dry then pure default else addTheorem (.app (.const ``Env.Ok []) E) (mkAppN (.const ``Env.Ok.on []) #[cx.E0, l, cx.ok0, spansE bs])
  return {cx with E, ok, blocks := bs.map fun b => {b with here := reflSome objT b.expr}}

/-- A proof, or in a trial run possibly none. -/
def must (st : St) (goal : Expr) : M Expr := do
  if let some h ← prove? st goal then return h
  if (← read).trial.any (·.lax) then return default
  throwError "not shown at pc {st.pc}: {goal}"

/-! ### Places that are not constants -/

/-- The parts of a sum of words, and the constant among them. -/
partial def addends (e : Expr) : List Expr × Nat :=
  match litOf? e, isV "add" e with
  | some n, _ => ([], n)
  | _, some (a, b) => let (x, m) := addends a; let (y, n) := addends b; (x ++ y, (m + n) % two32)
  | _, _ => ([e], 0)

/-- The parts of a sum of numbers. -/
partial def parts' (e : Expr) : List Expr × Nat :=
  if let some n := litOf? e then ([], n) else
  if e.isAppOfArity ``HAdd.hAdd 6 && e.getArg! 0 == nat then
    let (x, m) := parts' (e.getArg! 4)
    let (y, n) := parts' (e.getArg! 5)
    (x ++ y, m + n)
  else ([e], 0)

def sumE (ts : List Expr) (c : Nat) : Expr :=
  match ts with
  | [] => lit c
  | t :: ts => let s := ts.foldl addN t; if c = 0 then s else addN s (lit c)

/-- The number `a - b`, in short form if `b` is a part of `a`. -/
def lessE (a b : Expr) : Expr := Id.run do
  let (x, m) := parts' a
  let (y, n) := parts' b
  let mut x := x
  for t in y do
    unless x.contains t do return subN a b
    x := x.erase t
  return if n ≤ m then sumE x (m - n) else subN a b

/-- The block that an address belongs to by its form: number, address of the block, place in it. -/
def placeOf (cx : Cx) (x : Expr) : Option (Nat × Expr × Expr) := do
  let (ts, c) := addends x
  if let some p := ts.find? cx.ptrs.contains then
    let k ← cx.ptrs.findIdx? (· == p)
    let ts := ts.erase p
    return (k + 1, p, if c < 2147483648 then sumE ts c else subN (sumE ts 0) (lit (two32 - c)))
  if ts.contains cx.sp then
    let N := cx.target.frame
    return (0, subN cx.sp (lit N), sumE (ts.erase cx.sp) ((c + N) % two32))
  let o ← cx.blocks.findIdx? fun b => (b.kind matches .data _) && b.base ≤ c && c < b.base + b.size.getD 0
  let b := cx.blocks[o]!
  return (o, lit b.base, sumE ts (c - b.base))

/-! ### Constant tables at an index with many values

A load from constant data at an index with a small range is one path per value. Otherwise the value is `V.tab T n i`: the word of `n` bytes at
place `i` of the table `T`. The path condition gets the largest entry that the index can reach, so that this value can be the index of another table. -/

def hasTab (e : Expr) : Bool := (e.find? (·.isAppOfArity ``V.tab 3)).isSome

/-- Masks that only clear low bits, as quotients: `V.and (V.shr x k) (2 ^ 32 - 2 ^ m) = x / 2 ^ (k + m) * 2 ^ m`. Gives the new term and the equations used. -/
def openMasks (e : Expr) : M (Expr × Array (Expr × Expr)) := do
  let mut eqs : Array (Expr × Expr) := #[]
  let mut news : Array (Expr × Expr) := #[]
  let mut todo := #[e]
  while !todo.isEmpty do
    let t := todo.back!
    todo := todo.pop
    if let some (a, me) := isV "and" t then
      if let some mask := litOf? me then
        let r := two32 - mask
        if 1 < r && mask < two32 && r == 2 ^ r.log2 then
          let m := r.log2
          let (x, k) := match isV "shr" a with
            | some (x, ke) => match litOf? ke with
              | some k => (x, k % 32)
              | none => (a, 0)
            | none => (a, 0)
          if let some hx ← below x two32 then
            let shr := x != a || k != 0
            let q := 2 ^ (k + m)
            let new := mulN (divN x (lit q)) (lit r)
            let h := if shr then mkAppN (.const ``and_shr []) #[x, (isV "shr" a).get!.2, me, lit m, lit q, lit r, hx, reflTrue, reflNat (lit q), reflNat (lit r)]
              else mkAppN (.const ``and_high []) #[x, me, lit m, hx, reflTrue]
            eqs := eqs.push (eqNat t new, hinted (eqNat t new) h)
            news := news.push (t, new)
            continue
    for a in t.getAppArgs do todo := todo.push a
  return (e.replace fun t => (news.find? (·.1 == t)).map (·.2), eqs)

/-- A number that divides `e`, as a guess. 0 divides only 0. -/
partial def factorOf (e : Expr) : Nat :=
  if let some n := litOf? e then n else
  let a := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``V.add => Nat.gcd (factorOf a[0]!) (factorOf a[1]!)
  | some ``V.mul => factorOf a[0]! * factorOf a[1]!
  | some ``V.shl => match litOf? a[1]! with
    | some k => factorOf a[0]! * 2 ^ (k % 32)
    | none => 1
  | some ``HAdd.hAdd => if a.size == 6 then Nat.gcd (factorOf a[4]!) (factorOf a[5]!) else 1
  | some ``HMul.hMul => if a.size == 6 then factorOf a[4]! * factorOf a[5]! else 1
  | _ => 1

/-- The low `n` bytes of a number, by halves. -/
partial def bytesOfNum (x n : Nat) (out : ByteArray := .empty) : ByteArray :=
  if n ≤ 8 then (List.range n).foldl (fun o k => o.push (x >>> (8 * k)).toUInt8) out else
  let h := n / 2
  bytesOfNum (x >>> (8 * h)) (n - h) (bytesOfNum (x % 2 ^ (8 * h)) h out)

/-- `prove?` with equations that hold on every path. -/
def proveWith (st : St) (more : Array (Expr × Expr)) (goal : Expr) : M (Option Expr) :=
  withReader (fun cx => {cx with facts := cx.facts ++ more}) (prove? st goal)

/-- The table of `len` bytes from place `lo` of data block `o` on: the number, its bytes, and the proof that the block holds it. The number
is a definition, so that terms stay small. -/
def tableAt (o lo len : Nat) : M (Expr × ByteArray × Expr) := do
  let cx ← read
  if let some r := (← get).tabs[(o, lo, len)]? then return r
  let b := cx.blocks[o]!
  let .data d := b.kind | throwError "no table"
  let g := cx.target.data[d]!.seg
  let T := (g.bits >>> (8 * lo)) % 2 ^ (8 * len)
  let name ← mkAuxDeclName `table
  addDecl (.defnDecl { name, levelParams := [], type := nat, value := lit T, hints := .abbrev, safety := .safe })
  let TE := Expr.const name []
  let start := mkApp (.const ``Obj.start []) b.orig
  let type := mkAppN (.const ``Tab []) #[start, lit lo, lit len, TE]
  let seg := mkApp3 (.const ``Seg.mk []) (lit g.base) (lit g.size) (lit g.bits)
  let pf ← if cx.dry then pure default else addTheorem type (mkAppN (.const ``tab_of []) #[start, seg, lit lo, lit len, TE,
    mkApp2 (.const ``Eq.refl [1]) (.forallE `a nat nat .default) start, reflTrue])
  let r := (TE, bytesOfNum T len, pf)
  modify fun s => {s with tabs := s.tabs.insert (o, lo, len) r}
  return r

/-- The largest of the `N` entries of `n` bytes at distance `S` of a table, and a proof for each of them. The kernel keeps the numbers of a
check until its end, and each is as long as the table: so no check has more than 1024 entries. -/
def largestEntry (key : Nat × Nat × Nat) (n S N : Nat) : M (Nat × Expr) := do
  if let some r := (← get).tops[(key, n, S, N)]? then return r
  let (T, bytes, _) ← tableAt key.1 key.2.1 key.2.2
  let mut top := 0
  for e in [0:N] do
    let mut v := 0
    for k in [0:n] do v := v + (bytes.get! (e * S + k)).toNat * 256 ^ k
    top := max top v
  let mut pf := default
  unless (← read).dry do
    let bool := Expr.const ``Bool []
    let ok (e : Expr) : Expr := mkApp2 (.const ``Nat.ble []) (mkApp3 (.const ``Truth.rdP []) T (mulN e (lit S)) (lit n)) (lit top)
    let p := Expr.lam `e nat (ok (.bvar 0)) .default
    let Q := Expr.lam `e nat (mkApp3 (.const ``Eq [1]) bool (ok (.bvar 0)) (.const ``Bool.true [])) .default
    pf := mkApp (.const ``Truth.upto_zero []) Q
    let mut j := 0
    while j < N do
      let m := min 1024 (N - j)
      let one := mkApp2 (.const ``Truth.allB []) (lit m) (.lam `i nat (ok (addN (lit j) (.bvar 0))) .default)
      let h ← addTheorem (mkApp3 (.const ``Eq [1]) bool one (.const ``Bool.true [])) reflTrue
      pf := mkAppN (.const ``Truth.upto_more []) #[Q, lit j, lit m, pf, mkAppN (.const ``Truth.part_of []) #[p, lit j, lit m, h]]
      j := j + m
  let r := (top, pf)
  modify fun s => {s with tops := s.tops.insert (key, n, S, N) r}
  return r

/-- A load of `n` bytes at the address `x` from constant data. -/
structure TabLoad where
  block : Nat
  /-- place in the block, and the value -/
  j : Expr
  value : Expr
  /-- the address is this place; the load fits the block; the word there is the value -/
  at' : Expr
  fits : Expr
  word : Expr
  /-- a bound of the value -/
  top : Option (Expr × Expr)

def tabLoad (st : St) (x : Expr) (n : Nat) : M (Option TabLoad) := do
  let cx ← read
  if cx.trial.isSome then return none
  let (ts, c) := addends x
  if ts.isEmpty || ts.any fun t => cx.ptrs.contains t || t == cx.sp then return none
  let some o := cx.blocks.findIdx? fun b => (b.kind matches .data _) && b.base ≤ c && c < b.base + b.size.getD 0 | return none
  let b := cx.blocks[o]!
  let .data d := b.kind | return none
  unless cx.target.data[d]!.loaded && b.layers.isEmpty && st.mem[o]!.top == 0 do return none
  let lo := c - b.base
  let z := b.size.getD 0
  if z < lo + n then return none
  let (i, eqs) ← openMasks (sumE ts 0)
  let hint := eqs
  -- how far the index can go
  let cap := z - lo - n + 1
  let ask (k : Nat) := proveWith st hint (ltN i (lit k))
  let some h0 ← ask cap | return none
  let mut low := 0
  let mut m := cap
  let mut hm := h0
  while low + 1 < m do
    let k := (low + m) / 2
    match ← ask k with
    | some h => m := k; hm := h
    | none => low := k
  let len := m - 1 + n
  let j := addN i (lit lo)
  let some hx ← proveWith st hint (eqNat x (addN (lit b.base) j)) | return none
  let key := (o, lo, len)
  let (T, _, hT) ← tableAt key.1 key.2.1 key.2.2
  modify fun s => {s with fresh := s.fresh.insert d, tables := s.tables + 1}
  let v := mkApp3 (.const ``V.tab []) T (lit n) i
  let word := mkAppN (.const ``tab_word []) #[mkApp (.const ``Obj.start []) b.orig, lit lo, lit len, T, lit n, i, j, hT, reflTrue, reflNat j,
    mkAppN (.const ``tab_in []) #[i, lit n, lit m, lit len, hm, reflNat (lit len)]]
  let fits := mkAppN (.const ``tab_fits []) #[i, lit lo, lit n, lit m, lit z, hm, reflTrue]
  -- the entries are apart by a number that divides the index
  let mut S := factorOf i
  let mut hs := mkApp (.const ``Nat.mod_one []) i
  if S > 1 then
    match ← proveWith st hint (eqNat (modN i (lit S)) (lit 0)) with
    | some h => hs := h
    | none => S := 1
  if S == 0 then S := 1
  let N := (m - 1) / S + 1
  let (top, hB) ← largestEntry key n S N
  let top ← if top + 1 < 2 ^ (8 * n) then
      let hi := mkAppN (.const ``Nat.lt_of_lt_of_le []) #[i, lit m, mulN (lit N) (lit S), hm, leProof m (N * S)]
      pure (some (ltN v (lit (top + 1)), mkAppN (.const ``tab_le []) #[T, lit n, lit S, lit N, lit top, i, hi, hs, hB]))
    else pure none
  return some { block := o, j, value := v, at' := hx, fits, word, top }

/-- An access of `n` bytes at a place that depends on the index of a loop, or in a block that a loop has filled, or in the second run at any place that is not constant: the block,
the place in it, and proofs that the address is this place and that the block is long enough. -/
def unknownPlace (st : St) (x : Expr) (n : Nat) (isLoad : Bool) : M (Option (Nat × Expr × Expr × Expr)) := do
  let cx ← read
  if cx.trial.isNone && cx.index.isEmpty && !cx.eager then return none
  let some (o, base, j) := placeOf cx x | return none
  let b := cx.blocks[o]!
  unless cx.trial.isSome || !b.layers.isEmpty || cx.eager && (litOf? j).isNone && !(isLoad && b.kind matches .data _) || cx.index.any (x.containsFVar ·.fvarId!) do return none
  -- a store at a constant place is recorded there, on top of what a loop has filled
  if let some m := litOf? j then
    if cx.trial.isNone && !isLoad then
      if !cx.eager || (b.kind matches .region _) then return none
      let mut inside := false
      for l in b.layers do
        if let .fill off s i _ _ := l then
          if (← prove? st (orE (leN (lit (m + n)) off) (leN (addN off (if s == 1 then i else mulN (lit s) i)) j))).isNone then inside := true
      unless inside do return none
  -- the constant part of the place is the least that it can be
  if o == 0 then modify fun s => {s with deep := max s.deep (cx.target.frame - (parts' j).2)}
  return some (o, j, ← must st (eqNat x (addN base j)), ← must st (leN (addN j (lit n)) b.len))

/-- Constants around the bytes `j` to `j + n` between which no value is recorded. -/
def gap (st : St) (o : Nat) (j : Expr) (n : Nat) : M (Option (Nat × Nat × Expr)) := do
  let ks := ((st.mem[o]!.keys 0 1).toArray.qsort (· < ·)).toList
  let gaps := ((0 :: ks.map (· + 1)).zip (ks ++ [two32])).filter fun (a, b) => a + n ≤ b
  for (lo, hi) in gaps.reverse.take 8 do
    if let some h ← prove? st (andE (leN (lit lo) j) (leN (addN j (lit n)) (lit hi))) then return some (lo, hi, h)
  return if (← read).trial.any (·.lax) then some (0, two32, default) else none

def size (s : Nat) (i : Expr) : Expr := if s == 1 then i else mulN (lit s) i

/-- `x / s` and the remainder, if each part of the sum `x` is a multiple of `s`. -/
def divided (x : Expr) (s : Nat) : Option (Expr × Nat) := do
  let (ts, c) := parts' x
  let qs ← ts.mapM fun t => do
    let (a, k) ← (match isV "mul" t, isV "shl" t with
      | some (a, k), _ => (litOf? k).map fun k => (a, k)
      | _, some (a, k) => (litOf? k).map fun k => (a, 2 ^ k)
      | _, _ => if t.isAppOfArity ``HMul.hMul 6 then (litOf? (t.getArg! 4)).map fun k => (t.getArg! 5, k) else none)
    guard (k % s == 0)
    return if k == s then a else mulN (lit (k / s)) a
  return (sumE qs (c / s), c % s)

/-- Byte `j` of a block after the changes `ls`, and a proof under the path condition. -/
partial def startByte (st : St) (b : Block) (ls : List Layer) (j : Expr) : M (Expr × Expr) := do
  let f' := ({b with layers := ls.tail} : Block).start
  let lax := (← read).trial.any (·.lax)
  match ls with
  | [] =>
    if (litOf? j).isSome then
      let v ← atCall b (litOf? j).get!
      return (v, reflNat v)
    if let some v := b.first? j then return (v, reflNat v)
    if lax then return (mkApp2 (.const ``byteAt []) (mkApp (.const ``Machine.RiscV.State.memory []) (← read).s) j, default)
    throwError "a read at an unknown place {j} at pc {st.pc}"
  | .over j0 n x _ :: ls =>
    if let (some a, some m) := (litOf? j0, litOf? j) then
      if m < a || a + n ≤ m then
        let (v, k) ← startByte st b ls j
        let (p, q) := (ltN j j0, leN (addN j0 (lit n)) j)
        let h := if m < a then mkApp3 (.const ``Or.inl []) p q (leProof (m + 1) a) else mkApp3 (.const ``Or.inr []) p q (leProof (a + n) m)
        return (v, mkAppN (.const ``over_out []) #[j0, lit n, x, j, v, f', h, k])
      let (v, k) ← norm "byte" x (lit (m - a))
      return (v, mkAppN (.const ``over_in []) #[j0, lit n, x, j, lit (m - a), v, f', reflNat j, leProof (m - a + 1) n, k.getD (reflNat v)])
    if let some h ← prove? st (orE (ltN j j0) (leN (addN j0 (lit n)) j)) then
      let (v, k) ← startByte st b ls j
      return (v, mkAppN (.const ``over_out []) #[j0, lit n, x, j, v, f', h, k])
    for q in [0:n] do
      if let some h ← prove? st (eqNat j (addN j0 (lit q))) then
        let (v, k) ← norm "byte" x (lit q)
        return (v, mkAppN (.const ``over_in []) #[j0, lit n, x, j, lit q, v, f', h, leProof (q + 1) n, k.getD (reflNat v)])
    if lax then return (mkApp2 (.const ``byteAt []) (mkApp (.const ``Machine.RiscV.State.memory []) (← read).s) j, default)
    let bytes ← (Array.range n).mapM fun q => do
      let (v, k) ← norm "byte" x (lit q)
      return (v, k.getD (reflNat v))
    let rest ← try Except.ok <$> startByte st b ls j catch ex => pure (.error ex)
    let (c, hc) ← match rest with
      | .ok r => pure r
      | .error ex =>
        -- a place that may be the one of this byte, and is known only if it is not: the byte that ends a copied text
        unless n == 1 do throw ex
        let no := orE (ltN j j0) (leN (addN j0 (lit 1)) j)
        let (c, hc) ← startByte (fact st no) b ls j
        let hc := .lam `q no (hc.instantiate1 (mkApp4 (.const ``And.intro []) st.P no (.bvar 1) (.bvar 0))) .default
        return (mkAppN (.const ``V.sel []) #[j0, lit 1, j, bytes[0]!.1, c],
          mkAppN (.const ``over_sel1_else []) #[j0, x, j, bytes[0]!.1, c, f', bytes[0]!.2, hc])
    let place (q : Nat) : Expr := if q == 0 then j0 else match litOf? j0 with
      | some a => lit (a + q)
      | none => addN j0 (lit q)
    let v := (Array.range n).foldr (init := c) fun q v => mkAppN (.const ``V.sel []) #[place q, lit 1, j, bytes[q]!.1, v]
    return (v, mkAppN (.const (if n == 1 then ``over_sel1 else if n == 2 then ``over_sel2 else ``over_sel4) [])
      (#[j0, x, j] ++ bytes.map (·.1) ++ #[c, f'] ++ bytes.map (·.2) ++ #[hc]))
  | .fill off s i v _ :: ls =>
    let n := size s i
    if let some h ← prove? st (orE (ltN j off) (leN (addN off n) j)) then
      let (a, k) ← startByte st b ls j
      return (a, mkAppN (.const ``fill_out []) #[off, n, j, a, g s v, f', h, k])
    let q := lessE j off
    let hq ← must st (eqNat (subN j off) q)
    let (a, ha) ← if s == 1 then let a := (mkApp v q).headBeta; pure (a, reflNat a) else do
      let some (d, r) := divided q s | throwError "a read at {j} of values of {s} bytes, at pc {st.pc}"
      let h ← must st (eqNat q (addN (mulN (lit s) d) (lit r)))
      let x := (mkApp v d).headBeta
      let (a, k) ← norm "byte" x (lit r)
      pure (a, mkAppN (.const ``gen_at []) #[lit s, q, d, lit r, a, v, h, leProof (r + 1) s, k.getD (reflNat a)])
    if let some h ← prove? st (andE (leN off j) (ltN j (addN off n))) then
      return (a, mkAppN (.const ``fill_in []) #[off, n, j, q, a, g s v, f', h, hq, ha])
    let (c, hc) ← startByte st b ls j
    return (mkAppN (.const ``V.sel []) #[off, n, j, a, c], mkAppN (.const ``fill_sel []) #[off, n, j, q, a, c, g s v, f', hq, ha, hc])
where
  g (s : Nat) (v : Expr) : Expr := if s == 1 then v else mkApp2 (.const ``gen []) (lit s) v

/-- The bytes of a load at the place `j`, and a proof that the word is made of them. -/
def placeWord (st : St) (o : Nat) (j : Expr) (n : Nat) : M (Array Expr × Expr) := do
  let b := (← read).blocks[o]!
  let t := st.mem[o]!
  let mut vs := #[]
  let mut hs := #[]
  for k in [0:n] do
    let at' := match litOf? j with
      | some m => lit (m + k)
      | none => if k = 0 then j else addN j (lit k)
    if let some v := (litOf? at').bind t.get then
      vs := vs.push v
      hs := hs.push (reflNat v)
    else
      let (v, h) ← startByte st b b.layers at'
      let h ← if t.keys 0 1 |>.isEmpty then pure h else if (litOf? at').isSome then pure h else do
        match ← gap st o at' 1 with
        | some (lo, hi, g) => pure (mkAppN (.const ``cell_free []) #[t.expr, b.start, lit lo, lit hi, at', v, reflTrue, g, h])
        | none =>
          unless (← read).trial.any (·.lax) do throwError "a read at {j} may see a value at a known place, at pc {st.pc}"
          pure default
      vs := vs.push v
      hs := hs.push h
  let f := mkApp2 (.const ``cell []) t.expr b.start
  let pf := mkAppN (.const (if n == 1 then ``word_1 else if n == 2 then ``word_2 else ``word_4) []) (#[f, j] ++ vs ++ hs)
  while vs.size < 4 do vs := vs.push (lit 0)
  return (vs, pf)

/-! ### The state after `i` iterations -/

/-- Work at the head of the loop after `i` iterations. `k` gets the index, all other variables in the order of the
statement (the bound of the index, values that can be anything with their bounds, and what holds there) and the state.
With `known`, the stored values are those of the plan, otherwise unknown functions. -/
partial def Plan.inside {α} [Inhabited α] (p : Plan) (st0 : St) (known : Bool) (k : Expr → Array Expr → St → M α) : M α :=
  withLocalDeclD `i nat fun i => withLocalDeclD `hi (ltN i (lit two32)) fun hi =>
    withReader (fun cx => {cx with bounds := cx.bounds.insert i (two32, hi), facts := cx.facts.push (ltN i (lit two32), hi), index := cx.index.push i})
      (regs i 1 st0.regs #[hi])
where
  regs (i : Expr) (r : Nat) (R : TN) (vs : Array Expr) : M α := do
    if r == 32 then return ← invs i 0 R vs
    match p.grow[r]! with
    | some 0 => regs i (r + 1) R vs
    | some d =>
      let a := st0.reg r
      let (e, _) ← if d < 2147483648 then do
          let (x, _) ← if d = 1 then pure (i, none) else norm "mul" i (lit d)
          norm "add" a x
        else do
          let (x, _) ← if d + 1 = two32 then pure (i, none) else norm "mul" i (lit (two32 - d))
          norm "sub" a x
      regs i (r + 1) (R.put r e) vs
    | none =>
      withLocalDeclD (.mkSimple s!"t{r}") nat fun t => withLocalDeclD (.mkSimple s!"ht{r}") (ltN t (lit two32)) fun ht =>
        withReader (fun cx => {cx with bounds := cx.bounds.insert t (two32, ht)}) (regs i (r + 1) (R.put r t) (vs ++ #[t, ht]))
  invs (i : Expr) (n : Nat) (R : TN) (vs : Array Expr) : M α := do
    if n < p.invs.size then
      let ty := (mkApp p.invs[n]! i).headBeta
      withLocalDeclD `inv ty fun v => withReader (fun cx => {cx with
          facts := cx.facts.push (ty, v)
          bounds := match p.limit with
            | some (m, _) => if n + 1 == p.invs.size then cx.bounds.insert i (m + 1, mkApp3 (.const ``Nat.lt_succ_of_le []) i (lit m) v) else cx.bounds
            | none => cx.bounds }) (invs i (n + 1) R (vs.push v))
    else stores i 0 R vs (← read).blocks
  stores (i : Expr) (n : Nat) (R : TN) (vs : Array Expr) (bs : Array Block) : M α := do
    if n == bs.size then
      let cx' ← (← read).withBlocks bs
      withReader (fun _ => cx') (k i vs {st0 with regs := R, atHead := true, heads := []})
    else match p.stores[n]!, (if known then p.vals[n]! else none) with
      | some (off, s), some v => stores i (n + 1) R vs (bs.set! n (filled bs[n]! off s i v))
      | some (off, s), none =>
        withLocalDeclD (.mkSimple s!"g{n}") natFn fun g => stores i (n + 1) R (vs.push g) (bs.set! n (filled bs[n]! off s i g))
      | none, _ => stores i (n + 1) R vs bs
  filled (b : Block) (off : Expr) (s : Nat) (i v : Expr) : Block :=
    b.push (.fill off s i v (mkApp4 (.const ``fill []) off (size s i) (if s == 1 then v else mkApp2 (.const ``gen []) (lit s) v) b.start))

/-- `e` for the index `i` replaced by `n`. -/
def Layer.at' (l : Layer) (i n : Expr) : Layer :=
  match l with
  | .fill off s j v fn => if j == i then .fill off s n v (fn.replaceFVar i n) else l
  | _ => l
def Block.at' (b : Block) (i n : Expr) : Block := match b.layers with
  | l :: ls => let b := {b with layers := ls}; if (l.fn).containsFVar i.fvarId! then b.push (l.at' i n) else b.push l
  | [] => b
partial def TN.map (f : Expr → Expr) : TN → TN
  | .nil => .nil
  | .node l v r _ => .mk (l.map f) (v.map f) (r.map f)

/-- Registers and blocks after `n` iterations, as the statement gives them. `any` are the values of the registers that can hold anything. -/
def Plan.regsAt (p : Plan) (st : St) (i n : Expr) (any : Array Expr) : TN := Id.run do
  let mut R := st.regs.map (·.replaceFVar i n)
  let mut k := 0
  for r in [1:32] do
    if p.grow[r]!.isNone then
      R := R.put r any[k]!
      k := k + 1
  return R
def Plan.at0 (p : Plan) (st0 : St) (any : Array Expr) : M (TN × Array Block) :=
  p.inside st0 true fun i _ st => do
    return (p.regsAt st i (lit 0) any, (← read).blocks.map (·.at' i (lit 0)))

/-- Go to the registers `to`, which hold equal values. -/
def nameRegs (E : Expr) (st : St) (to : TN) : M (St × (Expr → Expr)) := do
  let mut st := st
  let mut ws : Array (Expr → Expr) := #[]
  for r in [1:32] do
    let v := st.reg r
    let some v' := to.get r | throwError "register"
    if v == v' then continue
    let h ← must st (eqNat v v')
    let st' := {st with regs := st.regs.put r v'}
    let args := #[E, st.P, lit st.pc, st.regs.expr, memE st, lit r, v', leProof (r + 1) 32, under st h]
    ws := ws.push fun k => mkAppN (.const ``Goal.name []) (args.push k)
    st := st'
  return (st, fun k => ws.foldr (fun w k => w k) k)

/-- The last store joins the filled part, if it is next to it. The wrapper goes back to the blocks before. -/
def foldBlocks (index : Expr) (st : St) (bs : Array Block) : M (Array Block × (Expr → Expr)) := do
  let cx ← read
  let mut out := bs
  let mut pfs : Array (Option Expr) := #[]
  for h : o in [0:bs.size] do
    let b := bs[o]
    let r ← (match b.layers with
      | .over j n x _ :: .fill off s i v fn :: ls => do
        unless n == s && i == index do return none
        let some ho ← prove? st (eqNat j (addN off (size s i))) | return none
        let vi := (mkApp v i).headBeta
        let some hv ← (if x == vi then pure (some (reflNat x)) else prove? st (eqNat x vi)) | return none
        let f0 := ({b with layers := ls} : Block).start
        let _ := fn
        let i' := addN i (lit 1)
        let g := if s == 1 then v else mkApp2 (.const ``gen []) (lit s) v
        let b' := ({b with layers := ls} : Block).push (.fill off s i' v (mkApp4 (.const ``fill []) off (size s i') g f0))
        let h := if s == 1 then mkAppN (.const ``fill_store []) #[off, j, i, x, v, f0, ho, hv]
          else mkAppN (.const ``fill_store_gen []) #[off, lit s, j, i, x, v, f0, ho, hv]
        return some (b', h)
      | _ => pure none : M (Option (Block × Expr)))
    match r with
    | some (b', h) => out := out.set! o b'; pfs := pfs.push (some h)
    | none => pfs := pfs.push none
  if pfs.all (·.isNone) then return (bs, id)
  let mut same := mkConst ``True.intro
  for k' in [0:bs.size] do
    let k := bs.size - 1 - k'
    let b := bs[k]!
    let (ls, ls') := (listE (bs.extract (k + 1) bs.size), listE (out.extract (k + 1) bs.size))
    same := match pfs[k]! with
      | some h => mkAppN (.const ``alike_new []) #[b.orig, b.start, out[k]!.start, ls, ls', h, same]
      | none => mkAppN (.const ``alike_keep []) #[b.expr, ls, ls', same]
  let args := #[cx.E0, st.P, listE bs, listE out, symE st, under st same]
  return (out, fun k => mkAppN (.const ``Goal.rebase []) (args.push k))

/-- The run has left the loop. If the conditions say `i + 1 = N` in all, this one equation takes the place of all that was known about the
index. The wrapper goes back to the longer path condition. -/
def leaveLoop (L : LoopIn) (E : Expr) (st : St) : M (St × Array (Expr × Expr) × (Expr → Expr)) := do
  let cx ← read
  unless cx.eager do return (st, cx.facts, id)
  let n0 := L.st.facts.size
  for v in L.plan.invs do
    let some (_, _, a, T) := (v.beta #[L.i]).app4? ``LE.le | continue
    if a != L.i then continue
    let (N, _) ← match litOf? T with
      | some n => pure (lit (n + 1), none)
      | none => norm "add" T (lit 1)
    let one := eqNat (addN L.i (lit 1)) N
    let some (goal, h) ← (do
      if let some h ← prove? st one then return some (one, h)
      let last := eqNat L.i T
      if let some h ← prove? st last then return some (last, h)
      return none : M (Option (Expr × Expr))) | continue
    let hyp : Expr := .bvar 0
    let mut st' := {L.st with pc := st.pc, regs := st.regs, mem := st.mem, atHead := false, heads := st.heads, fan := st.fan}
    let mut pf := projs (st.facts.size - n0) hyp
    let push (st' : St) (pf t h : Expr) : St × Expr :=
      ({st' with P := mkApp2 (.const ``And []) st'.P t, facts := st'.facts.push t}, mkApp4 (.const ``And.intro []) st'.P t pf h)
    for k in [n0:st.facts.size] do
      unless st.facts[k]!.containsFVar L.i.fvarId! do
        (st', pf) := push st' pf st.facts[k]! (st.factProof k hyp)
        st' := learn st'
    (st', pf) := push st' pf goal h
    let final := st'
    let facts := cx.facts.filter fun (t, _) => !t.containsFVar L.i.fvarId! || (t.app4? ``LE.le).any fun (_, _, _, m) => (litOf? m).isSome
    return (final, facts, fun k => mkAppN (.const ``Goal.weaken []) #[E, st.P, final.P, symE final, .lam `p st.P pf .default, k])
  return (st, cx.facts, id)

/-- The run is at the head again: the goal follows from the hypothesis of the induction. -/
def closeLoop (L : LoopIn) (st : St) : M Expr := do
  let cx ← read
  let next := addN L.i (lit 1)
  let (bs, w) ← foldBlocks L.i st cx.blocks
  let want := L.blocks.map (·.at' L.i next)
  for b in bs, b' in want do
    unless b.expr == b'.expr do throwError "a block is not as expected after an iteration: {b.expr}, not {b'.expr}"
  unless st.mem.map (·.expr) == L.st.mem.map (·.expr) do throwError "an iteration changes a value at a known place"
  -- `i ≤ T` and a condition that says `i ≠ T` give `i + 1 ≤ T`, without a word about what `T` is
  let mut steps : Array (Option Expr) := #[]
  for v in L.plan.invs, h in L.invs, k in [0:L.plan.invs.size] do
    if let some (m, from') := L.plan.limit then
      if k + 1 == L.plan.invs.size then
        let T := (L.plan.invs[from']!.beta #[L.i]).getArg! 3
        steps := steps.push (← match steps[from']! with
          | some s => pure (some (mkAppN (.const ``Nat.le_trans []) #[next, T, lit m, s, .app L.most (projs (st.facts.size - L.st.facts.size) (.bvar 0))]))
          | none => pure none)
        continue
    let some (_, _, a, T) := (v.beta #[L.i]).app4? ``LE.le | steps := steps.push none; continue
    if a != L.i || cx.dry then steps := steps.push none; continue
    let own := st.facts.extract L.st.facts.size st.facts.size
    let ne ← withLocalDeclD `p st.P fun p => do
      let mut fs := #[]
      for h : k in [0:own.size] do
        if own[k].containsFVar L.i.fvarId! then fs := fs.push (own[k], st.factProof (L.st.facts.size + k) p)
      let goal := notE (eqNat a T)
      let r ← linear fs goal (whole := true)
      return r.map (·.abstract #[p])
    steps := steps.push (ne.map fun ne => mkAppN (.const ``Nat.lt_of_le_of_ne []) #[a, T, h, ne])
  let wrap ← match (steps.zip L.plan.invs).findSome? fun (s, v) => s.map fun s => (s, v) with
    | some (s, v) =>
      let T := (v.beta #[L.i]).getArg! 3
      match ← below T two32 with
      | some h => pure (some (mkAppN (.const ``Nat.lt_of_le_of_lt []) #[next, T, lit two32, s, h]))
      | none => pure none
    | none => pure none
  let hw ← match wrap with
    | some h => pure h
    | none => must st (ltN next (lit two32))
  let any := (List.range 32).toArray.filterMap fun r => if L.plan.grow[r]!.isNone then some (st.reg r) else none
  let mut args := #[hw, hw]
  for x in any do args := args ++ #[x, ← small x]
  for v in L.plan.invs, s in steps do
    args := args.push (← match s with
      | some h => pure h
      | none => must st (mkApp v next).headBeta)
  let E := mkApp2 (.const ``Env.on []) cx.E0 (listE bs)
  let (_, names) ← nameRegs E st (L.plan.regsAt L.st L.i next any)
  if cx.dry then return default
  let before := projs (st.facts.size - L.st.facts.size) (.bvar 0)
  return w (names (.lam `p st.P (.app (mkAppN L.again args) before) .default))

/-! ### The plan -/

/-- One iteration in all ways. The states that arrive at the head again, and the number of ways out. -/
def oneTrip (run : St → M Expr) (st : St) (head last len : Nat) (lax : Bool) : M (Array (St × Array Block) × Nat) := do
  let cx ← read
  let fuel ← IO.mkRef (8 * len + 8)
  let back ← IO.mkRef #[]
  let out ← IO.mkRef 0
  let fetches ← IO.mkRef (← cx.fetches.get)
  withReader (fun cx => {cx with dry := true, loop := none, fetches, trial := some { head, last, lax, fuel, back, out } }) do
    discard <| run {st with atHead := true, heads := []}
  return (← back.get, ← out.get)

/-- What the condition `c` for another iteration suggests about the index `i`, as functions of the index: `d * i ≤ T`. -/
def boundsFrom (c i : Expr) (outer : Expr → Bool) : M (Array Expr) := do
  let (neg, f) := match c.not? with
    | some f => (true, f)
    | none => (false, c)
  let some (a, b, strict) := (match f.getAppFn.constName?, f.getAppArgs with
    | some ``Eq, #[_, a, b] => if neg then some (a, b, true) else none
    | some ``Ne, #[_, a, b] => if neg then none else some (a, b, true)
    | some ``V.ltu, #[a, b] | some ``V.lts, #[a, b] => some (a, b, !neg)
    | _, _ => none) | throwError "a condition that gives no bound: {c}"
  let (a, b) := if a.containsFVar i.fvarId! then (a, b) else (b, a)
  unless outer b do throwError "a condition that is not about the index alone: {c}"
  let at' (n : Nat) : M Expr := return (← reval { pc := 0, regs := .nil, mem := #[], P := .const ``True [] } (a.replaceFVar i (lit n)) (force := true)).1
  let (a0, a1, a2) := (← at' 0, ← at' 1, ← at' 2)
  let (some d, some d') := (litOf? (← norm "sub" a1 a0).1, litOf? (← norm "sub" a2 a1).1) | throwError "a condition that is not linear: {c}"
  unless d == d' && d != 0 && outer a0 do throwError "a condition that is not linear: {c}"
  let (T, d) ← if d < 2147483648 then pure ((← norm "sub" b a0).1, d) else pure ((← norm "sub" a0 b).1, two32 - d)
  let fn (T : Expr) : Expr := .lam `i nat (leN (size d (.bvar 0)) T) .default
  return if strict then #[fn T] else #[fn T, fn (addN T (lit 1))]

/-- A truth value that masks a word, as compilers write `x ? y : 0`. A condition on the masked word says nothing linear about `x`. -/
partial def flagIn (e : Expr) (masked := false) : Option Expr :=
  let a := e.getAppArgs
  match e.getAppFn.constName? with
  | some n =>
    if n == ``V.sltu || n == ``V.slt then (if masked then some e else none)
    else if n == ``V.and || n == ``V.or || n == ``V.mul then a.findSome? (flagIn · true)
    else if n.getPrefix == `RV2Lean.Contract.V || n == ``Eq || n == ``Ne || n == ``Not then a.findSome? (flagIn · masked)
    else none
  | none => none

/-- A condition that a byte of a region is not 0, where a fact names the first 0: the place is at most that. -/
def boundFromFirst (firsts : Array (Expr × Expr)) (c i : Expr) (outer : Expr → Bool) : Option Expr := do
  let e ← c.not? <|> (c.app3? ``Ne).map fun (_, a, b) => eqNat a b
  let (_, x, z) ← e.app3? ``Eq
  guard (litOf? z == some 0 && x.isAppOfArity ``BitVec.toNat 2 && x.appArg!.isAppOfArity ``List.getD 4)
  let j := x.appArg!.getArg! 2
  let (_, idx) ← firsts.find? (·.1 == x.appArg!.getArg! 1)
  guard (j.containsFVar i.fvarId! && outer j)
  return .lam `i nat ((leN j idx).abstract #[i]) .default

/-- A plan for the loop at whose head `st0` is, from trial runs. -/
def planLoop (run : St → M Expr) (st0 : St) (head last len : Nat) : M (Option Plan) := do
  let before ← get
  let r ← tryCatchRuntimeEx (do return Except.ok (← withReader (fun cx => {cx with dry := true}) act)) fun ex => return .error ex
  modify fun s => {before with trials := before.trials + 1, calls := s.calls, omegaMs := s.omegaMs, loopsAt := s.loopsAt, idle := r matches .ok none}
  match r with
  | .ok p => trace[RV2Lean.loop] "loop at {head}: {if p.isSome then "a plan" else "nothing to summarise"}"; return p
  | .error ex => trace[RV2Lean.loop] "loop at {head}: no plan: {ex.toMessageData}"; return none
where
  new (b b' : Block) : List Layer := b'.layers.take (b'.layers.length - b.layers.length)
  grows (st st' : St) (r : Nat) : M (Option Nat) := do
    if st.reg r == st'.reg r then return some 0
    try return litOf? (← norm "sub" (st'.reg r) (st.reg r)).1 catch _ => return none
  outer (vs : Array Expr) (e : Expr) : Bool := !e.hasAnyFVar fun f => vs.contains (.fvar f)
  -- an arrival at the head, against the plan
  compare (p : Plan) (i : Expr) (st1 st' : St) (bs : Array Block) : M (Array (Option Nat)) := do
    let cx ← read
    let mut grow := p.grow
    for r in [1:32] do
      if grow[r]!.isSome then
        let want := (st1.reg r).replaceFVar i (addN i (lit 1))
        unless st'.reg r == want do
          -- a register that holds the index itself: that it doesn't wrap is shown later
          let same := Expr.forallE `h (ltN (addN i (lit 1)) (lit two32)) (eqNat (st'.reg r) want) .default
          if (← prove? st' same).isNone then grow := grow.set! r none
    for h : k in [0:bs.size] do
      match p.stores[k]!, new cx.blocks[k]! bs[k] with
      | none, [] => pure ()
      | some (off, s), [.over j n _ _] =>
        unless n == s do throwError "stores of different size"
        if (← prove? st' (eqNat j (addN off (size s i)))).isNone then throwError "the stores are not next to each other: {j}, first {off}"
      | _, _ => throwError "the stores differ between iterations"
    return grow
  act : M (Option Plan) := do
    let cx ← read
    -- 1. what changes
    let (back, _) ← oneTrip run st0 head last len true
    let some (st1, bs1) := back[0]? | return none
    let mut grow : Array (Option Nat) := #[some 0]
    for r in [1:32] do grow := grow.push (← grows st0 st1 r)
    let mut stores := #[]
    for b in cx.blocks, b' in bs1 do
      match new b b' with
      | [] => stores := stores.push none
      | [.over j n _ _] => stores := stores.push (some (j, n))
      | _ => throwError "several stores to a block in one iteration"
    for (st2, _) in back.toList.drop 1 do
      for r in [1:32] do
        if (← grows st0 st2 r) != grow[r]! then grow := grow.set! r none
    let mut p : Plan := { grow, stores, vals := stores.map fun _ => none }
    -- 2. conditions
    let mut cands : Array Expr := #[]
    for round in [0:4] do
      let p1 := p
      let (some (next, cs)) ← p1.inside st0 false (fun i vs st => do
        let (back, out) ← oneTrip run st head last len true
        if out == 0 then return none
        let mut now := p1.grow
        let mut cs := #[]
        for (st', bs) in back do
          let g ← compare p1 i st st' bs
          now := (now.zip g).map fun (a, b) => if a == b then a else none
          for c in st'.facts.extract st0.facts.size st'.facts.size do
            unless c.containsFVar i.fvarId! do
              unless outer vs c do throwError "a condition on data: {c}"
              continue
            if let some b := boundFromFirst cx.firsts c i (outer vs) then
              unless cs.contains b do cs := cs.push b
              continue
            for b in ← boundsFrom c i (outer (vs.push i)) do unless cs.contains b do cs := cs.push b
        return some (now, cs)) | return none
      cands := cs
      if next == p.grow then break
      if round == 3 then throwError "no fixed growth of the registers"
      p := {p with grow := next}
    let mut invs := #[]
    let mut short := false
    let mut small := false
    for b in cands do
      let T := (b.beta #[lit 0]).getArg! 3
      if let some n := litOf? T then
        short := true
        if n ≤ unrollLimit then small := true
      else if !short then
        if (← prove? st0 (leN T (lit unrollLimit))).isSome then short := true
      if (← prove? st0 (b.beta #[lit 0])).isSome then invs := invs.push b
    -- 3. what holds at the head, and the stored values
    let check (p1 : Plan) (invs : Array Expr) : M (Array Expr × Array (Option Expr)) := p1.inside st0 false fun i vs st => do
      let (back, _) ← oneTrip run st head last len false
      let mut bad : Array Expr := #[]
      for (st', _) in back do
        for b in invs do
          if !bad.contains b then
            if (← prove? st' (b.beta #[addN i (lit 1)])).isNone then bad := bad.push b
      unless bad.isEmpty do return (bad, #[])
      let mut vals : Option (Array (Option Expr)) := none
      for (st', bs) in back do
        if (← prove? st' (ltN (addN i (lit 1)) (lit two32))).isNone then throwError "the index may wrap"
        unless (← compare p1 i st st' bs) == p1.grow do throwError "registers"
        for r in [1:32] do
          if p1.grow[r]!.isNone then unless outer vs (st'.reg r) do throwError "register {r} depends on its value before"
        let mut new' := #[]
        for h : k in [0:bs.size] do
          match new (← read).blocks[k]! bs[k] with
          | [.over _ _ x _] =>
            unless outer vs x do throwError "a stored value depends on earlier iterations: {x}"
            new' := new'.push (some (.lam `i nat (x.abstract #[i]) .default))
          | _ => new' := new'.push none
        if let some old := vals then unless old == new' do throwError "the stored values differ"
        vals := some new'
      let some found := vals | throwError "no way back"
      return (#[], found)
    for _ in [0:invs.size + 1] do
      let p1 := {p with invs, short, small}
      let (bad, vals) ← check p1 invs
      if bad.isEmpty then
        if cx.eager then for b in invs, k in [0:invs.size] do
          let (a, T) := ((b.beta #[lit 0]).getArg! 2, (b.beta #[lit 0]).getArg! 3)
          if a != lit 0 || (litOf? T).isSome then continue
          for m in [64, 256, 4096, 65536] do
            if (← prove? st0 (leN T (lit m))).isSome then
              let p2 := {p1 with vals, invs := invs.push (.lam `i nat (leN (.bvar 0) (lit m)) .default), limit := some (m, k)}
              -- a value read from several parts of a block looks simpler once the bound is known
              unless vals.any (·.any fun v => (v.find? (·.isAppOf ``V.sel)).isSome) do return some p2
              let (bad, vals') ← check p2 p2.invs
              return some (if bad.isEmpty then {p2 with vals := vals'} else p2)
        return some {p1 with vals}
      invs := invs.filter (!bad.contains ·)
    throwError "nothing holds at the head"

/-- In the second run: a plan for the loop at whose head the run has arrived, unless it is better unrolled. -/
def planHere (run : St → M Expr) (st : St) (k : Nat) : M Bool := do
  let some (head, last, len, _) := st.heads.find? (·.2.2.2 == k) | return false
  let n := (← get).asked.getD head 0
  if n ≥ 4 then return false
  match ← planLoop run st head last len with
  | none =>
    -- a loop that ends at once says nothing about the next arrival
    unless (← get).idle do modify fun s => {s with asked := s.asked.insert head (n + 1)}
    return false
  | some p =>
    if p.small then return false
    modify fun s => {s with plans := s.plans.insert k p}
    return true

/-- At an open branch: the number of the saved state at the head of its loop, if the loop has a plan and more than a few
iterations may follow. With `stuck` the run can't go on without a summary, so their number doesn't matter. Once a path has a summary, short loops get one too: what it filled has no constant places. -/
def loopDue (run : St → M Expr) (st : St) (stuck := false) : M (Option Nat) := do
  let cx ← read
  if cx.trial.isSome || cx.loop.isSome || cx.eager then return none
  let some (head, last, len, k) := st.heads.find? (fun (h, l, _) => h ≤ st.pc && st.pc ≤ l) | return none
  let n := (← get).asked.getD st.pc 0
  if n ≥ 4 then return none
  let some (st0, cx0) := (← get).snaps[k]? | return none
  note fun _ => s!"plan for the loop at {head}, asked at {st.pc}"
  let p? ← withReader (fun _ => cx0) (planLoop run st0 head last len)
  note fun _ => s!"plan {if p?.isSome then "found" else "none"}"
  if p?.isNone then modify fun s => {s with asked := s.asked.insert st.pc (n + 1)}
  let some p := p? | return none
  if p.short && !stuck && !cx.eager && cx0.index.isEmpty then
    modify fun s => {s with spared := s.spared + 1, asked := s.asked.insert st.pc (n + 1)}
    return none
  modify fun s => {s with plans := s.plans.insert k p}
  return some k

/-! ## Rounds

The run by rounds, see [`ContractFold`](ContractFold.lean). It joins branches that only skip a few computing instructions, gives names
at the heads of loops and reads constant tables at an index. It is a way of its own, and `tools/contract.py` takes it only after the
old way has failed or found no end in its time. Where it could help is a guess: a path meets, for the second time, an open branch that
only skips a few computing instructions, or the same open branch of a loop while a register holds a computed value. -/

/-- The old way, the old way up to the place where a run by rounds could help, or the run by rounds. -/
inductive Way where
  | old | ask | rounds
  deriving BEq

initialize foldId : InternalExceptionId ← registerInternalExceptionId `rvRounds
def isFold : Exception → Bool
  | .internal id _ => id == foldId
  | _ => false

/-- How many nested conditionals of the premises a leaf with the goal `False` could not decide. Each round decides one, so before as many
more rounds it is useless to ask again. A wrong number costs time, not a proof: the leaf is asked again later. -/
initialize roundsLeft : IO.Ref Nat ← IO.mkRef 0

/-- A proof that the premises and the facts of the path contradict each other, if the leaf finds one. -/
def excluded (st : St) : M (Option Expr) := do
  try return some (← finishPath st (absurd := true)) catch ex =>
    if (← IO.getEnv "RV2LEAN_NOTES") == some "2" then
      let m ← ex.toMessageData.toString
      note fun _ => s!"the leaf said: {(m.take 1500).replace "\n" " "}"
    return none

/-- A branch forward over at most eight instructions that only compute, to the place right behind them. -/
def diamondAt (st : St) (c : CondInfo) (w : Nat) : M Bool := do
  let next := V.add st.pc w
  let to := V.add st.pc c.off
  unless next < to && to ≤ next + 32 do return false
  let mut a := next
  let mut n := 0
  while a < to do
    let some (k, i, _, _) ← (do try pure (some (← fetchAt a)) catch _ => pure none) | return false
    match aluOf st a i with
    | some (_, .inr (op, _, y)) => if (op == "shl" || op == "shr" || op == "sra") && (litOf? y).isNone then return false
    | some _ => pure ()
    | none => return false
    a := a + k
    n := n + 1
  return a == to && n ≤ 8

/-- One value for a register that holds `a` where the branch was taken and `b` where it was not, with the proofs of
`a = m` and `b = m` under the two conditions. A carry out of a sum of three gets its quotient, anything else a conditional. -/
def joinedValue (st : St) (c : CondInfo) (a b : Expr) : M (Option (Expr × Expr × Expr)) := do
  let hyes : Expr := .proj ``And 1 (.bvar 0)
  let hno : Expr := .proj ``And 1 (.bvar 0)
  if let some (_, t, s) := c.yes.app3? ``Eq then
    if c.no == notE c.yes && isV "sltu" b == some (t, s) then
      if let some hc ← below a 2 then
        -- the summand `s` may be a sum itself
        let (ts, k) := addends t
        let (ss, l) := addends s
        let mut rest := some (ts.erase a)
        for y in ss do rest := rest.bind fun r => if r.contains y then some (r.erase y) else none
        if let (some (x :: xs), true) := (rest, k == l && ts.contains a) then
          let X := xs.foldl (v2 "add") x
          let t' := v2 "add" (v2 "add" X s) a
          let hT? ← if t' == t then pure (some (reflNat t)) else
            (do return (← prove? st (eqNat t t')).map (·.instantiate1 (.proj ``And 0 (.bvar 0))))
          let hX? ← below X two32
          let hs? ← below s two32
          if let (some hT, some hX, some hs) := (hT?, hX?, hs?) then
            let m := divN (addN (addN X s) a) (lit two32)
            return some (m, mkAppN (.const ``N.carry_same []) #[X, s, a, t, hX, hs, hc, hT, hyes],
              mkAppN (.const ``N.carry_other []) #[X, s, a, t, hX, hs, hc, hT, hno])
  let dec (q : Expr) : M (Option Expr) := do
    try return some (← synthInstance (.app (.const ``Decidable []) q)) catch _ => return none
  if c.no == notE c.yes then
    let some inst ← dec c.yes | return none
    return some (mkApp5 (.const ``ite [1]) nat c.yes inst a b, mkAppN (.const ``N.sel_pos []) #[c.yes, inst, a, b, hyes],
      mkAppN (.const ``N.sel_neg []) #[c.yes, inst, a, b, hno])
  if c.yes == notE c.no || c.yes.isAppOfArity ``Ne 3 then
    let some inst ← dec c.no | return none
    return some (mkApp5 (.const ``ite [1]) nat c.no inst b a, mkAppN (.const ``N.sel_neg []) #[c.no, inst, b, a, hyes],
      mkAppN (.const ``N.sel_pos []) #[c.no, inst, b, a, hno])
  return none

/-- A value that was computed, not read: at the head of a loop it gets a name. Addresses and words of input bytes stay. Two
operations make a computed value, or one operation on a value that has a name already. -/
def computed (cx : Cx) (v : Expr) : Bool := Id.run do
  if (litOf? v).isSome || v.isFVar || v.hasLooseBVars then return false
  if (v.find? fun e => cx.ptrs.contains e || e == cx.sp).isSome then return false
  -- the two words of an argument of 64 bits
  if (v.isAppOfArity ``HMod.hMod 6 || v.isAppOfArity ``HDiv.hDiv 6) && (v.getArg! 4).isAppOfArity ``BitVec.toNat 2 then return true
  let mut seen : Std.HashSet Expr := {}
  let mut todo := [v]
  let mut n := 0
  let mut onName := false
  while !todo.isEmpty do
    let e := todo.head!
    todo := todo.tail!
    if seen.contains e then continue
    seen := seen.insert e
    if e.isFVar && cx.bounds.contains e && cx.names.any (fun (t, _) => t.isAppOfArity ``Eq 3 && t.getArg! 1 == e) then onName := true
    let f := e.getAppFn
    let a := e.getAppArgs
    match f.constName? with
    | some c =>
      if c == ``V.cat || c == ``V.byte then n := n + 1 else
      if c.getPrefix == `RV2Lean.Contract.V then
        n := n + 1
        todo := a.toList ++ todo
      else if c == ``HDiv.hDiv || c == ``HMod.hMod || c == ``HAdd.hAdd || c == ``HMul.hMul || c == ``ite then
        n := n + 1
        todo := a.toList ++ todo
    | none => pure ()
    if n ≥ 2 then return true
  return n ≥ 1 && onName

mutual
/-- Follow all paths from `st`. The result proves `Goal E P σ`. -/
partial def explore (st : St) : M Expr := do
  let cx ← read
  let mut st := st
  let mut ws : Array (Expr × (Expr → Expr)) := #[]
  let mut last : Expr := default
  -- saved states of this part of the path, each with its place in `ws`
  let mut marks : Array (Nat × Nat) := #[]
  repeat
    let g := if cx.dry then default else goalE cx.E st
    if let some pf ← arrive st then
      last ← if cx.dry then pure pf else aux g pf
      break
    if cx.fold && !st.named && cx.trial.isNone && cx.loop.isNone then
      if let some pf ← nameAt st then
        last ← if cx.dry then pure pf else aux g pf
        break
    let (st1, mark) ← enter st
    if let some k := mark then
      if cx.eager then
        if ← planHere explore st1 k then
          let pf ← startLoop st1 k
          last ← if cx.dry then pure pf else aux g pf
          break
      else marks := marks.push (k, ws.size)
    st := {st1 with atHead := false, named := false}
    let next : Except Nat Next ← if marks.isEmpty then .ok <$> step st else
      try .ok <$> step st catch ex => match restartOf? ex with
        | some k => if marks.any (·.1 == k) then pure (.error k) else throw ex
        | none => throw ex
    match next with
    | .ok (.go st' w) =>
      unless cx.dry do ws := ws.push (g, w)
      st := st'
    | .ok (.done pf) => last ← (if cx.dry then pure pf else aux g pf); break
    | .error k =>
      -- back to the head of a loop that has a summary
      let some (_, n) := marks.find? (·.1 == k) | throwError "loop"
      let some (st0, _) := (← get).snaps[k]? | throwError "loop"
      ws := ws.extract 0 n
      let pf ← startLoop st0 k
      last ← if cx.dry then pure pf else aux (goalE cx.E st0) pf
      break
  let mut pf := last
  let mut n := 0
  for (g, w) in ws.reverse do
    pf := if cx.dry then pf else w pf
    n := n + 1
    if n % 48 = 0 then pf ← aux g pf
  if n % 48 ≥ 12 then if let some (g, _) := ws[0]? then pf ← aux g pf
  return pf

/-- What there is to do at a place besides the instruction: the end of an iteration, or of a loop. -/
partial def arrive (st : St) : M (Option Expr) := do
  let cx ← read
  if st.atHead then return none
  if let some t := cx.trial then
    if st.pc == t.head then t.back.modify (·.push (st, cx.blocks)); return some default
    if st.pc < t.head || t.last < st.pc then t.out.modify (· + 1); return some default
    if (← t.fuel.get) == 0 then throwError "a long iteration"
    t.fuel.modify (· - 1)
    return none
  let some L := cx.loop | return none
  if st.pc == L.head then return some (← closeLoop L st)
  if st.pc < L.head || L.last < st.pc then
    let (bs, w) ← foldBlocks L.i st cx.blocks
    let cx' ← cx.withBlocks bs
    let (st', facts, w') ← leaveLoop L cx'.E st
    return some (w (w' (← withReader (fun _ => {cx' with loop := none, facts}) (explore st'))))
  return none

/-- Prove the goal at the head of a loop by induction over the iterations. -/
partial def startLoop (st0 : St) (k : Nat) : M Expr := do
  let some p := (← get).plans[k]? | throwError "loop"
  let some (_, last) := (st0.heads.find? (·.2.2.2 == k)).map fun h => (h.1, h.2.1) | throwError "loop"
  let cx ← read
  modify fun s => {s with loops := s.loops + 1}
  let S ← p.inside st0 true fun i vs st => do
    mkLambdaFVars #[i] (← mkForallFVars vs (goalE (← read).E st))
  let most ← match p.limit with
    | some (m, k) => if cx.dry then pure default else pure (under st0 (← must st0 (leN ((p.invs[k]!.beta #[lit 0]).getArg! 3) (lit m))))
    | none => pure default
  let one ← p.inside st0 true fun i vs st => do
    let next := addN i (lit 1)
    withLocalDeclD `again (.forallE `h (ltN next (lit two32)) (mkApp S next).headBeta .default) fun again => do
      let L : LoopIn := { head := st0.pc, last, again, i, invs := vs.extract (vs.size - p.invs.size) vs.size, plan := p, st, blocks := (← read).blocks, most }
      let body ← withReader (fun cx => {cx with loop := some L}) (explore st)
      if cx.dry then return default
      mkLambdaFVars (#[i, again] ++ vs) body
  if cx.dry then return default
  -- iteration 0 is the state before the loop
  let zero := lit 0
  let any := (List.range 32).toArray.filterMap fun r => if p.grow[r]!.isNone then some (st0.reg r) else none
  let (regs0, blocks0) ← p.at0 st0 any
  let mut args := #[lem "lt_lit" #[zero, lit two32, reflTrue]]
  for x in any do args := args ++ #[x, ← small x]
  for v in p.invs do args := args.push (← must st0 (mkApp v zero).headBeta)
  let cx0 ← cx.withBlocks blocks0
  let inner := .lam `p st0.P (.app (mkAppN (mkApp2 (.const ``count_up []) S one) args) (.bvar 0)) .default
  let (_, names) ← nameRegs cx0.E st0 regs0
  let mut same := mkConst ``True.intro
  for k' in [0:cx.blocks.size] do
    let k := cx.blocks.size - 1 - k'
    let b := cx.blocks[k]!
    let (ls, ls') := (listE (cx.blocks.extract (k + 1) cx.blocks.size), listE (blocks0.extract (k + 1) cx.blocks.size))
    match p.stores[k]!, blocks0[k]!.layers.head? with
    | some _, some (.fill off s i v fn) =>
      let g := if s == 1 then v else mkApp2 (.const ``gen []) (lit s) v
      same := mkAppN (.const ``alike_new []) #[b.orig, b.start, fn, ls, ls',
        mkAppN (.const ``fill_none []) #[off, size s i, g, b.start, reflNat zero], same]
    | _, _ => same := mkAppN (.const ``alike_keep []) #[b.expr, ls, ls', same]
  return mkAppN (.const ``Goal.rebase []) #[cx.E0, st0.P, listE cx.blocks, listE blocks0, symE st0, under st0 same, names inner]

/-- At the head of a loop in the run by rounds: give each computed register a name. The rest of the path is explored
under the names. -/
partial def nameAt (st : St) : M (Option Expr) := do
  let cx ← read
  let some _ ← loopAt st.pc | return none
  -- the smaller values first: a later one is written with the names of the values inside it
  let rs := ((List.range 32).filter fun r => r ≥ 1 && computed cx (st.reg r)).toArray.qsort (fun a b =>
    let (x, y) := ((st.reg a).approxDepth, (st.reg b).approxDepth)
    x < y || (x == y && a < b)) |>.toList
  note fun _ => s!"head of a loop at {st.pc}: names for {rs.length} registers"
  return some (← go rs st #[])
where
  modOf (e : Expr) : Option (Expr × Nat) := do
    guard (e.isAppOfArity ``HMod.hMod 6)
    return (e.getArg! 4, ← litOf? (e.getArg! 5))
  /-- `v` with the names given so far in the place of their values, and a proof of the equation. -/
  written (given : Array (Expr × Expr × Expr × Expr)) (raw : Expr) : Expr × Option Expr := Id.run do
    let mut v := raw
    let mut pf : Option Expr := none
    for (_, u, x, hx) in given do
      if v == u || (v.find? (· == u)).isNone then continue
      let body := v.replace fun e => if e == u then some (.bvar 0) else none
      let v' := body.instantiate1 x
      let h := mkApp6 (.const ``congrArg [1, 1]) nat nat u x (.lam `y nat body .default) (symNat x u hx)
      pf := some (match pf with
        | none => h
        | some k => mkApp6 (.const ``Eq.trans [1]) nat raw v v' k h)
      v := v'
    -- the low bits of an XOR that has a name are computed apart where a test asks for them
    if let some (a, b) := isV "xor" v then
      if let (some (x, m), some (y, n)) := (modOf a, modOf b) then
        if m == n && m == 2 ^ m.log2 then
          for (_, u, z, hz) in given do
            if u == v2 "xor" x y then
              let v' := modN z (lit m)
              let h := mkApp6 (.const ``Eq.trans [1]) nat v (modN u (lit m)) v'
                (symNat (modN u (lit m)) v (mkAppN (.const ``N.xor_mod []) #[x, y, lit m, lit m.log2, reflNat (lit m)]))
                (mkApp6 (.const ``congrArg [1, 1]) nat nat u z (.lam `y nat (modN (.bvar 0) (lit m)) .default) (symNat z u hz))
              pf := some (match pf with
                | none => h
                | some k => mkApp6 (.const ``Eq.trans [1]) nat raw v v' k h)
              return (v', pf)
    return (v, pf)
  go (rs : List Nat) (st : St) (given : Array (Expr × Expr × Expr × Expr)) : M Expr := do
    let cx ← read
    match rs with
    | [] =>
      let ask := st.ask
      let st := {st with named := true, ask := 0}
      -- the premises may exclude another round
      if ask ≥ 2 && (cx.dry || ask ≥ (← get).askFrom) then
        if cx.dry then
          if ask ≥ 16 then return default
        else
          note fun _ => s!"ask the premises at the head {st.pc}"
          roundsLeft.set 0
          match ← excluded st with
          | some pf =>
            note fun _ => "excluded"
            modify fun s => {s with cut := s.cut + 1}
            return pf
          | none =>
            let left ← roundsLeft.get
            note fun _ => s!"not excluded, {left} conditionals left"
            -- one round early: the last case of a premise may be made of cases itself, and a round too late is an end that no rule can close
            modify fun s => {s with askFrom := ask + max 1 (left - 1)}
      explore st
    | r :: rs =>
      let v := st.reg r
      -- two registers with one value share its name
      if let some (_, u, x, hx) := given.find? (·.1 == v) then
        -- `hx` is about the value as it is written with names
        let same := match (written (given.filter (·.2.2.1 != x)) v).2 with
          | none => symNat x v hx
          | some h => mkApp6 (.const ``Eq.trans [1]) nat v u x h (symNat x u hx)
        let st' := {st with regs := st.regs.put r x}
        let k ← go rs st' given
        if cx.dry then return k
        return mkAppN (.const ``Goal.name []) #[cx.E, st.P, lit st.pc, st.regs.expr, memE st, lit r, x, leProof (r + 1) 32,
          under st same, k]
      let (u, eq?) := written given v
      modify fun s => {s with named := s.named + 1}
      withLocalDeclD (.mkSimple s!"n{(← get).named}") nat fun x => withLocalDeclD `hb (ltN x (lit two32)) fun hb =>
        withLocalDeclD `hx (eqNat x u) fun hx => do
          let st' := {st with regs := st.regs.put r x}
          let cx' := {cx with bounds := cx.bounds.insert x (two32, hb), names := cx.names ++ #[(ltN x (lit two32), hb), (eqNat x u, hx)]}
          let k ← withReader (fun _ => cx') (go rs st' (given.push (v, u, x, hx)))
          if cx.dry then return k
          let body ← mkLambdaFVars #[x, hb, hx] k
          return mkAppN (.const ``Goal.fresh []) #[cx.E, st.P, lit st.pc, st.regs.expr, memE st, lit r, u, leProof (r + 1) 32,
            under st (eq?.getD (reflNat v)), body]

/-- Join the two ways of a branch over a few computing instructions: run them, give each register that differs one value, and
go on once from the place where they meet. -/
partial def merge (st : St) (c : CondInfo) (w : Nat) (either : Expr → Expr → Expr) : M (Option Next) := do
  let cx ← read
  let to := V.add st.pc c.off
  let s1 := fact {st with pc := to} c.yes
  let mut s2 := fact {st with pc := V.add st.pc w} c.no
  let mut ws : Array (Expr → Expr) := #[]
  while s2.pc != to do
    match ← step s2 with
    | .go s w => ws := ws.push w; s2 := s
    | .done _ => return none
  let mut n1 : Array (Expr → Expr) := #[]
  let mut n2 : Array (Expr → Expr) := #[]
  let mut r1 := s1.regs
  let mut r2 := s2.regs
  for r in [1:32] do
    let a := st.reg r
    let b := s2.reg r
    if a == b then continue
    let some (m, h1, h2) ← joinedValue st c a b | return none
    let args1 := #[cx.E, s1.P, lit to, r1.expr, memE s1, lit r, m, leProof (r + 1) 32, under s1 h1]
    n1 := n1.push fun k => mkAppN (.const ``Goal.name []) (args1.push k)
    r1 := r1.put r m
    let args2 := #[cx.E, s2.P, lit to, r2.expr, memE s2, lit r, m, leProof (r + 1) 32, under s2 h2]
    n2 := n2.push fun k => mkAppN (.const ``Goal.name []) (args2.push k)
    r2 := r2.put r m
  let st' := {st with pc := to, regs := r1}
  let weak (s : St) (k : Expr) := mkAppN (.const ``Goal.weaken []) #[cx.E, s.P, st.P, symE st', .lam `p s.P (.proj ``And 0 (.bvar 0)) .default, k]
  modify fun s => {s with joined := s.joined + 1}
  return some (.go st' fun k =>
    either (n1.foldr (fun w k => w k) (weak s1 k)) (ws.foldr (fun w k => w k) (n2.foldr (fun w k => w k) (weak s2 k))))

partial def pick (st : St) (e : Expr) (other : M (Option Next) := return none) : M Next := do
  let cx ← read
  if cx.trial.isSome then throwError "one path for each value of {e} at pc {st.pc}"
  let some (e, lo, n, hlo, h) ← interval st e
    | do
      -- inside a loop, a summary doesn't need the value
      if let some k ← loopDue explore st (stuck := true) then throw (restart k)
      if let some r ← other then return r
      throwError "no small range for {e} at pc {st.pc}"
  let fan := st.fan * n
  if cx.watch && fan > fanLimit && n > 8 && (← cx.saw.get) then throw (.internal restartId (KVMap.empty.setNat `wide fan))
  let st := {st with fan}
  let v := if lo = 0 then .bvar 0 else addN (lit lo) (.bvar 0)
  let grow (j : Nat) (gj k pf : Expr) : Expr :=
    let sofar := mkApp2 (.const ``Below []) (lit j) (.lam `j nat (mkApp3 (.const ``Goal []) cx.E
      (mkApp2 (.const ``And []) st.P (eqNat e v)) (symE st)) .default)
    mkApp4 (.const ``And.intro []) sofar gj k pf
  let mut k := .const ``True.intro []
  for j in [0:n] do
    let c := eqNat e (lit (lo + j))
    let st' := learn (fact st c)
    let gj := goalE cx.E st'
    let pf ← match ← prove? st (notE c) with
      | some no =>
        let bad := .lam `q st'.P (.app (no.instantiate1 (.proj ``And 0 (.bvar 0))) (.proj ``And 1 (.bvar 0))) .default
        pure (mkApp4 (.const ``Goal.absurd []) cx.E st'.P (symE st') bad)
      | none =>
        -- a power of `e` has a value now, and the facts about it may exclude this path
        let power (f : Expr) := (f.find? fun x => x.isAppOfArity ``HPow.hPow 6 && x.getArg! 5 == e).isSome
        if cx.facts.any (power ·.1) || st.facts.any power then
          if let some no ← prove? st' (notE c) then
            let bad := .lam `q st'.P (.app no (.proj ``And 1 (.bvar 0))) .default
            k := grow j gj k (mkApp4 (.const ``Goal.absurd []) cx.E st'.P (symE st') bad)
            continue
        let (st', w0) ← tidy cx.E st'
        let (st'', w) ← refresh cx.E st'
        pure (w0 (w (← explore st'')))
    k := grow j gj k pf
  if lo = 0 then return .done (mkAppN (.const ``Goal.pick []) #[cx.E, st.P, symE st, e, lit n, under st h, k])
  return .done (mkAppN (.const ``Goal.pickFrom []) #[cx.E, st.P, symE st, e, lit lo, lit n, under st hlo, under st h, k])

partial def step (st : St) : M Next := do
  let cx ← read
  modify fun s => {s with steps := s.steps + 1}
  if (← get).steps > cx.maxSteps then
    let t ← get
    throwError "more than {cx.maxSteps} symbolic steps ({t.paths} paths done, {t.calls} calls to omega in {t.omegaMs} ms)"
  if (← IO.checkCanceled) then throwError "stopped"
  let (w, i, iE, hf) ← fetchAt st.pc
  let R := st.regs.expr
  let Mx := memE st
  let base := #[cx.E, st.P, lit st.pc, R, Mx, cx.ok, lit w, iE]
  let next := V.add st.pc w
  if let some (rd, r) := aluOf st st.pc i then
    if let .inr (op, _, y) := r then
      if (op == "shl" || op == "shr" || op == "sra") && (litOf? y).isNone then
        if let some e ← few y then return ← pick st e
    -- A signed comparison with an immediate is the comparison with the same word: the model states it over an integer.
    let term (op : String) (x y : Expr) : Expr := match i with
      | .slti _ _ imm => mkApp2 (.const ``V.slti []) x (toExpr imm)
      | _ => v2 op x y
    let (u, v, h) ← match r with
      | .inl n => pure (lit n, lit n, none)
      | .inr (op, x, y) =>
        let u := term op x y
        if rd == 0 then pure (u, u, none) else
        if op == "slti" then
          let hx ← small x
          let (v, h) := chain u (v2 "slt" x y) (some (lem "slti_slt" #[x, u.appArg!, y, hx, reflTrue])) (← norm "slt" x y)
          pure (u, v, h)
        else
          let (v, h) ← asInput st u (← norm op x y)
          pure (u, v, h)
    let ty := pairT nat nat
    let shape := match aluOf {st with regs := anyRegs} st.pc i with
      | some (_, .inr (op, x, y)) => term op x y
      | _ => u
    let ha ← reading st (fun g => mkApp3 (.const ``alu []) g (lit st.pc) iE) ty (pairE nat nat (lit rd) shape)
    let args := base ++ #[lit rd, u, v, hf, ha, under st (h.getD (reflNat u))]
    let st' := {st with pc := next, regs := if rd == 0 then st.regs else st.regs.put rd v}
    return .go st' fun k => mkAppN (.const ``Goal.alu []) (args.push k)
  if let some c := condOf st i then
    let shape := ((condOf {st with regs := anyRegs} i).map (·.cond)).getD c.cond
    let hb ← reading st (fun g => mkApp2 (.const ``branch? []) g iE) branchTy (pairE (.sort 0) nat shape (lit c.off))
    let args := base ++ #[c.cond, lit c.off, hf, hb]
    let one (yes : Bool) (h : Expr) : Next :=
      .go {st with pc := if yes then V.add st.pc c.off else next} fun k =>
        mkAppN (.const (if yes then ``Goal.taken else ``Goal.passed) []) (args ++ #[under st h, k])
    match c.decided with
    | some b => return one b c.proof
    | none =>
      -- how often this path has stood here without an answer, and the loop it is in
      let times := (st.opens.filter (· == st.pc)).length
      let inLoop := st.heads.find? fun (h, l, _) => h ≤ st.pc && st.pc ≤ l
      let dia ← if cx.noFold || cx.loop.isSome then pure false else diamondAt st c w
      -- A run by rounds could help from here on, before the facts are asked about terms that hold the rounds before: in a loop,
      -- at a branch that was open the last time while a register holds a computed value, or at a second joinable branch.
      if !cx.fold && !cx.noFold && cx.trial.isNone && cx.loop.isNone && inLoop.isSome then
        -- The first time at a branch, the run has looked for a loop summary: `asked` counts the searches that found none.
        let tried := (← get).asked.toList.any fun (pc, _) => inLoop.any fun (h, l, _) => h ≤ pc && pc ≤ l
        if (dia && st.dias ≥ 1) || (tried && times ≥ 1 && (List.range 32).any fun r => r ≥ 1 && computed cx (st.reg r)) then
          note fun _ => s!"rounds could help at {st.pc}"
          throw (.internal foldId {})
      let quick ← ruledOut st c.cond
      match quick with
      | .no k => return one false (st.factProof k (.bvar 0))
      | .open => pure ()
      | .ask =>
        if (c.cond.find? (·.isAppOf ``V.len)).isSome then
          if let some (b, h) ← byLength st c.cond then return one b h
          if let some e ← few c.cond then return ← pick st e
        if cx.eager then if let some e := flagIn c.cond then return ← pick st e
        if let some h ← prove? st c.cond then return one true h
        if let some h ← prove? st (notE c.cond) then return one false h
        if let some e ← few c.cond then return ← pick st e
      let ha := under st (.lam `h c.cond (.bvar 0) .default)
      let hn := under st (.lam `h (notE c.cond) (c.noPf (.bvar 0)) .default)
      if dia && cx.fold then
        if let some nx ← merge st c w fun k n =>
            mkAppN (.const ``Goal.either []) (base ++ #[c.cond, c.yes, c.no, lit c.off, hf, hb, ha, hn, k, n]) then
          return nx
      note fun _ => s!"open branch at {st.pc}, time {times + 1}, facts {st.facts.size}{if cx.trial.isSome then ", trial" else ""}"
      let st := if cx.noFold then st else {st with opens := st.pc :: st.opens, dias := if dia then st.dias + 1 else st.dias}
      if let some k ← loopDue explore st then throw (restart k)
      -- In the run by rounds the data may let a loop go on for ever. Only the premises can end it, and a leaf can ask
      -- them: from the second time on, the side that stays in the loop is first tried as a contradiction.
      let stays (pc : Nat) : Bool := cx.fold && cx.trial.isNone && cx.loop.isNone && times ≥ 1 && inLoop.any fun (h, l, _) => h ≤ pc && pc ≤ l
      -- The leaf is asked at the next head of the loop, where the values of this round have their names.
      let mark (s : St) : M St := do
        unless stays s.pc do return s
        if times ≥ 63 then throwError "a loop that depends on data goes on after {times} rounds at pc {st.pc}"
        return {s with ask := times + 1}
      let sy ← (do
        let s1 ← mark (learn (fact {st with pc := V.add st.pc c.off} c.yes))
        let (s1, t1) ← tidy cx.E s1
        let (s1', w1) ← refresh cx.E s1
        let k1 ← explore s1'
        let s2 ← mark (learn (fact {st with pc := next} c.no))
        let (s2, t2) ← tidy cx.E s2
        let (s2', w2) ← refresh cx.E s2
        let k2 ← explore s2'
        pure (t1 (w1 k1), t2 (w2 k2)))
      return .done (mkAppN (.const ``Goal.either []) (base ++ #[c.cond, c.yes, c.no, lit c.off, hf, hb, ha, hn, sy.1, sy.2]))
  match i with
  | .jal rd d =>
    let t := V.add st.pc (Machine.RiscV.unsigned d)
    return jumpTo st base hf rd.val t (lit t) none w
  | .jalr rd a d =>
    let (u, (x, h)) ← addrOf st a d
    let raw := v2 "and" u (lit 4294967294)
    if let some n := litOf? x then
      return jumpTo st base hf rd.val (V.and n 4294967294) raw (h.map fun h => lem "two" #[.const ``V.and [], u, lit 4294967294, x, lit 4294967294, h, reflNat (lit 4294967294)]) w
    if x == cx.back && rd.val == 0 && Machine.RiscV.unsigned d == 0 then
      let ty := pairT nat nat
      let hj := reflSome ty (pairE nat nat (lit 0) raw)
      let pf ← finishPath st
      let hu := lem "ret" #[cx.back, ← small cx.back, cx.backEven]
      return .done (mkAppN (.const ``Goal.jump []) (base ++ #[lit 0, raw, cx.back, hf, hj, under st hu, pf]))
    match loose cx x with
    | e :: _ => pick st e
    | [] => throwError "jump to {x} at pc {st.pc}"
  | .fence a b c =>
    return .go {st with pc := next} fun k =>
      mkAppN (.const ``Goal.fence []) #[cx.E, st.P, lit st.pc, R, Mx, cx.ok, lit w, toExpr a, toExpr b, toExpr c, hf, k]
  | _ =>
  let mem? : Option (Bool × Machine.RiscV.Reg × Machine.RiscV.Reg × Int × Nat × String) := match i with
    | .lb rd a d => some (true, rd, a, d, 1, "sx8")
    | .lh rd a d => some (true, rd, a, d, 2, "sx16")
    | .lw rd a d => some (true, rd, a, d, 4, "")
    | .lbu rd a d => some (true, rd, a, d, 1, "")
    | .lhu rd a d => some (true, rd, a, d, 2, "")
    | .sb a x d => some (false, x, a, d, 1, "")
    | .sh a x d => some (false, x, a, d, 2, "")
    | .sw a x d => some (false, x, a, d, 4, "")
    | _ => none
  let some (isLoad, rd, a, d, n, ext) := mem? | throwError "trap instruction at pc {st.pc}"
  let (raw, (x, hx)) ← addrOf st a d
  let rawG := v2 "add" (.app (.bvar 0) (lit a.val)) (lit (Machine.RiscV.unsigned d))
  if let some (o, j, at', fits) ← unknownPlace st x n isLoad then
    let b := cx.blocks[o]!
    let goalAddr := match hx with
      | none => at'
      | some h => mkApp6 (.const ``Eq.trans [1]) nat raw x (addN (mkApp (.const ``Obj.base []) b.expr) j) h at'
    if isLoad then
      let (c, hc) ← placeWord st o j n
      let u := cat4 c[0]! c[1]! c[2]! c[3]!
      let (v0, h0) ← normCat c[0]! c[1]! c[2]! c[3]!
      let (extE, u', r) ← if ext == "" then pure (.lam `x nat (.bvar 0) .default, u, (v0, h0)) else do
        let f := Expr.const (vn ext) []
        let r ← normExt ext v0
        pure (f, .app f u, chain (.app f u) (.app f v0) (h0.map fun h => lem "one" #[f, u, v0, h]) r)
      let (v, h) ← asInput st u' (chain u' r.1 r.2 (← reval st r.1))
      let fT := Expr.forallE `a nat nat .default
      let hl ← reading st (fun g => mkApp2 (.const ``load? []) g iE) loadTy (pairE nat (pairT nat (pairT nat fT)) (lit rd.val)
        (pairE nat (pairT nat fT) rawG (pairE nat fT (lit n) extE)))
      let args := base ++ #[lit rd.val, raw, lit n, u, v, extE, lit o, b.expr, j, hf, hl, b.here,
        under st goalAddr, under st fits, under st hc, under st (h.getD (reflNat v))]
      return .go {st with pc := next, regs := if rd.val == 0 then st.regs else st.regs.put rd.val v} fun k =>
        mkAppN (.const ``Goal.loadAt []) (args.push k)
    else
      if let .data k := b.kind then modify fun s => {s with dirty := s.dirty.insert k}
      let y := st.reg rd.val
      let some (lo, hi, hj) ← gap st o j n | throwError "a store at {x} at pc {st.pc} may change a value at a known place"
      let hs' ← reading st (fun g => mkApp2 (.const ``store? []) g iE) storeTy (pairE nat (pairT nat nat) rawG (pairE nat nat (lit n) (.app (.bvar 0) (lit rd.val))))
      let args := #[cx.E0, listE cx.blocks, st.P, lit st.pc, R, Mx, cx.ok, lit w, iE, raw, lit n, y, lit o, b.orig, b.start, j, lit lo, lit hi, hf, hs', b.here,
        under st goalAddr, under st fits, reflTrue, under st hj]
      let cx' ← cx.withBlocks (cx.blocks.set! o (b.push (.over j n y (mkAppN (.const ``over []) #[j, lit n, y, b.start]))))
      let k ← withReader (fun _ => cx') (explore {st with pc := next})
      return .done (mkAppN (.const ``Goal.storeOn []) (args.push k))
  -- constant data at an index with many values
  let table : M (Option Next) := do
    unless isLoad do return none
    let some t ← tabLoad st x n | return none
    let b := cx.blocks[t.block]!
    let goalAddr := match hx with
      | none => t.at'
      | some h => mkApp6 (.const ``Eq.trans [1]) nat raw x (addN (mkApp (.const ``Obj.base []) b.expr) t.j) h t.at'
    let (extE, u', r) ← if ext == "" then pure (.lam `x nat (.bvar 0) .default, t.value, (t.value, none)) else do
      let f := Expr.const (vn ext) []
      pure (f, .app f t.value, ← normExt ext t.value)
    let (v, h) ← asInput st u' (chain u' r.1 r.2 (← reval st r.1))
    let fT := Expr.forallE `a nat nat .default
    let hl ← reading st (fun g => mkApp2 (.const ``load? []) g iE) loadTy (pairE nat (pairT nat (pairT nat fT)) (lit rd.val)
      (pairE nat (pairT nat fT) rawG (pairE nat fT (lit n) extE)))
    let args := base ++ #[lit rd.val, raw, lit n, t.value, v, extE, lit t.block, b.expr, t.j, hf, hl, b.here,
      under st goalAddr, under st t.fits, under st t.word, under st (h.getD (reflNat v))]
    let st' := {st with pc := next, regs := if rd.val == 0 then st.regs else st.regs.put rd.val v}
    match t.top with
    | none => return some (.go st' fun k => mkAppN (.const ``Goal.loadAt []) (args.push k))
    | some (c, hc) =>
      let st'' := fact st' c
      let both := mkApp4 (.const ``And.intro []) st.P c (.bvar 0) hc
      return some (.go st'' fun k => mkAppN (.const ``Goal.loadAt []) (args.push
        (mkAppN (.const ``Goal.weaken []) #[cx.E, st.P, st''.P, symE st', under st both, k])))
  -- in the run by rounds one value, not one path for each index: a path is dear there
  if hasTab x || cx.fold then if let some r ← table then return r
  let (pl, st) ← locate st x n
  match pl with
  | .split e =>
    if isLoad && n == 1 then
      if let some (o, j, at', fits) ← readAnywhere st x then
        let b := cx.blocks[o]!
        let goalAddr := match hx with
          | none => at'
          | some h => mkApp6 (.const ``Eq.trans [1]) nat raw x (addN (mkApp (.const ``Obj.base []) b.expr) j) h at'
        let g := (b.byte 0).appArg!
        let c := .app (b.byte 0).appFn! (mkAppN g.getAppFn (g.getAppArgs.set! 2 j))
        let u := cat4 c (lit 0) (lit 0) (lit 0)
        let (v0, h0) ← normCat c (lit 0) (lit 0) (lit 0)
        let (extE, u', r) ← if ext == "" then pure (.lam `x nat (.bvar 0) .default, u, (v0, h0)) else do
          let f := Expr.const (vn ext) []
          let r ← normExt ext v0
          pure (f, .app f u, chain (.app f u) (.app f v0) (h0.map fun h => lem "one" #[f, u, v0, h]) r)
        let (v, h) ← asInput st u' (chain u' r.1 r.2 (← reval st r.1))
        let fT := Expr.forallE `a nat nat .default
        let hl ← reading st (fun g => mkApp2 (.const ``load? []) g iE) loadTy (pairE nat (pairT nat (pairT nat fT)) (lit rd.val)
          (pairE nat (pairT nat fT) rawG (pairE nat fT (lit n) extE)))
        let args := base ++ #[lit rd.val, raw, lit n, u, v, extE, lit o, b.expr, j, hf, hl, b.here,
          under st goalAddr, under st fits, reflNat u, under st (h.getD (reflNat v))]
        return .go {st with pc := next, regs := if rd.val == 0 then st.regs else st.regs.put rd.val v} fun k =>
          mkAppN (.const ``Goal.load []) (args.push k)
    pick st e table
  | .known o j pf fits =>
    let b := cx.blocks[o]!
    let goalAddr := match hx with
      | none => pf
      | some h => mkApp6 (.const ``Eq.trans [1]) nat raw x (addN (mkApp (.const ``Obj.base []) b.expr) (lit j)) h pf
    if isLoad then
      let c ← cells st o j n
      let u := cat4 c[0]! c[1]! c[2]! c[3]!
      let (v0, h0) ← normCat c[0]! c[1]! c[2]! c[3]!
      let (extE, u', r) ← if ext == "" then pure (.lam `x nat (.bvar 0) .default, u, (v0, h0)) else do
        let f := Expr.const (vn ext) []
        let r ← normExt ext v0
        pure (f, .app f u, chain (.app f u) (.app f v0) (h0.map fun h => lem "one" #[f, u, v0, h]) r)
      let (v, h) ← asInput st u' (chain u' r.1 r.2 (← reval st r.1))
      let fT := Expr.forallE `a nat nat .default
      let hl ← reading st (fun g => mkApp2 (.const ``load? []) g iE) loadTy (pairE nat (pairT nat (pairT nat fT)) (lit rd.val)
        (pairE nat (pairT nat fT) rawG (pairE nat fT (lit n) extE)))
      let args := base ++ #[lit rd.val, raw, lit n, u, v, extE, lit o, b.expr, lit j, hf, hl, b.here,
        under st goalAddr, under st fits, reflNat u, under st (h.getD (reflNat v))]
      return .go {st with pc := next, regs := if rd.val == 0 then st.regs else st.regs.put rd.val v} fun k =>
        mkAppN (.const ``Goal.load []) (args.push k)
    else
      if let .data k := b.kind then modify fun s => {s with dirty := s.dirty.insert k}
      let y := st.reg rd.val
      let part (k : Nat) : M (Expr × Expr) := do
        let (v, h) ← norm "byte" y (lit k)
        return (v, h.getD (reflNat v))
      let z := lit 0
      let (cs, hs) ← match n with
        | 1 => do
          let p ← part 0
          pure (#[p.1, z, z, z], lem "splits1" #[y, p.1, z, z, z, p.2])
        | 2 => do
          let p ← part 0
          let q ← part 1
          pure (#[p.1, q.1, z, z], lem "splits2" #[y, p.1, q.1, z, z, p.2, q.2])
        | _ => do
          let p ← part 0
          let q ← part 1
          let r ← part 2
          let t ← part 3
          pure (#[p.1, q.1, r.1, t.1], lem "splits" #[lit 4, y, p.1, q.1, r.1, t.1, p.2, q.2, r.2, t.2, leProof 4 4])
      let mut t := st.mem[o]!
      for k in [0:n] do t := t.put (j + k) cs[k]!
      let hs' ← reading st (fun g => mkApp2 (.const ``store? []) g iE) storeTy (pairE nat (pairT nat nat) rawG (pairE nat nat (lit n) (.app (.bvar 0) (lit rd.val))))
      let args := base ++ #[raw, lit n, y, cs[0]!, cs[1]!, cs[2]!, cs[3]!, lit o, b.expr, lit j, hf, hs', b.here, reflTrue,
        under st goalAddr, under st fits, under st hs]
      return .go {st with pc := next, mem := st.mem.set! o t} fun k => mkAppN (.const ``Goal.store []) (args.push k)
where
  jumpTo (st : St) (base : Array Expr) (hf : Expr) (rd t : Nat) (u : Expr) (h : Option Expr) (w : Nat) : Next :=
    let ty := pairT nat nat
    let hj := reflSome ty (pairE nat nat (lit rd) u)
    let e := h.getD (reflNat (lit t))
    let args := base ++ #[lit rd, u, lit t, hf, hj, under st (lem "even_lit" #[u, lit t, e, reflTrue])]
    .go {st with pc := t, regs := if rd == 0 then st.regs else st.regs.put rd (lit (V.add st.pc w))} fun k =>
      mkAppN (.const ``Goal.jump []) (args.push k)

end

/-! ## Setting up -/

unsafe def evalTargetUnsafe (e : Expr) : MetaM Target := evalExpr Target (.const ``Target []) e
@[implemented_by evalTargetUnsafe] opaque evalTarget (e : Expr) : MetaM Target

/-- The parts of a conjunction, each with its proof. -/
partial def parts (t h : Expr) : MetaM (Array (Expr × Expr)) := do
  let t ← instantiateMVars t
  match t.app2? ``And with
  | some (a, b) => return (← parts a (.proj ``And 0 h)) ++ (← parts b (.proj ``And 1 h))
  | none =>
    if let some (_, a, b) := t.app3? ``Eq then
      if b.isConstOf ``Bool.true then
        if let some (p, i) := a.app2? ``Decidable.decide then
          return ← parts p (mkApp3 (.const ``of_decide_eq_true []) p i h)
    return #[(t, h)]

partial def listOf (e : Expr) : MetaM (Array Expr) := do
  let e ← whnfR e
  match e.app3? ``List.cons with
  | some (_, x, t) => return #[x] ++ (← listOf t)
  | none => return #[]

/-- The argument words as terms, in the form that `place` computes. -/
def wordsOf : List Kind → List Expr → List Expr → Nat → List (Option Expr)
  | .region :: ks, vs, p :: ps, n => some p :: wordsOf ks vs ps (n + 1)
  | .u64 :: ks, v :: vs, ps, n | .i64 :: ks, v :: vs, ps, n =>
    let lo := modN v (lit two32)
    let hi := divN v (lit two32)
    if 8 ≤ n ∧ n % 2 = 1 then none :: some lo :: some hi :: wordsOf ks vs ps (n + 3)
    else some lo :: some hi :: wordsOf ks vs ps (n + 2)
  | .i8 :: ks, v :: vs, ps, n => some (mkApp (.const ``V.sx8 []) v) :: wordsOf ks vs ps (n + 1)
  | .i16 :: ks, v :: vs, ps, n => some (mkApp (.const ``V.sx16 []) v) :: wordsOf ks vs ps (n + 1)
  | _ :: ks, v :: vs, ps, n => some v :: wordsOf ks vs ps (n + 1)
  | _, _, _, _ => []

/-- `x < n` read off a fact, with its proof. -/
def boundOf (t h : Expr) : Option (Expr × Nat × Expr) :=
  match t.getAppFn.constName?, t.getAppArgs with
  | some ``LT.lt, #[_, _, a, b] => match litOf? a, litOf? b with
    | none, some n => some (a, n, h)
    | _, _ => none
  | some ``LE.le, #[_, _, a, b] => match litOf? a, litOf? b with
    | none, some n => some (a, n + 1, mkApp3 (.const ``Nat.lt_succ_of_le []) a (lit n) h)
    | _, _ => none
  | _, _ => none

/-- The facts of a condition `True`, `True ∧ a`, `(True ∧ a) ∧ b` and so on, in order. -/
partial def given (p : Expr) (acc : List Expr) : Option (List Expr) :=
  if p.isConstOf ``True then some acc else match p.app2? ``And with
    | some (q, a) => given q (a :: acc)
    | none => none

def run (goal : MVarId) (dry : Bool) (steps : Nat) (leaf : Syntax) (way : Way := .old) (summaries := false) : MetaM Unit := goal.withContext do
  let type := (← instantiateMVars (← goal.getType)).consumeMData
  let some (E, P0, _) := type.app3? ``Goal | throwError "not a run: {type}"
  let #[T, c, i, ps, s] := E.getAppArgs | throwError "not a run: {type}"
  -- The statement may put conditions on the inputs, such as their values: `True`, or `(True ∧ a) ∧ b` and so on.
  let some conds := given P0 [] | throwError "the condition of the run is not a list of facts: {P0}"
  let target ← evalTarget T
  let mut entry? : Option Expr := none
  let mut pre? : Option Expr := none
  let mut raw : Array (Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOf ``Entry then entry? := some d.toExpr
    else if t.isAppOfArity ``Eq 3 && (t.getArg! 1).isAppOf ``CC2Lean.Contract.pre then pre? := some d.toExpr
    else if ← isProp t then raw := raw ++ (← parts t d.toExpr)
  let some e := entry? | throwError "no entry hypothesis"
  let some hpre := pre? | throwError "no precondition"
  let fld (n : Name) := mkApp5 (.const n []) T i ps s e
  let scalars ← listOf (i.getArg! 0)
  let regions ← listOf (i.getArg! 1)
  let ptrs ← listOf ps
  let bv8 := mkApp (.const ``BitVec []) (numeral 8)
  let memLen := mkApp2 (.const ``List.length [0]) (mkApp (.const ``Fin []) (numeral 256)) (mkApp (.const ``Machine.RiscV.State.memory []) s)
  let look (r : Nat) := mkApp2 (.const ``look []) s (toExpr (Fin.ofNat 32 r))
  let back := look 1
  let sp := look 2
  let toNat (v : Expr) := mkApp2 (.const ``BitVec.toNat []) (numeral 64) v
  let ws := wordsOf target.face.params (scalars.map toNat).toList ptrs.toList 0
  for r in regions do
    if !r.isFVar then
      let n := (← listOf r).size
      raw := raw.push (eqNat (mkApp2 (.const ``List.length [0]) bv8 r) (lit n), reflNat (lit n))
  let ab := above (ws.map fun _ => some 0)
  let N := target.frame
  let room := hinted (leN (lit N) sp) (fld ``Entry.room)
  let top := hinted (leN (addN sp (lit ab)) memLen) (fld ``Entry.top)
  let size := hinted (leN memLen (lit two32)) (fld ``Entry.size)
  let even := hinted (eqNat (modN back (lit 2)) (lit 0)) (fld ``Entry.even)
  let align := hinted (eqNat (modN sp (lit 16)) (lit 0)) (fld ``Entry.align)
  let mut facts := raw ++ #[(eqNat (modN sp (lit 16)) (lit 0), align), (leN (lit N) sp, room), (leN (addN sp (lit ab)) memLen, top), (leN memLen (lit two32), size)]
  let mut fit := fld ``Entry.fit
  let mut bounds : Std.HashMap Expr (Nat × Expr) := {}
  let add (b : Std.HashMap Expr (Nat × Expr)) (x : Expr) (n : Nat) (h : Expr) :=
    match b[x]? with
    | some (m, _) => if n < m then b.insert x (n, h) else b
    | none => b.insert x (n, h)
  let mut nth := 0
  for kind in target.face.params do
    if kind == .region then continue
    let x := toNat scalars[nth]!
    bounds := add bounds x (256 ^ kind.bytes) (hinted (ltN x (lit (256 ^ kind.bytes))) (.proj ``And 0 fit))
    fit := .proj ``And 1 fit
    nth := nth + 1
  let mut rg := fld ``Entry.regions
  let mut roomR : Array Expr := #[]
  let mut lens : Array Expr := #[]
  for r in regions, p in ptrs do
    let len := mkApp2 (.const ``List.length [0]) bv8 r
    -- `Entry` says that the end of the region is below `2 ^ 32`, and so is its start
    let et := ltN (addN p len) (lit two32)
    let em := hinted et (.proj ``And 0 rg)
    let lt := mkApp5 (.const ``Nat.lt_of_le_of_lt []) p (addN p len) (lit two32) (mkApp2 (.const ``Nat.le_add_right []) p len) em
    let rt := orE (eqNat len (lit 0)) (leN (addN p len) memLen)
    let rm := hinted rt (.proj ``And 0 (.proj ``And 1 rg))
    bounds := add bounds p two32 lt
    facts := facts.push (rt, rm) |>.push (et, em)
    roomR := roomR.push rm
    lens := lens.push len
    rg := .proj ``And 1 (.proj ``And 1 (.proj ``And 1 rg))
  -- no region is at address 0
  for p in ptrs, k in [0:ptrs.size] do
    let at' := mkApp2 (.const ``Eq.refl [1]) (mkApp (.const ``Option [0]) nat) (someE nat p)
    facts := facts.push (ltN (lit 0) p, lem "nonnull" #[ps, p, fld ``Entry.nonnull, lit k, at'])
  -- one spelling for the bytes of a region
  facts := facts.map fun (t, h) => (t.replace fun e =>
    if e.isAppOfArity ``List.getD 4 then (litOf? (e.getArg! 2)).map fun j => mkAppN e.getAppFn (e.getAppArgs.set! 2 (lit j)) else none, h)
  for (t, h) in facts do
    if let some (x, n, h) := boundOf t h then bounds := add bounds x n h
  -- memory blocks, in the order of `blocks`
  let bl ← listOf (← whnf (mkAppN (.const ``Env.objs []) #[E]))
  let bl ← if bl.size = 1 + regions.size + target.data.length then pure bl else do
    let rec go (e : Expr) (acc : Array Expr) (n : Nat) : MetaM (Array Expr) := do
      match n with
      | 0 => return acc
      | n + 1 =>
        let e ← whnf e
        match e.app3? ``List.cons with
        | some (_, x, t) => go t (acc.push x) n
        | none => return acc
    go (mkAppN (.const ``Env.objs []) #[E]) #[] 100
  unless bl.size = 1 + regions.size + target.data.length do throwError "blocks not understood"
  let objT := Expr.const ``Obj []
  let zero := toExpr (0 : BitVec 8)
  let mem := mkApp (.const ``Machine.RiscV.State.memory []) s
  let mut blocks : Array Block := #[]
  for h : k in [0:bl.size] do
    let b := bl[k]
    let hereT := mkApp3 (.const ``Eq [1]) (mkApp (.const ``Option [0]) objT)
      (mkAppN (.const ``GetElem?.getElem? [0, 0, 0]) #[mkApp (.const ``List [0]) objT, nat, objT, .lam `l (mkApp (.const ``List [0]) objT) (.lam `i nat (ltN (.bvar 0) (mkApp2 (.const ``List.length [0]) objT (.bvar 1))) .default) .default,
        mkApp (.const ``List.instGetElem?NatLtLength [0]) objT, mkApp (.const ``Env.objs []) E, lit k]) (someE objT b)
    let here ← if dry then pure default else addTheorem hereT (reflSome objT b)
    if k = 0 then
      let wv := ws.toArray
      let byte (j : Nat) : Expr :=
        match (if j < N then none else (wv[8 + (j - N) / 4]?).join) with
        | some w => mkApp2 (.const ``V.byte []) w (lit ((j - N) % 4))
        | none => mkApp2 (.const ``byteAt []) mem (addN (subN sp (lit N)) (lit j))
      blocks := blocks.push { kind := .stack, expr := b, here, size := some (N + ab), len := lit (N + ab), byte }
    else if k ≤ regions.size then
      let r := regions[k-1]!
      let len := lens[k-1]!
      let sz := facts.findSome? fun (t, _) => match t.app3? ``Eq with
        | some (_, a, b) => if a == len then litOf? b else if b == len then litOf? a else none
        | none => none
      let parts ← if r.isFVar then pure #[] else listOf r
      let byte (j : Nat) : Expr :=
        mkApp2 (.const ``BitVec.toNat []) (numeral 8) (parts.getD j (mkApp4 (.const ``List.getD [0]) bv8 r (lit j) zero))
      blocks := blocks.push { kind := .region (k-1), expr := b, here, size := sz, len, byte }
    else
      let d := target.data[k - 1 - regions.size]!
      let byte (j : Nat) : Expr :=
        if d.loaded then lit (d.seg.byte j) else mkApp2 (.const ``byteAt []) mem (addN (lit d.seg.base) (lit j))
      blocks := blocks.push { kind := .data (k - 1 - regions.size), expr := b, here, base := d.seg.base, size := some d.seg.size, len := lit d.seg.size, byte }
  blocks := blocks.map fun b => {b with orig := b.expr}
  let mut firsts : Array (Expr × Expr) := #[]
  for (t, _) in facts do
    let some e := t.find? fun e => e.isAppOfArity ``List.idxOf 4 && !e.hasLooseBVars && regions.contains e.appArg! | continue
    let c ← whnf (mkApp2 (.const ``BitVec.toNat []) (numeral 8) (e.getArg! 2))
    if litOf? c == some 0 || c.isConstOf ``Nat.zero then unless firsts.any (·.1 == e.appArg!) do firsts := firsts.push (e.appArg!, e)
  let ok := mkApp6 (.const ``env_ok []) T c i ps s e
  let fetches ← IO.mkRef {}
  let shapes ← IO.mkRef {}
  let mut regs : TN := .nil
  for r in [1:32] do
    let v := if 10 ≤ r ∧ r < 18 then ((ws.toArray[r - 10]?).join).getD (look r) else look r
    regs := regs.put r v
  let st : St := { pc := target.entry, regs, mem := bl.map fun _ => .nil, P := .const ``True [] }
  let st := conds.foldl (fun st a => learn (fact st a)) st
  let cx : Cx := {
    T := T, target := target, contract := c, input := i, ptrsE := ps, s := s, entry := e, E := E, ok := ok
    back := back, backEven := even, sp := sp, room := room, top := top, size := size, above := ab
    memLen := memLen, ptrs := ptrs, roomR := roomR, regions := regions, scalars := scalars, blocks := blocks
    hpre := hpre, facts := facts, bounds := bounds, fetches := fetches, shapes := shapes, leaf := leaf, dry := dry, maxSteps := steps
    E0 := E, ok0 := ok, saw := ← IO.mkRef false, firsts := firsts }
  -- arguments in their shortest form first
  let go : M Expr := do
    let mut st := st
    let mut ws : Array (Expr → Expr) := #[]
    for r in [10:18] do
      let v := st.reg r
      let r? : Option Res ← match v.getAppFn.constName? with
        | some ``V.sx8 => some <$> normExt "sx8" v.appArg!
        | some ``V.sx16 => some <$> normExt "sx16" v.appArg!
        | some ``HMod.hMod => some <$> normMod (v.getArg! 4) two32
        | _ => pure none
      if let some (v', some h) := r? then
        let args := #[E, st.P, lit st.pc, st.regs.expr, memE st, lit r, v', leProof (r + 1) 32, under st h]
        st := {st with regs := st.regs.put r v'}
        ws := ws.push fun k => mkAppN (.const ``Goal.name []) (args.push k)
    -- values that the statement gives
    let (st', w) ← if conds.isEmpty then pure (st, id) else refresh E st
    let pf ← explore st'
    return ws.foldr (fun w k => w k) (w pf)
  let t0 ← IO.monoMsNow
  /- The run without `eager` comes first. A second one with it follows if the first one fails or grows too wide, and there was a
  loop. If the second one fails too, the first one goes on to its own end, and its error is the one that counts. -/
  let attempt (eager watch : Bool) (dry := dry) : MetaM (Except Exception (Expr × Stats)) :=
    tryCatchRuntimeEx (do return .ok (← (go.run {cx with eager, watch, dry, noFold := way != .ask}).run {})) fun ex => do
      if isFold ex then throwError "rounds: a loop repeats a computation on its own results"
      return .error ex
  let logged ← Core.getMessageLog
  let again : MetaM (Except Exception (Expr × Stats)) := do
    let r ← attempt true false
    if let .error ex := r then trace[RV2Lean.loop] "the run with summaries first: {ex.toMessageData}"
    return r
  -- A loop that ends on the first 0 is rarely covered by the first run, and an end that it can't prove may take minutes: it
  -- shows without proofs that it gets to the end.
  let r ← if way == .rounds then .ok <$> (go.run {cx with fold := true}).run {} else if summaries then attempt true false else if dry || firsts.isEmpty then attempt false true else
    let r ← attempt false true (dry := true)
    -- what a run without proofs has kept has no theorems
    fetches.set {}
    shapes.set {}
    match r with
    | .ok _ =>
      cx.saw.set false
      attempt false true
    | .error ex => pure (.error ex)
  let r ← match r with
    | .ok _ => pure r
    | .error ex =>
      if summaries || !(← cx.saw.get) || (← IO.checkCanceled) then pure r else
      -- what the first run has reported counts only if the second one fails
      let first ← Core.getMessageLog
      Core.setMessageLog logged
      match ← again with
      | .ok r =>
        if r.1.hasSorry then Core.setMessageLog first
        pure (.ok r)
      | .error _ =>
        Core.setMessageLog first
        if isTooWide ex then attempt false false else pure r
  let (pf, stats) ← match r with
    | .ok r => pure r
    | .error ex => throw ex
  let t1 ← IO.monoMsNow
  let js := Json.mkObj [("frame", toJson stats.deep), ("loaded", toJson stats.fresh.toList), ("written", toJson stats.dirty.toList),
    ("steps", toJson stats.steps), ("paths", toJson stats.paths), ("omega", toJson stats.calls), ("omega_ms", toJson stats.omegaMs),
    ("leaf_ms", toJson stats.leafMs), ("loops", toJson stats.loops), ("loop_trials", toJson stats.trials), ("spared", toJson stats.spared),
    ("tables", toJson stats.tables), ("ms", toJson (t1 - t0)),
    ("joined", toJson stats.joined), ("named", toJson stats.named), ("cut", toJson stats.cut)]
  logInfo m!"contract-run {js.compress}"
  if dry then goal.admit else goal.assign pf

/-- `contract_run n => tac` runs the function for at most `n` instructions over all paths and closes
the end of each path with `tac`. `contract_probe n` only reports what a run would need. `contract_run n rounds => tac` and
`contract_probe n rounds` run by rounds. `contract_probe n ask` is `contract_probe n`, but it stops with an error that starts with
`rounds:` where a run by rounds could help. `contract_run n summaries => tac` is the
run in which loops get a summary where one is found, and nothing else is tried. -/
syntax "contract_run" num (&"rounds" <|> &"summaries")? "=>" tacticSeq : tactic
syntax "contract_probe" num (&"rounds" <|> &"ask")? : tactic
elab_rules : tactic
  | `(tactic| contract_run $n => $t) => do
    run (← getMainGoal) false n.getNat t
    replaceMainGoal []
  | `(tactic| contract_run $n rounds => $t) => do
    run (← getMainGoal) false n.getNat t .rounds
    replaceMainGoal []
  | `(tactic| contract_run $n summaries => $t) => do
    let g ← getMainGoal
    run g false n.getNat t (summaries := true)
    replaceMainGoal []
  | `(tactic| contract_probe $n) => do
    run (← getMainGoal) true n.getNat .missing
    replaceMainGoal []
  | `(tactic| contract_probe $n rounds) => do
    run (← getMainGoal) true n.getNat .missing .rounds
    replaceMainGoal []
  | `(tactic| contract_probe $n ask) => do
    run (← getMainGoal) true n.getNat .missing .ask
    replaceMainGoal []

end RV2Lean.Contract.Auto
