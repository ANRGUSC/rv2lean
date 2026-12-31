import RV2Lean.ContractTactic
/-!
Sums, products, quotients and remainders by constants, in one normal form: a polynomial over the integers whose
unknowns are the inputs and quotients `p / m` with `p` in normal form and coefficients below `m`. Arithmetic on several
words with carries becomes equal terms that way: a carry
`V.sltu (V.add a b) b` is the quotient of `a + b` by `2 ^ 32`, `V.mul` and `V.mulhu` are remainder and quotient of one product, and a
quotient of a quotient is one quotient. ARM2Lean and CortexM2Lean use the same normal form.
-/
namespace RV2Lean.Contract.Floor
open Lean Meta

initialize registerTraceClass `RV2Lean.floor

theorem fl_split {e m h r : Int} (hm : m ≠ 0) (he : e = m * h + r) : e / m = h + r / m := by
  subst he; rw [Int.add_comm (m * h), Int.add_mul_ediv_left _ _ hm, Int.add_comm]
theorem fl_flat {f u a v m e : Int} (ha : 0 < a) (hf : f = u / a) (he : e = f + v) (t s : Int) (ht : t = u + a * v) (hs : s = a * m) :
    e / m = t / s := by
  subst hf he ht hs
  rw [← Int.ediv_ediv_of_nonneg (by omega), Int.add_mul_ediv_left _ _ (by omega)]
theorem fl_neg {e x m q z : Int} (hm : 0 < m) (he : e = -1 - x) (h : x / m = q) (hz : -1 - q = z) : e / m = z := by
  subst he h hz
  have h1 := Int.mul_ediv_add_emod x m; have h2 := Int.emod_nonneg x (show m ≠ 0 by omega); have h3 := Int.emod_lt_of_pos x hm
  have e1 : m * (-1 - x / m) = -m - m * (x / m) := by rw [Int.mul_sub, Int.mul_neg, Int.mul_one]
  exact (Int.ediv_emod_unique hm (r := m - 1 - x % m)).2 ⟨by omega, by omega, by omega⟩ |>.1
theorem fl_cong {x y m z : Int} (h : x = y) (h' : y / m = z) : x / m = z := h ▸ h'
theorem nat_add {a b : Nat} {x y z : Int} (ha : (a : Int) = x) (hb : (b : Int) = y) (h : x + y = z) : ((a + b : Nat) : Int) = z := by
  rw [Int.natCast_add, ha, hb, h]
theorem nat_mul {a b : Nat} {x y z : Int} (ha : (a : Int) = x) (hb : (b : Int) = y) (h : x * y = z) : ((a * b : Nat) : Int) = z := by
  rw [Int.natCast_mul, ha, hb, h]
theorem nat_sub {a b : Nat} {x y z : Int} (ha : (a : Int) = x) (hb : (b : Int) = y) (hl : y ≤ x) (h : x - y = z) : ((a - b : Nat) : Int) = z := by
  omega
theorem nat_div {a m : Nat} {x k z : Int} (ha : (a : Int) = x) (hm : (m : Int) = k) (h : x / k = z) : ((a / m : Nat) : Int) = z := by
  rw [Int.natCast_ediv, ha, hm, h]
theorem nat_mod {a m : Nat} {x k q z : Int} (ha : (a : Int) = x) (hm : (m : Int) = k) (h : x / k = q) (h' : x - k * q = z) : ((a % m : Nat) : Int) = z := by
  rw [Int.natCast_emod, ha, hm, Int.emod_def, h, h']
/-- A comparison of two numbers below `K`, as a number: one more than the quotient of the difference by `K`. -/
theorem sltu_int {a b n m : Nat} {A B D K q z : Int} (ha : (a : Int) = A) (hb : (b : Int) = B) (la : a ≤ n) (lb : b ≤ m)
    (hn : (n : Int) < K) (hm : (m : Int) < K) (hD : B - A - 1 = D) (hq : D / K = q) (hz : q + 1 = z) : ((V.sltu a b : Nat) : Int) = z := by
  subst hz hq hD ha hb
  unfold V.sltu V.ltu
  by_cases h : a < b
  · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]; simp [h]
  · have hK : 0 < K := by omega
    have h1 : ((b : Int) - a - 1) / K < 0 := Int.ediv_lt_of_lt_mul hK (by omega)
    have h2 : -1 ≤ ((b : Int) - a - 1) / K := (Int.le_ediv_iff_mul_le hK).2 (by omega)
    simp [h]; omega
theorem fl_lo (e m k : Int) (hm : 0 < m) (h : k * m ≤ e) : k ≤ e / m := (Int.le_ediv_iff_mul_le hm).2 h
theorem fl_hi (e m k : Int) (hm : 0 < m) (h : e < (k + 1) * m) : e / m ≤ k := by
  have := Int.ediv_lt_of_lt_mul hm h; omega
theorem fl_fact (e m f : Int) (hm : 0 < m) (h : f = e / m) : m * f ≤ e ∧ e < m * f + m := by
  subst h
  have h1 := Int.mul_ediv_add_emod e m; have h2 := Int.emod_nonneg e (show m ≠ 0 by omega); have h3 := Int.emod_lt_of_pos e hm
  omega
theorem fl_gcd {e x m g M : Int} (hg : 0 < g) (he : e = g * x) (hm : M = g * m) : e / M = x / m := by
  subst he hm; exact Int.mul_ediv_mul_of_pos _ _ hg
theorem xor_ones {x k : Nat} (h : x < 2 ^ k) : x ^^^ (2 ^ k - 1) = 2 ^ k - 1 - x := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, show 2 ^ k - 1 - x = 2 ^ k - (x + 1) by omega, Nat.testBit_two_pow_sub_succ h]
  by_cases hi : i < k
  · simp [hi]
  · simp [hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega : k ≤ i)))]
theorem nat_xor_ones {a m k : Nat} {x z K : Int} (ha : (a : Int) = x) (hm : Nat.beq m (2 ^ k - 1) = true) (hK : K = ((2 ^ k : Nat) : Int)) (h : x < K) (hz : K - 1 - x = z) :
    ((a ^^^ m : Nat) : Int) = z := by
  rw [Nat.eq_of_beq_eq_true hm, xor_ones (by omega)]
  have := Nat.two_pow_pos k; omega
theorem cast_le {a b : Nat} (h : a ≤ b) : (a : Int) ≤ (b : Int) := by omega

/-- The carry of a sum of two words, read off the comparison of the sum word with one of the two. -/
theorem carry_left {x y n m : Nat} (lx : x ≤ n) (ly : y ≤ m) (hn : n < 4294967296) (hm : m < 4294967296) :
    V.sltu (V.add x y) x = (x + y) / 4294967296 := by
  unfold V.sltu V.ltu V.add; split <;> omega
theorem carry_right {x y n m : Nat} (lx : x ≤ n) (ly : y ≤ m) (hn : n < 4294967296) (hm : m < 4294967296) :
    V.sltu (V.add x y) y = (x + y) / 4294967296 := by
  unfold V.sltu V.ltu V.add; split <;> omega
theorem lt_hi {x m n : Nat} (h : x < m) (e : Nat.beq (n + 1) m = true) : x ≤ n := by
  have := Nat.eq_of_beq_eq_true e; omega
theorem eq_num {a b : Nat} {x : Int} (ha : (a : Int) = x) (hb : (b : Int) = x) : a = b := by omega
theorem pin_of {a v E k : Int} (h : E = 0) (e : a = v + k * E) : a = v := by subst h; simpa using e
/-- Which multiples of `W` lie near a number. -/
theorem mul_near (W Q : Int) (hW : 0 < W) : W * Q ≤ -W ∨ Q = 0 ∧ W * Q = 0 ∨ Q = 1 ∧ W * Q = W ∨ 2 * W ≤ W * Q := by
  rcases (by omega : Q ≤ -1 ∨ Q = 0 ∨ Q = 1 ∨ 2 ≤ Q) with h | h | h | h
  · have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hW); left; omega
  · subst h; simp
  · subst h; simp
  · have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hW); right; right; right; omega
/-- `a` is the sum of `b`, a word `u` and a carry `v`, less `Q` times `W`. If `a = b`, the carry out is the carry in. -/
theorem carry_eq {a b u v n1 n2 n : Nat} {x y s c W Q E : Int} (ha : (a : Int) = x) (hb : (b : Int) = y) (hu : (u : Int) = s) (hv : (v : Int) = c)
    (h : a = b) (_ : a ≤ n1) (_ : b ≤ n2) (lu : u ≤ n) (lv : v ≤ 1) (_ : (n1 : Int) < W) (_ : (n2 : Int) < W) (hn : (n : Int) < W)
    (e : x - y = s + c - W * Q) (hE : Q - c = E) : E = 0 := by
  have := mul_near W Q (by omega); omega
/-- If `a ≠ b`, the word and the carry have no carry of their own. -/
theorem carry_ne {a b u v n1 n2 n : Nat} {x y s c W Q E : Int} (ha : (a : Int) = x) (hb : (b : Int) = y) (hu : (u : Int) = s) (hv : (v : Int) = c)
    (h : a ≠ b) (la : a ≤ n1) (lb : b ≤ n2) (lu : u ≤ n) (lv : v ≤ 1) (h1 : (n1 : Int) < W) (h2 : (n2 : Int) < W) (hn : (n : Int) < W)
    (e : x - y = s + c - W * Q) (hE : (s + c) / W = E) : E = 0 := by
  have := mul_near W Q (by omega)
  rw [← hE]; exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

/-- Coefficient and product of unknowns, sorted. -/
abbrev Mon := Array Nat
abbrev Poly := Array (Int × Mon)

structure FAtom where
  e : Expr   -- an integer
  lo : Int
  hi : Option Int
  hlo : Expr
  hhi : Expr
  /-- `u / a` -/
  floor : Option (Poly × Nat)
  deriving Inhabited

structure FSt where
  atoms : Array FAtom := #[]
  ids : Std.HashMap Expr Nat := {}
  cache : Std.HashMap Expr (Poly × Expr) := {}
  /-- quotients that the facts of the path express by others, each with its value and the equation -/
  pins : Std.HashMap Nat (Poly × Expr) := {}
  /-- whether `pins` have been looked for -/
  looked : Bool := false
  /-- what a name stands for, with the equation -/
  names : Std.HashMap Expr (Expr × Expr) := {}
  /-- bounds of a number that is not known otherwise -/
  upper : Expr → MetaM (Option (Nat × Expr)) := fun _ => return none
  /-- read a sum word compared with one of its summands as the quotient of the sum. This is the second try of a goal. -/
  carry : Bool := false

abbrev FM := StateRefT FSt MetaM

def monLt (a b : Mon) : Bool := if a.size != b.size then a.size < b.size else a.toList < b.toList
def _root_.Array.pNorm (p : Poly) : Poly := Id.run do
  let s := p.qsort fun a b => monLt a.2 b.2
  let mut out : Poly := #[]
  for (c, m) in s do
    if let some (c', m') := out.back? then
      if m' == m then out := out.pop.push (c + c', m); continue
    out := out.push (c, m)
  return out.filter (·.1 != 0)
def _root_.Array.pAdd (p q : Poly) : Poly := Array.pNorm (p ++ q)
def _root_.Array.pSmul (k : Int) (p : Poly) : Poly := if k == 0 then #[] else p.map fun (c, m) => (k * c, m)
def _root_.Array.pMul (p q : Poly) : Poly := Array.pNorm <| p.flatMap fun (c, m) => q.map fun (d, n) => (c * d, (m ++ n).qsort (· < ·))
def Poly.const (k : Int) : Poly := if k == 0 then #[] else #[(k, #[])]
def _root_.Array.pConst? (p : Poly) : Option Int := if p.isEmpty then some 0 else if p.size == 1 && p[0]!.2.isEmpty then some p[0]!.1 else none

def tR : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
def intTy : Expr := mkConst ``Int
def iLit (n : Int) : Expr := toExpr n
def iBin (cls op inst : Name) (a b : Expr) : Expr :=
  mkApp6 (mkConst op [0, 0, 0]) intTy intTy intTy (mkApp2 (mkConst cls [0]) intTy (mkConst inst)) a b
def iAdd := iBin ``instHAdd ``HAdd.hAdd ``Int.instAdd
def iSub := iBin ``instHSub ``HSub.hSub ``Int.instSub
def iMul := iBin ``instHMul ``HMul.hMul ``Int.instMul
def iDiv := iBin ``instHDiv ``HDiv.hDiv ``Int.instDiv
def iLe (a b : Expr) : MetaM Expr := mkAppM ``LE.le #[a, b]

def monE (at_ : Nat → Expr) (m : Mon) : Expr :=
  if m.isEmpty then iLit 1 else (m.toList.drop 1).foldl (fun e i => iMul e (at_ i)) (at_ m[0]!)
def _root_.Array.pExprWith (mk : Mon → Expr) (p : Poly) : Expr :=
  let t (c : Int) (m : Mon) := if m.isEmpty then iLit c else if c == 1 then mk m else iMul (iLit c) (mk m)
  match p.toList with
  | [] => iLit 0
  | (c, m) :: r => r.foldl (fun e (c, m) => iAdd e (t c m)) (t c m)
def polyE (p : Poly) : FM Expr := do
  let s ← get
  return p.pExprWith (monE fun i => s.atoms[i]!.e)

/-- A bound of a polynomial that a proof needs: `need ≤ t` or, if not `lower`, `t ≤ need`. -/
structure Bound where
  t : Poly
  lower : Bool
  need : Int

/-- How to prove a bound with one inequality for each unknown. A quotient `f = r / d` is either an unknown in its range, or it is
replaced by `r`: from above by `d f ≤ r` (`true`), from below by `r < d f + d` (`false`). With one inequality for each unknown the linear
solver has nothing to choose, so its work grows with the length of the sum only. -/
def sweep (s : FSt) (t : Poly) (lower : Bool) (pick : Nat → Bool) : Option (Int × Array (Mon × Bool)) := go pick
where
  go (pick : Nat → Bool) : Option (Int × Array (Mon × Bool)) := Id.run do
    let mut cur : Array (Rat × Mon) := t.map fun (c, m) => ((c : Rat), m)
    let mut v : Rat := 0
    let mut out := #[]
    let mut n := s.atoms.size
    while n > 0 do
      n := n - 1
      let some (r, d) := s.atoms[n]!.floor | continue
      unless pick n do continue
      let c := cur.foldl (fun (x : Rat) (y : Rat × Mon) => if y.2 == #[n] then x + y.1 else x) 0
      if c == 0 then continue
      let up := (c < 0) == lower
      out := out.push (#[n], up)
      let mut m : Std.HashMap Mon Rat := {}
      for (x, y) in cur do if y != #[n] then m := m.insert y (m.getD y 0 + x)
      for (x, y) in r do m := m.insert y (m.getD y 0 + c * x / d)
      cur := (m.toArray.filter (·.2 != 0)).map fun (a, b) => (b, a)
      -- `r / d - (1 - 1 / d) ≤ f ≤ r / d`
      if !up then v := v - c * (1 - 1 / (d : Rat))
    for (c, m) in cur do
      let low := (c > 0) == lower
      let mut x : Int := 1
      if !m.isEmpty then
        if low then x := if m.size == 1 then s.atoms[m[0]!]!.lo else 0
        else
          for i in m do
            let some h := s.atoms[i]!.hi | return none
            x := x * h
        if m.size > 1 && m.any fun i => s.atoms[i]!.lo < 0 then return none
      v := v + c * x
    return some (if lower then v.ceil else v.floor, out)

/-- The choices to try: no quotient is replaced, all are, or one of the sum itself. -/
def choices (s : FSt) (t : Poly) : Array (Nat → Bool) :=
  let singles := t.filterMap fun (_, m) => if m.size == 1 && s.atoms[m[0]!]!.floor.isSome then some m[0]! else none
  let none' : Nat → Bool := fun _ => false
  let all : Nat → Bool := fun _ => true
  let one : Array (Nat → Bool) := singles.map fun (i : Nat) => fun (j : Nat) => i == j
  if singles.isEmpty then #[none'] else if singles.size == 1 then #[none', all] else #[none', all] ++ one

/-- The first choice that is good enough. -/
def Bound.sides (s : FSt) (b : Bound) : Option (Array (Mon × Bool)) :=
  (choices s b.t).findSome? fun pick => do
    let (v, out) ← sweep s b.t b.lower pick
    guard (if b.lower then b.need ≤ v else v ≤ b.need)
    return out

/-- A linear identity holds if both sides have one list of coefficients. The kernel computes the lists, and `Int.Internal.Linear.norm_eq` of
Lean's library says that this suffices. -/
theorem lin_eq (ctx : Int.Internal.Linear.Context) (l r : Int.Internal.Linear.Expr) (h : Int.Internal.Linear.norm_eq_cert l r (.num 0) = true) : l.denote ctx = r.denote ctx :=
  (Int.Internal.Linear.norm_eq ctx l r (.num 0) h).mpr rfl

/-- A sum of multiples of unknowns as data, with its value in the types of `Int.Internal.Linear`. -/
partial def reify (e : Expr) : StateM (Array Expr) (Option Expr) := do
  if let some n := e.int? then return some (mkApp (mkConst ``Int.Internal.Linear.Expr.num) (iLit n))
  let two (k : Name) (a b : Expr) : StateM (Array Expr) (Option Expr) := do
    let some a ← reify a | return none
    let some b ← reify b | return none
    return some (mkApp2 (mkConst k) a b)
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => two ``Int.Internal.Linear.Expr.add a b
  | (``HSub.hSub, #[_, _, _, _, a, b]) => two ``Int.Internal.Linear.Expr.sub a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    if let some n := a.int? then
      let some b ← reify b | return none
      return some (mkApp2 (mkConst ``Int.Internal.Linear.Expr.mulL) (iLit n) b)
    if let some n := b.int? then
      let some a ← reify a | return none
      return some (mkApp2 (mkConst ``Int.Internal.Linear.Expr.mulR) a (iLit n))
    atom
  | _ => atom
where
  atom : StateM (Array Expr) (Option Expr) := do
    let xs ← get
    let i := (xs.findIdx? (· == e)).getD xs.size
    if i == xs.size then set (xs.push e)
    return some (mkApp (mkConst ``Int.Internal.Linear.Expr.var) (mkRawNatLit i))

/-- Prove a linear identity by reflection. -/
def identity (goal : Expr) : MetaM Expr := do
  let some (_, l, r) := goal.eq? | throwError "not an identity: {goal}"
  let ((some a, some b), xs) := (do return (← reify l, ← reify r) : StateM (Array Expr) _).run #[] | throwError "not linear: {goal}"
  let xs := if xs.isEmpty then #[iLit 0] else xs
  let some h := (if h : 0 < xs.size then some (Lean.RArray.ofArray xs h) else none) | throwError "no unknowns"
  let ctx ← h.toExpr intTy id
  return mkExpectedPropHint (mkApp4 (mkConst ``lin_eq) ctx a b eagerReflBoolTrue) goal

/-- Linear arithmetic where each product in `mons` is an unknown of its own. `f` states the goal from their values. The ranges of the
unknowns are used for a `bound`; without one the goal is an identity. -/
def linear (mons : Array Mon) (f : (Mon → Expr) → MetaM Expr) (bound : Option Bound := none) : FM Expr := do
  let s ← get
  let some bound := bound | return ← identity (← f (monE fun i => s.atoms[i]!.e))
  let some sides := bound.sides s | throwError "no short proof of a bound"
  let mut floors := #[]
  let mut picked : Array Mon := #[]
  for (m, up) in sides do
    if let some (r, d) := s.atoms[m[0]!]!.floor then
      floors := floors.push (m, r, d, up); picked := picked.push m
  let mons := mons ++ floors.flatMap fun (_, r, _) => r.map (·.2)
  let mons := mons.foldl (fun (a : Array Mon) m => if m.isEmpty || a.contains m then a else a.push m) #[]
  let act (m : Mon) := monE (fun i => s.atoms[i]!.e) m
  let decls := mons.map fun _ => (`x, fun (_ : Array Expr) => (pure intTy : FM Expr))
  let pf ← withLocalDeclsD decls fun xs => do
    let mk (m : Mon) : Expr := match mons.findIdx? (· == m) with | some i => xs[i]! | none => iLit 1
    let goal ← f mk
    let mut hs := #[]
    let mut hargs := #[]
    for m in mons do
      if picked.contains m then continue
      let (lo, hi, h1, h2) ← rng m
      let x := mk m
      hs := hs.push (← iLe (iLit lo) x); hargs := hargs.push h1
      if let some hi := hi then hs := hs.push (← iLe x (iLit hi)); hargs := hargs.push h2
    for (m, r, d, side) in floors do
      let x := mk m; let re := r.pExprWith mk; let dE := iLit d
      let above ← iLe (iMul dE x) re
      let below ← mkAppM ``LT.lt #[re, iAdd (iMul dE x) dE]
      let fe := act m
      let h := mkAppN (mkConst ``fl_fact) #[r.pExprWith act, dE, fe, ← mkDecideProof (← mkAppM ``LT.lt #[iLit 0, dE]), ← mkEqRefl fe]
      if side then hs := hs.push above; hargs := hargs.push (.proj ``And 0 h)
      else hs := hs.push below; hargs := hargs.push (.proj ``And 1 h)
    let goal' := hs.foldr (fun h g => mkForall `h .default h g) goal
    let m ← mkFreshExprMVar goal'
    let (_, g) ← m.mvarId!.introN hs.size
    let ok ← omegaRun g
    unless ok do throwError "linear: {goal'}"
    let r ← mkLambdaFVars xs (← instantiateMVars m)
    return (mkAppN r (mons.map act), hargs)
  return mkAppN pf.1 pf.2
where
  omegaRun (g : MVarId) : MetaM Bool := g.withContext do
    try
      let some g ← g.falseOrByContra | return true
      g.withContext do Lean.Elab.Tactic.Omega.omega ((← getLCtx).foldl (init := []) fun l d => if d.isImplementationDetail then l else d.toExpr :: l) g {}
      return true
    catch _ => return false
  /-- Range of an unknown, with proofs. -/
  rng (m : Mon) : FM (Int × Option Int × Expr × Expr) := do
    let s ← get
    let some a := (if m.size == 1 then s.atoms[m[0]!]? else none) | throwError "range"
    return (a.lo, a.hi, a.hlo, a.hhi)

/-- The best interval of a polynomial that a `Bound` can prove. -/
def interval (p : Poly) : FM (Option (Int × Int)) := do
  let s ← get
  let mut lo : Option Int := none
  let mut hi : Option Int := none
  for pick in choices s p do
    if let some (v, _) := sweep s p true pick then lo := some (match lo with | some x => max x v | none => v)
    if let some (v, _) := sweep s p false pick then hi := some (match hi with | some x => min x v | none => v)
  match lo, hi with
  | some a, some b => return some (a, b)
  | _, _ => return none

def mons (ps : List Poly) : Array Mon := (ps.toArray.flatMap id).map (·.2)

def newAtom (a : FAtom) : FM Nat := do
  if let some i := (← get).ids[a.e]? then return i
  modifyGet fun s => (s.atoms.size, { s with atoms := s.atoms.push a, ids := s.ids.insert a.e s.atoms.size })

/-- `p / m` in normal form, with the proof. -/
partial def divP (p : Poly) (m : Nat) (fuel : Nat := 12) : FM (Poly × Expr) := do
  let pe ← polyE p
  let mI : Int := m
  let mE := iLit mI
  let lhs := iDiv pe mE
  let fin (q : Poly) (h : Expr) : FM (Poly × Expr) := do return (q, mkExpectedPropHint h (← mkEq lhs (← polyE q)))
  if m == 1 then return ← fin p (mkApp (mkConst ``Int.ediv_one) pe)
  let ne ← mkDecideProof (mkNot (← mkEq mE (iLit 0)))
  -- `(-1 - x) / m = -1 - x / m`: a comparison of words gives the left side and a carry the right one. The constant tells them apart.
  let c0 := p.foldl (fun c (d, n) => if n.isEmpty then c + d else c) 0
  if fuel > 0 && 2 * (c0 % mI) > mI then
    let x := (Poly.const (-1)).pAdd (p.pSmul (-1))
    let he ← linear (mons [p, x]) fun mk => mkEq (p.pExprWith mk) (iSub (iLit (-1)) (x.pExprWith mk))
    let (q, h) ← divP x m (fuel - 1)
    let z := (Poly.const (-1)).pAdd (q.pSmul (-1))
    let hz ← linear (mons [q, z]) fun mk => mkEq (iSub (iLit (-1)) (q.pExprWith mk)) (z.pExprWith mk)
    let pos ← mkDecideProof (← mkAppM ``LT.lt #[iLit 0, mE])
    return ← fin z (mkAppN (mkConst ``fl_neg) #[pe, ← polyE x, mE, ← polyE q, ← polyE z, pos, he, h, hz])
  -- a common factor
  if !p.isEmpty then
    let g := p.foldl (fun g (c, _) => Nat.gcd g c.natAbs) m
    if g > 1 then
      let y := p.map fun (c, n) => (c / (g : Int), n)
      let ye ← polyE y
      let gE := iLit g; let mE' := iLit (m / g : Nat)
      let he ← linear (mons [y]) (fun mk => mkEq (p.pExprWith mk) (iMul gE (y.pExprWith mk)))
      let hm := mkExpectedPropHint (← mkEqRefl mE) (← mkEq mE (iMul gE mE'))
      let h1 := mkAppN (mkConst ``fl_gcd) #[pe, ye, mE', gE, mE, ← mkDecideProof (← mkAppM ``LT.lt #[iLit 0, gE]), he, hm]
      let (q, h2) ← divP y (m / g) (fuel - 1)
      return ← fin q (← mkEqTrans h1 h2)
  let h : Poly := (p.map fun (c, n) => (c / mI, n)).filter (·.1 != 0)
  let r : Poly := (p.map fun (c, n) => (c % mI, n)).filter (·.1 != 0)
  let split (h r : Poly) : FM Expr := do
    let he ← linear (mons [h, r]) fun mk => do mkEq (p.pExprWith mk) (iAdd (iMul mE (h.pExprWith mk)) (r.pExprWith mk))
    return mkAppN (mkConst ``fl_split) #[pe, mE, ← polyE h, ← polyE r, ne, he]
  -- the rest is in one interval, with coefficients from 0 or around 0
  let bal (c : Int) : Int := if 2 * (c % mI) > mI then c % mI - mI else c % mI
  let h2 : Poly := (p.map fun (c, n) => ((c - bal c) / mI, n)).filter (·.1 != 0)
  let r2 : Poly := (p.map fun (c, n) => (bal c, n)).filter (·.1 != 0)
  for (h, r) in if r2 == r then [(h, r)] else [(h, r), (h2, r2)] do
    if let some (lo, hi) := ← interval r then
      if lo / mI == hi / mI then
        let k := lo / mI
        let h' := h.pAdd (Poly.const k)
        let r' := r.pAdd (Poly.const (-(k * mI)))
        let hs ← split h' r'
        let re ← polyE r'
        let h0 ← linear (mons [r']) (fun mk => iLe (iLit 0) (r'.pExprWith mk)) (some ⟨r', true, 0⟩)
        let h1 ← linear (mons [r']) (fun mk => mkAppM ``LT.lt #[r'.pExprWith mk, mE]) (some ⟨r', false, mI - 1⟩)
        let hz := mkExpectedPropHint (← mkAppM ``Int.ediv_eq_zero_of_lt #[h0, h1]) (← mkEq (iDiv re mE) (iLit 0))
        let he := mkExpectedPropHint (← mkAppM ``Int.add_zero #[← polyE h']) (← mkEq (iAdd (← polyE h') (iLit 0)) (← polyE h'))
        let f ← withLocalDeclD `x intTy fun x => do mkLambdaFVars #[x] (iAdd (← polyE h') x)
        let hc := mkExpectedPropHint (← mkCongrArg f hz) (← mkEq (iAdd (← polyE h') (iDiv re mE)) (iAdd (← polyE h') (iLit 0)))
        return ← fin h' (← mkEqTrans hs (← mkEqTrans hc he))
  -- a quotient inside
  let s ← get
  let re ← polyE r
  let (q, hq) ← (do
    if fuel > 0 then
      let c := r.filterMap fun (c, n) => if c == 1 && n.size == 1 then (s.atoms[n[0]!]!.floor).map (n, ·) else none
      -- the largest divisor
      if let some (n, u, a) := c.foldl (init := none) fun (b : Option (Mon × Poly × Nat)) x => match b with
          | some y => if x.2.2 > y.2.2 then some x else b
          | none => some x then
        let v := r.filter (·.2 != n)
        let t := u.pAdd (v.pSmul a)
        let ae := iLit a
        let ue ← polyE u; let ve ← polyE v; let te ← polyE t
        let fe := s.atoms[n[0]!]!.e
        let ha ← mkDecideProof (← mkAppM ``LT.lt #[iLit 0, ae])
        let he ← linear (mons [r]) fun mk => do mkEq (r.pExprWith mk) (iAdd (mk n) (v.pExprWith mk))
        let ht ← linear (mons [u, v]) fun mk => do mkEq (t.pExprWith mk) (iAdd (u.pExprWith mk) (iMul ae (v.pExprWith mk)))
        let sE := iLit (a * m : Nat)
        let hs := mkExpectedPropHint (← mkEqRefl sE) (← mkEq sE (iMul ae mE))
        let hf := mkExpectedPropHint (← mkEqRefl fe) (← mkEq fe (iDiv ue ae))
        let h1 := mkAppN (mkConst ``fl_flat) #[fe, ue, ae, ve, mE, re, ha, hf, he, te, sE, ht, hs]
        let (q, h2) ← divP t (a * m) (fuel - 1)
        return (q, ← mkEqTrans h1 h2)
    -- a new unknown
    let e := iDiv re mE
    let i ← match (← get).ids[e]? with
      | some i => pure i
      | none =>
        let iv ← interval r
        let (lo, hi, h1, h2) ← match iv with
          | some (lo, hi) =>
            let lo' := lo / mI; let hi' := hi / mI
            let l1 ← linear (mons [r]) (fun mk => iLe (iLit (lo' * mI)) (r.pExprWith mk)) (some ⟨r, true, lo' * mI⟩)
            let l2 ← linear (mons [r]) (fun mk => mkAppM ``LT.lt #[r.pExprWith mk, iLit ((hi' + 1) * mI)]) (some ⟨r, false, (hi' + 1) * mI - 1⟩)
            let pos ← mkDecideProof (← mkAppM ``LT.lt #[iLit 0, mE])
            let h1 := mkAppN (mkConst ``fl_lo) #[re, mE, iLit lo', pos, mkExpectedPropHint l1 (← iLe (iMul (iLit lo') mE) re)]
            let h2 := mkAppN (mkConst ``fl_hi) #[re, mE, iLit hi', pos, mkExpectedPropHint l2 (← mkAppM ``LT.lt #[re, iMul (iAdd (iLit hi') (iLit 1)) mE])]
            pure (lo', some hi', h1, h2)
          | none => throwError "range of {re}"
        newAtom { e, lo, hi, hlo := h1, hhi := h2, floor := some (r, m) }
    if let some r := (← get).pins[i]? then return r
    return ((#[(1, #[i])] : Poly), ← mkEqRefl e) : FM (Poly × Expr))
  if h.isEmpty then
    if r == p then return ← fin q hq
  let hs ← split h r
  let hsum := h.pAdd q
  let f ← withLocalDeclD `x intTy fun x => do mkLambdaFVars #[x] (iAdd (← polyE h) x)
  let hc := mkExpectedPropHint (← mkCongrArg f hq) (← mkEq (iAdd (← polyE h) (iDiv re mE)) (iAdd (← polyE h) (← polyE q)))
  let hl ← linear (mons [h, q]) fun mk => do mkEq (iAdd (h.pExprWith mk) (q.pExprWith mk)) (hsum.pExprWith mk)
  fin hsum (← mkEqTrans hs (← mkEqTrans hc hl))

def castE (e : Expr) : Expr := mkApp3 (mkConst ``Nat.cast [0]) intTy (mkConst ``instNatCastInt) e
def litN? (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit?

/-- Normal form of a number, with the proof of `↑e = p`. -/
partial def fnf (e : Expr) : FM (Poly × Expr) := do
  let e := e.consumeMData
  if let some r := (← get).cache[e]? then return r
  let r ← go e
  let ty ← mkEq (castE e) (← polyE r.1)
  -- one theorem for each operation, so that the goals of a path share the work of the kernel
  let named := match e.getAppFn.constName? with
    | some ``HDiv.hDiv | some ``HMod.hMod => true
    | some n => n.getPrefix == `RV2Lean.Contract.V
    | none => false
  let r := (r.1, ← if named then Auto.addTheorem ty r.2 else pure (mkExpectedPropHint r.2 ty))
  modify fun s => { s with cache := s.cache.insert e r }
  return r
where
  lit? (e : Expr) : MetaM (Option Nat) := do
    if let some n := litN? e then return some n
    if e.hasFVar || e.hasMVar then return none
    match Kernel.whnf (← getEnv) {} e with
    | .ok r => return litN? r
    | .error _ => return none
  atom (e : Expr) : FM (Poly × Expr) := do
    let c := castE e
    let zero := mkExpectedPropHint (mkApp (mkConst ``Int.natCast_nonneg) e) (← iLe (iLit 0) c)
    let (hi, h) ← match ← (← get).upper e with
      | some (n, h) => pure (some (n : Int), mkExpectedPropHint (← mkAppM ``cast_le #[h]) (← iLe c (iLit n)))
      | none => pure (none, c)
    let i ← newAtom { e := c, lo := 0, hi, hlo := zero, hhi := h, floor := none }
    return (#[(1, #[i])], ← mkEqRefl c)
  go (e : Expr) : FM (Poly × Expr) := do
    if let some (v, h) := (← get).names[e]? then
      let (p, h') ← fnf v
      return (p, ← mkEqTrans (← mkCongrArg (mkApp2 (mkConst ``Nat.cast [0]) intTy (mkConst ``instNatCastInt)) h) h')
    if let some n ← lit? e then
      return (Poly.const n, mkExpectedPropHint (← mkEqRefl (iLit n)) (← mkEq (castE e) (iLit n)))
    let two32 := mkNatLit 4294967296
    -- a word operation is by definition one of the operations below
    let as (e' : Expr) : FM (Poly × Expr) := do
      let (p, h) ← fnf e'
      return (p, mkExpectedPropHint h (← mkEq (castE e) (← polyE p)))
    match e.getAppFnArgs with
    | (``V.add, #[a, b]) => as (Auto.modN (Auto.addN a b) two32)
    | (``V.sub, #[a, b]) => as (Auto.modN (Auto.subN (Auto.addN two32 a) b) two32)
    | (``V.mul, #[a, b]) => as (Auto.modN (Auto.mulN a b) two32)
    | (``V.mulhu, #[a, b]) => as (Auto.divN (Auto.mulN a b) two32)
    | (``V.cat, #[a, b, c, d]) =>
      let low (x : Expr) := Auto.modN x (mkNatLit 256)
      as (Auto.addN (Auto.addN (Auto.addN (low a) (Auto.mulN (mkNatLit 256) (low b))) (Auto.mulN (mkNatLit 65536) (low c)))
        (Auto.mulN (mkNatLit 16777216) (low d)))
    | (``V.byte, #[a, k]) =>
      let some k ← lit? k | return ← atom e
      if k > 8 then return ← atom e
      as (Auto.modN (Auto.divN a (mkNatLit (256 ^ k))) (mkNatLit 256))
    | (``V.shl, #[a, k]) =>
      let some k ← lit? k | return ← atom e
      as (Auto.modN (Auto.mulN a (mkNatLit (2 ^ (k % 32)))) two32)
    | (``V.shr, #[a, k]) =>
      let some k ← lit? k | return ← atom e
      as (Auto.divN a (mkNatLit (2 ^ (k % 32))))
    | (``V.sltu, #[a, b]) =>
      if (← get).carry then
        if let some (x, y) := Auto.isV "add" a then
          if b == x || b == y then
            if let (some (n, lx), some (m, ly)) := (← (← get).upper x, ← (← get).upper y) then
              if n < 4294967296 && m < 4294967296 then
                let (p, h') ← fnf (Auto.divN (Auto.addN x y) two32)
                let small (n : Nat) : MetaM Expr := do mkDecideProof (← mkAppM ``LT.lt #[mkNatLit n, two32])
                let h := mkAppN (mkConst (if b == x then ``carry_left else ``carry_right)) #[x, y, mkNatLit n, mkNatLit m, lx, ly, ← small n, ← small m]
                return (p, ← mkEqTrans (← mkCongrArg (mkApp2 (mkConst ``Nat.cast [0]) intTy (mkConst ``instNatCastInt)) h) h')
      let some (n, la) ← (← get).upper a | return ← atom e
      let some (m, lb) ← (← get).upper b | return ← atom e
      let K : Nat := 2 ^ ((max n m).log2 + 1)
      let KE := iLit K
      let (p, ha) ← fnf a; let (q, hb) ← fnf b
      let D := q.pAdd ((p.pAdd (Poly.const 1)).pSmul (-1))
      let (r, hq) ← divP D K
      let z := r.pAdd (Poly.const 1)
      let pE ← polyE p; let qE ← polyE q; let DE ← polyE D; let rE ← polyE r; let zE ← polyE z
      let hD ← identity (← mkEq (iSub (iSub qE pE) (iLit 1)) DE)
      let hz ← identity (← mkEq (iAdd rE (iLit 1)) zE)
      let less (n : Nat) : MetaM Expr := do mkDecideProof (← mkAppM ``LT.lt #[castE (mkNatLit n), KE])
      return (z, mkAppN (mkConst ``sltu_int) #[a, b, mkNatLit n, mkNatLit m, pE, qE, DE, KE, rE, zE, ha, hb, la, lb, ← less n, ← less m, hD, hq, hz])
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      let (p, h1) ← fnf a; let (q, h2) ← fnf b
      let r := p.pAdd q
      let h ← linear (mons [p, q]) fun mk => do mkEq (iAdd (p.pExprWith mk) (q.pExprWith mk)) (r.pExprWith mk)
      return (r, mkAppN (mkConst ``nat_add) #[a, b, ← polyE p, ← polyE q, ← polyE r, h1, h2, h])
    | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      let (p, h1) ← fnf a; let (q, h2) ← fnf b
      -- one factor must be a constant
      if p.pConst?.isNone && q.pConst?.isNone then return ← atom e
      let r := p.pMul q
      let h ← linear (mons [p, q]) fun mk => do mkEq (iMul (p.pExprWith mk) (q.pExprWith mk)) (r.pExprWith mk)
      return (r, mkAppN (mkConst ``nat_mul) #[a, b, ← polyE p, ← polyE q, ← polyE r, h1, h2, h])
    | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      let (p, h1) ← fnf a; let (q, h2) ← fnf b
      let r := p.pAdd (q.pSmul (-1))
      let some (lo, _) ← interval r | return ← atom e
      if lo < 0 then return ← atom e
      let hl ← linear (mons [p, q]) (fun mk => iLe (q.pExprWith mk) (p.pExprWith mk)) (some ⟨r, true, 0⟩)
      let h ← linear (mons [p, q]) fun mk => do mkEq (iSub (p.pExprWith mk) (q.pExprWith mk)) (r.pExprWith mk)
      return (r, mkAppN (mkConst ``nat_sub) #[a, b, ← polyE p, ← polyE q, ← polyE r, h1, h2, hl, h])
    | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      let some m ← lit? b | return ← atom e
      if m == 0 then return ← atom e
      let (p, h1) ← fnf a
      let (q, h) ← divP p m
      let hm := mkExpectedPropHint (← mkEqRefl (iLit m)) (← mkEq (castE b) (iLit m))
      return (q, mkAppN (mkConst ``nat_div) #[a, b, ← polyE p, iLit m, ← polyE q, h1, hm, h])
    | (``HMod.hMod, #[_, _, _, _, a, b]) =>
      let some m ← lit? b | return ← atom e
      if m == 0 then return ← atom e
      let (p, h1) ← fnf a
      let (q, h) ← divP p m
      let r := p.pAdd (q.pSmul (-(m : Int)))
      let h' ← linear (mons [p, q]) fun mk => do mkEq (iSub (p.pExprWith mk) (iMul (iLit m) (q.pExprWith mk))) (r.pExprWith mk)
      let hm := mkExpectedPropHint (← mkEqRefl (iLit m)) (← mkEq (castE b) (iLit m))
      return (r, mkAppN (mkConst ``nat_mod) #[a, b, ← polyE p, iLit m, ← polyE q, ← polyE r, h1, hm, h, h'])
    | (``HShiftRight.hShiftRight, #[_, _, _, _, a, b]) =>
      let some k ← lit? b | return ← atom e
      let e' ← mkAppM ``HDiv.hDiv #[a, mkNatLit (2 ^ k)]
      let (p, h) ← fnf e'
      let h0 := mkExpectedPropHint (← mkAppM ``Nat.shiftRight_eq_div_pow #[a, b]) (← mkEq e e')
      return (p, ← mkEqTrans (← mkCongrArg (mkApp2 (mkConst ``Nat.cast [0]) intTy (mkConst ``instNatCastInt)) h0) h)
    | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, b]) =>
      let some k ← lit? b | return ← atom e
      let e' ← mkAppM ``HMul.hMul #[a, mkNatLit (2 ^ k)]
      let (p, h) ← fnf e'
      let h0 := mkExpectedPropHint (← mkAppM ``Nat.shiftLeft_eq #[a, b]) (← mkEq e e')
      return (p, ← mkEqTrans (← mkCongrArg (mkApp2 (mkConst ``Nat.cast [0]) intTy (mkConst ``instNatCastInt)) h0) h)
    | (``HXor.hXor, #[_, _, _, _, a, b]) =>
      let (a, b, flip) := if (litN? a).isSome then (b, a, true) else (a, b, false)
      let some m := litN? b | return ← atom e
      if flip then return ← atom e
      let k := (m + 1).log2
      if m == 0 || 2 ^ k != m + 1 then return ← atom e
      let (p, h1) ← fnf a
      let some (_, hi) ← interval p | return ← atom e
      if hi > m then return ← atom e
      let r := (Poly.const m).pAdd (p.pSmul (-1))
      let K := iLit (2 ^ k : Nat)
      let hK := mkExpectedPropHint (← mkEqRefl K) (← mkEq K (castE (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit k])))
      let hl ← linear (mons [p]) (fun mk => mkAppM ``LT.lt #[p.pExprWith mk, K]) (some ⟨p, false, m⟩)
      let hz ← linear (mons [p]) fun mk => do mkEq (iSub (iSub K (iLit 1)) (p.pExprWith mk)) (r.pExprWith mk)
      return (r, mkAppN (mkConst ``nat_xor_ones) #[a, b, mkNatLit k, ← polyE p, ← polyE r, K, h1, tR, hK, hl, hz])
    | _ => atom e

/-! ## The leaf rule -/
open Auto in
/-- Whether a term is computed from a product of words, itself or through the names of values. -/
partial def wide (names : Std.HashMap Expr (Expr × Expr)) (e : Expr) : Bool :=
  (e.find? fun t => t.isAppOf ``V.mulhu || t.isAppOf ``V.mul).isSome || (names.toList.any fun (x, v, _) => e.containsFVar x.fvarId! && wide (names.erase x) v)

/-- The other summands of a sum of words that has `y` as one of its summands. -/
partial def others (e : Expr) (y : Poly) : FM (Option (List Expr)) := do
  let .app (.app (.const ``V.add _) a) b := e.consumeMData | return none
  for (u, v) in [(a, b), (b, a)] do
    if (← fnf u).1 == y then return some [v]
  for (u, v) in [(a, b), (b, a)] do
    if let some r ← others u y then return some (v :: r)
  return none

/-- What a fact `a = b` or `a ≠ b` says about the quotients in the normal forms of `a` and `b`, if `a` is a sum of `b`, a word and perhaps
a carry. If they are equal, the carry out is the carry in, and the quotient with the smallest divisor is replaced, since a quotient of the
others is one quotient again. If they differ, the word and the carry have no carry of their own. -/
def pinOf (a b : Expr) (eq : Bool) (h : Expr) : FM Unit := do
  for (a, b, h) in [(a, b, h), (b, a, ← mkAppM (if eq then ``Eq.symm else ``Ne.symm) #[h])] do
    let (y, hb) ← fnf b
    let some rest ← others a y | continue
    let bounded (e : Expr) : FM (Expr × Nat × Expr) := do
      let some (n, h) ← (← get).upper e | throwError "no bound"
      return (e, n, h)
    let rest ← rest.mapM bounded
    -- the word first, then what is at most one
    let zero := mkNatLit 0
    let ((u, n, hu), (v, _, hv)) ← match rest with
      | [x] => pure (x, (zero, 1, mkExpectedPropHint (mkApp (mkConst ``Nat.zero_le) (mkNatLit 1)) (mkNatLE zero (mkNatLit 1))))
      | [x, y] => if y.2.1 == 1 then pure (x, y) else if x.2.1 == 1 then pure (y, x) else continue
      | _ => continue
    let some (n1, ha1) ← (← get).upper a | continue
    let some (n2, hb1) ← (← get).upper b | continue
    let (x, ha) ← fnf a
    let (s, hs) ← fnf u
    let (c, hc) ← fnf v
    -- the word size of the run
    let W : Nat := 4294967296
    unless n < W && n1 < W && n2 < W do continue
    let D := (s.pAdd c).pAdd (y.pAdd (x.pSmul (-1)))
    unless D.all fun (k, _) => k % (W : Int) == 0 do continue
    let Q : Poly := D.map fun (k, m) => (k / (W : Int), m)
    let WE := iLit W
    let xE ← polyE x; let yE ← polyE y; let sE ← polyE s; let cE ← polyE c; let QE ← polyE Q
    let e ← identity (← mkEq (iSub xE yE) (iSub (iAdd sE cE) (iMul WE QE)))
    let less (n : Nat) : MetaM Expr := do mkDecideProof (← mkAppM ``LT.lt #[castE (mkNatLit n), WE])
    let E ← if eq then pure (Q.pAdd (c.pSmul (-1))) else pure (← divP (s.pAdd c) W).1
    let EE ← polyE E
    let sides := #[a, b, u, v, mkNatLit n1, mkNatLit n2, mkNatLit n, xE, yE, sE, cE, WE, QE, EE, ha, hb, hs, hc, h, ha1, hb1, hu, hv,
      ← less n1, ← less n2, ← less n, e]
    let hE ← if eq then pure (mkAppN (mkConst ``carry_eq) (sides.push (← identity (← mkEq (iSub QE cE) EE))))
      else do
        let r := s.pAdd c
        let (_, h1) ← divP r W
        let h0 ← identity (← mkEq (iAdd sE cE) (← polyE r))
        pure (mkAppN (mkConst ``carry_ne) (sides.push (mkAppN (mkConst ``fl_cong) #[iAdd sE cE, ← polyE r, WE, EE, h0, h1])))
    let atoms := (← get).atoms
    let mut best : Option (Nat × Nat × Int) := none
    for (k, m) in E do
      let some (_, d) := (if m.size == 1 then atoms[m[0]!]!.floor else none) | continue
      if k.natAbs != 1 then continue
      let i := m[0]!
      if best.all fun (j, d', _) => if eq then d < d' || (d == d' && i > j) else i > j then best := some (i, d, k)
    let some (i, _, k) := best | continue
    let v := (E.filter (·.2 != #[i])).pSmul (-k)
    let ae := atoms[i]!.e
    let hv ← identity (← mkEq ae (iAdd (← polyE v) (iMul (iLit k) EE)))
    let hv := mkAppN (mkConst ``pin_of) #[ae, ← polyE v, EE, iLit k, hE, hv]
    modify fun s => { s with pins := s.pins.insert i (v, hv) }
    return

/-- Look for facts of the path that relate quotients. -/
def findPins (facts : Array (Expr × Expr)) : FM Unit := do
  for (t, h) in facts do
    try
      match t.consumeMData.getAppFnArgs with
      | (``Eq, #[.const ``Nat _, a, b]) => pinOf a b true h
      | (``Ne, #[.const ``Nat _, a, b]) => pinOf a b false h
      | (``Not, #[p]) =>
        let some (.const ``Nat _, a, b) := p.consumeMData.app3? ``Eq | continue
        pinOf a b false h
      | _ => continue
    catch ex => trace[RV2Lean.floor] "contract_floor: no relation: {ex.toMessageData}"

/-- The unknowns that are quotients, for the trace. -/
def unknowns : FM MessageData := do
  let mut out := m!"unknowns:"
  let atoms := (← get).atoms
  for a in atoms, i in [0:atoms.size] do
    match a.floor with
    | some (r, d) => out := out ++ m!"\n{i} in [{a.lo}, {a.hi}] = {repr r} / {d}"
    | none => out := out ++ m!"\n{i} in [{a.lo}, {a.hi}] = {a.e}"
  return out

/-- Prove an equation between numbers: both sides have one normal form, perhaps after the facts of the path have related some quotients. -/
def close (goal : Expr) (facts : Array (Expr × Expr)) : FM (Option Expr) := do
  let some (_, a, b) := goal.app3? ``Eq | return none
  let same : FM (Option Expr) := do
    let (x, h1) ← fnf a; let (y, h2) ← fnf b
    if x == y then return some (← mkAppM ``eq_num #[h1, h2])
    trace[RV2Lean.floor] "contract_floor: two normal forms\n{repr x}\n{repr y}\n{← unknowns}"
    return none
  if let some h ← same then return some h
  if (← get).looked then return none
  findPins facts
  modify fun s => { s with looked := true, cache := {} }
  trace[RV2Lean.floor] "contract_floor: quotients fixed by the facts: {repr ((← get).pins.toList.map fun (i, p, _) => (i, p))}"
  if (← get).pins.isEmpty then return none
  same

end RV2Lean.Contract.Floor
