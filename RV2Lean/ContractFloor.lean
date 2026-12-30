import RV2Lean.ContractTactic
/-!
Sums, products, quotients and remainders by constants, in one normal form: a polynomial over the integers whose
unknowns are the inputs and quotients `p / m` with `p` in normal form and coefficients below `m`. Arithmetic on several
words with carries, and division by multiplication with a rounded inverse, become equal terms that way: a carry
`V.sltu (V.add a b) b` is the quotient of `a + b` by `2 ^ 32`, `V.mul` and `V.mulhu` are remainder and quotient of one product, and a
quotient of a quotient is one quotient. ARM2Lean and CortexM2Lean use the same normal form.
-/
namespace RV2Lean.Contract.Floor
open Lean Meta

theorem fl_split {e m h r : Int} (hm : m ≠ 0) (he : e = m * h + r) : e / m = h + r / m := by
  subst he; rw [Int.add_comm (m * h), Int.add_mul_ediv_left _ _ hm, Int.add_comm]
theorem fl_flat {f u a v m e : Int} (ha : 0 < a) (hf : f = u / a) (he : e = f + v) (t s : Int) (ht : t = u + a * v) (hs : s = a * m) :
    e / m = t / s := by
  subst hf he ht hs
  rw [← Int.ediv_ediv_of_nonneg (by omega), Int.add_mul_ediv_left _ _ (by omega)]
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
/-- A comparison as a number. -/
theorem le_num {p : Prop} [Decidable p] {a b : Nat} {x y A B k D q z : Int} (ha : (a : Int) = A) (hb : (b : Int) = B) (hp : p = (x ≤ y)) (hk : 0 < k)
    (h1 : -k ≤ y - x) (h2 : y - x < k) (hD : y - x = D) (hq : D / k = q) (h : B + (A - B) * (q + 1) = z) : ((if p then a else b : Nat) : Int) = z := by
  subst hD hq h ha hb hp
  by_cases h : x ≤ y
  · rw [ite_eq_left h, show (y - x) / k = 0 from Int.ediv_eq_zero_of_lt (by omega) h2]; omega
  · rw [ite_eq_right h, show (y - x) / k = -1 from by
      have : (y - x) / k < 0 := Int.ediv_lt_of_lt_mul hk (by omega)
      have : -1 ≤ (y - x) / k := (Int.le_ediv_iff_mul_le hk).2 (by omega)
      omega]; simp
theorem mul_rng {a b A B : Int} (h1 : 0 ≤ a) (h2 : a ≤ A) (h3 : 0 ≤ b) (h4 : b ≤ B) : 0 ≤ a * b ∧ a * b ≤ A * B :=
  ⟨Int.mul_nonneg h1 h3, Int.le_trans (Int.mul_le_mul_of_nonneg_left h4 h1) (Int.mul_le_mul_of_nonneg_right h2 (Int.le_trans h3 h4))⟩
theorem nat_le_int {a b : Nat} {x y : Int} (ha : (a : Int) = x) (hb : (b : Int) = y) : (a ≤ b) = (x ≤ y) := by subst ha hb; simp
theorem nat_lt_int {a b : Nat} {x y : Int} (ha : (a : Int) = x) (hb : (b : Int) = y) : (a < b) = (x < y) := by subst ha hb; simp
theorem nat_eq_int {a b : Nat} {x y : Int} (ha : (a : Int) = x) (hb : (b : Int) = y) : (a = b) = (x = y) := by subst ha hb; apply propext; omega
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
theorem sltu_num (a b : Nat) : V.sltu a b = if a < b then 1 else 0 := by unfold V.sltu V.ltu; rfl
theorem lt_hi {x m n : Nat} (h : x < m) (e : Nat.beq (n + 1) m = true) : x ≤ n := by
  have := Nat.eq_of_beq_eq_true e; omega
theorem eq_num {a b : Nat} {x : Int} (ha : (a : Int) = x) (hb : (b : Int) = x) : a = b := by omega
theorem not_le' (x y : Int) : (¬ (x ≤ y)) = (y + 1 ≤ x) := by apply propext; omega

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
  /-- what a name stands for, with the equation -/
  names : Std.HashMap Expr (Expr × Expr) := {}
  /-- bounds of a number that is not known otherwise -/
  upper : Expr → MetaM (Option (Nat × Expr)) := fun _ => return none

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

/-- Linear arithmetic where each product in `mons` is an unknown of its own. `f` states the goal from their values. -/
def linear (mons : Array Mon) (f : (Mon → Expr) → MetaM Expr) (facts : Bool := false) : FM Expr := do
  let s ← get
  let mut floors := #[]
  if facts then
    let mut seen : Std.HashSet Mon := {}
    let mut todo := mons
    while !todo.isEmpty do
      let m := todo.back!; todo := todo.pop
      if m.size != 1 || seen.contains m then continue
      seen := seen.insert m
      if let some (r, d) := s.atoms[m[0]!]!.floor then
        floors := floors.push (m, r, d); todo := todo ++ r.map (·.2)
  let mons := mons ++ floors.flatMap fun (_, r, _) => r.map (·.2)
  let mons := mons.foldl (fun (a : Array Mon) m => if m.isEmpty || a.contains m then a else a.push m) #[]
  let act (m : Mon) := monE (fun i => s.atoms[i]!.e) m
  let decls := mons.map fun _ => (`x, fun (_ : Array Expr) => (pure intTy : FM Expr))
  let pf ← withLocalDeclsD decls fun xs => do
    let mk (m : Mon) : Expr := match mons.findIdx? (· == m) with | some i => xs[i]! | none => iLit 1
    let goal ← f mk
    let mut hs := #[]
    let mut hargs := #[]
    if facts then
      for m in mons do
        let (lo, hi, h1, h2) ← rng m
        let x := mk m
        hs := hs.push (← iLe (iLit lo) x); hargs := hargs.push h1
        if let some hi := hi then hs := hs.push (← iLe x (iLit hi)); hargs := hargs.push h2
    for (m, r, d) in floors do
      let x := mk m; let re := r.pExprWith mk; let dE := iLit d
      hs := hs.push (mkAnd (← iLe (iMul dE x) re) (← mkAppM ``LT.lt #[re, iAdd (iMul dE x) dE]))
      let fe := act m
      hargs := hargs.push (mkAppN (mkConst ``fl_fact) #[r.pExprWith act, dE, fe, ← mkDecideProof (← mkAppM ``LT.lt #[iLit 0, dE]), ← mkEqRefl fe])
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
  /-- Range of a product, with proofs. -/
  rng (m : Mon) : FM (Int × Option Int × Expr × Expr) := do
    let s ← get
    let a := s.atoms[m[0]!]!
    let mut e := a.e; let mut lo := a.lo; let mut hi := a.hi; let mut h1 := a.hlo; let mut h2 := a.hhi
    for i in m.toList.drop 1 do
      let b := s.atoms[i]!
      match hi, b.hi with
      | some A, some B =>
        if lo < 0 || b.lo < 0 then throwError "range"
        let zero (l : Int) (x h : Expr) : MetaM Expr := do
          if l == 0 then return h else mkAppM ``Int.le_trans #[← mkDecideProof (← iLe (iLit 0) (iLit l)), h] >>= fun p => do mkExpectedTypeHint p (← iLe (iLit 0) x)
        let h ← mkAppM ``mul_rng #[← zero lo e h1, h2, ← zero b.lo b.e b.hlo, b.hhi]
        e := iMul e b.e
        lo := 0; hi := some (A * B)
        h1 ← mkAppM ``And.left #[h]
        h2 := mkExpectedPropHint (← mkAppM ``And.right #[h]) (← iLe e (iLit (A * B)))
      | _, _ => throwError "range"
    return (lo, hi, h1, h2)

/-- Interval of a polynomial. A quotient and what it is the quotient of are taken together. -/
partial def interval (p : Poly) (fuel : Nat := 1) : FM (Option (Int × Int)) := do
  let mut best := match ← interval0 p, ← relaxed p with
    | some (a, b), some (c, d) => some (max a c, min b d)
    | some r, none | none, some r => some r
    | none, none => none
  if fuel == 0 then return best
  for (c, m) in p do
    if m.size != 1 then continue
    let some (r, d) := (← get).atoms[m[0]!]!.floor | continue
    let dI : Int := d
    if c % dI != 0 then continue
    let k := -(c / dI)
    -- `k (r - d f)`
    let q := (p.filter (·.2 != m)).pAdd (r.pSmul (-k))
    if q.size + 1 ≥ p.size + r.size then continue
    if let some (lo, hi) ← interval q (fuel - 1) then
      let (l, h) := if k > 0 then (lo, hi + k * (dI - 1)) else (lo + k * (dI - 1), hi)
      best := match best with | some (a, b) => some (max a l, min b h) | none => some (l, h)
  return best
where
 /-- All quotients `f = r / d` as `r / d` minus something in `[0, 1 - 1/d]`. -/
 relaxed (p : Poly) : FM (Option (Int × Int)) := do
  let s ← get
  let mut cur : Array (Rat × Mon) := p.map fun (c, m) => ((c : Rat), m)
  let mut lo : Rat := 0; let mut hi : Rat := 0
  -- an unknown only depends on earlier ones
  let mut n := s.atoms.size
  let mut any := false
  while n > 0 do
    n := n - 1
    let some (r, d) := s.atoms[n]!.floor | continue
    let c := cur.foldl (fun (x : Rat) (y : Rat × Mon) => if y.2 == #[n] then x + y.1 else x) 0
    if c == 0 then continue
    any := true
    cur := cur.filter (·.2 != #[n])
    let mut m : Std.HashMap Mon Rat := {}
    for (x, y) in cur do m := m.insert y (m.getD y 0 + x)
    for (x, y) in r do m := m.insert y (m.getD y 0 + c * x / d)
    cur := (m.toArray.filter (·.2 != 0)).map fun (a, b) => (b, a)
    let w : Rat := 1 - 1 / d
    if c > 0 then lo := lo - c * w else hi := hi - c * w
  if !any then return none
  for (c, m) in cur do
    let mut l : Int := 1; let mut h : Int := 1
    for i in m do
      let a := s.atoms[i]!
      let some b := a.hi | return none
      if m.size > 1 && a.lo < 0 then return none
      if m.size == 1 then l := a.lo; h := b else l := 0; h := h * b
    if c ≥ 0 then lo := lo + c * l; hi := hi + c * h else lo := lo + c * h; hi := hi + c * l
  return some (lo.ceil, hi.floor)
 interval0 (p : Poly) : FM (Option (Int × Int)) := do
  let s ← get
  let mut lo := 0; let mut hi := 0
  for (c, m) in p do
    let mut l : Int := 1; let mut h : Int := 1
    for i in m do
      let a := s.atoms[i]!
      let some b := a.hi | return none
      if m.size > 1 && a.lo < 0 then return none
      if m.size == 1 then l := a.lo; h := b
      else l := 0; h := h * b
    if c ≥ 0 then lo := lo + c * l; hi := hi + c * h else lo := lo + c * h; hi := hi + c * l
  return some (lo, hi)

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
  -- division by a rounded inverse
  if !p.isEmpty then
    let g := p.foldl (fun g (c, _) => Int.gcd g c) 0
    if g > 1 && g < m && Nat.gcd g m == 1 then
      let y := p.map fun (c, n) => (c / (g : Int), n)
      if let some (lo, hi) := ← interval y then
        if lo ≥ 0 then
          let d := (m + g - 1) / g
          -- (g y) / m = y / d
          let ok (d : Nat) : Bool := d > 1 && g * d ≥ m && (g * d - m) * hi.toNat < m
          for d in [d, d - 1] do
            if ok d then
              try
                let ye ← polyE y
                let dE := iLit d
                -- one unknown
                let (one, args) ← withLocalDeclD `y intTy fun x => do
                  let h1 ← iLe (iLit 0) x; let h2 ← iLe x (iLit hi)
                  let goal := mkForall `h .default h1 (mkForall `h .default h2 (← mkEq (iDiv (iMul (iLit g) x) mE) (iDiv x dE)))
                  let mv ← mkFreshExprMVar goal
                  let (_, gg) ← mv.mvarId!.introN 2
                  unless ← linear.omegaRun gg do throwError "inverse"
                  return (← mkLambdaFVars #[x] (← instantiateMVars mv), ())
                let _ := args
                let hr0 ← linear (mons [y]) (fun mk => iLe (iLit 0) (y.pExprWith mk)) true
                let hr1 ← linear (mons [y]) (fun mk => iLe (y.pExprWith mk) (iLit hi)) true
                let he ← linear (mons [y]) (fun mk => mkEq (p.pExprWith mk) (iMul (iLit g) (y.pExprWith mk)))
                let h1 := mkApp3 one ye hr0 hr1
                let (q, h2) ← divP y d (fuel - 1)
                let h := mkAppN (mkConst ``fl_cong) #[pe, iMul (iLit g) ye, mE, iDiv ye dE, he, h1]
                return ← fin q (← mkEqTrans h h2)
              catch _ => pure ()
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
        let h0 ← linear (mons [r']) (fun mk => iLe (iLit 0) (r'.pExprWith mk)) true
        let h1 ← linear (mons [r']) (fun mk => mkAppM ``LT.lt #[r'.pExprWith mk, mE]) true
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
            let l1 ← linear (mons [r]) (fun mk => iLe (iLit (lo' * mI)) (r.pExprWith mk)) true
            let l2 ← linear (mons [r]) (fun mk => mkAppM ``LT.lt #[r.pExprWith mk, iLit ((hi' + 1) * mI)]) true
            let pos ← mkDecideProof (← mkAppM ``LT.lt #[iLit 0, mE])
            let h1 := mkAppN (mkConst ``fl_lo) #[re, mE, iLit lo', pos, mkExpectedPropHint l1 (← iLe (iMul (iLit lo') mE) re)]
            let h2 := mkAppN (mkConst ``fl_hi) #[re, mE, iLit hi', pos, mkExpectedPropHint l2 (← mkAppM ``LT.lt #[re, iMul (iAdd (iLit hi') (iLit 1)) mE])]
            pure (lo', some hi', h1, h2)
          | none => throwError "range of {re}"
        newAtom { e, lo, hi, hlo := h1, hhi := h2, floor := some (r, m) }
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

def tR : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)

/-- Normal form of a number, with the proof of `↑e = p`. -/
partial def fnf (e : Expr) : FM (Poly × Expr) := do
  let e := e.consumeMData
  if let some r := (← get).cache[e]? then return r
  let r ← go e
  let r := (r.1, mkExpectedPropHint r.2 (← mkEq (castE e) (← polyE r.1)))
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
      let e' ← mkAppM ``ite #[Auto.ltN a b, mkNatLit 1, mkNatLit 0]
      let (p, h) ← fnf e'
      return (p, ← mkEqTrans (← mkCongrArg (mkApp2 (mkConst ``Nat.cast [0]) intTy (mkConst ``instNatCastInt)) (mkApp2 (mkConst ``sltu_num) a b)) h)
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      let (p, h1) ← fnf a; let (q, h2) ← fnf b
      let r := p.pAdd q
      let h ← linear (mons [p, q]) fun mk => do mkEq (iAdd (p.pExprWith mk) (q.pExprWith mk)) (r.pExprWith mk)
      return (r, mkAppN (mkConst ``nat_add) #[a, b, ← polyE p, ← polyE q, ← polyE r, h1, h2, h])
    | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      let (p, h1) ← fnf a; let (q, h2) ← fnf b
      let r := p.pMul q
      let ty ← mkEq (iMul (← polyE p) (← polyE q)) (← polyE r)
      let h ← if p.pConst?.isSome || q.pConst?.isSome then
          linear (mons [p, q]) fun mk => do mkEq (iMul (p.pExprWith mk) (q.pExprWith mk)) (r.pExprWith mk)
        else ring ty
      return (r, mkAppN (mkConst ``nat_mul) #[a, b, ← polyE p, ← polyE q, ← polyE r, h1, h2, h])
    | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      let (p, h1) ← fnf a; let (q, h2) ← fnf b
      let r := p.pAdd (q.pSmul (-1))
      let some (lo, _) ← interval r | return ← atom e
      if lo < 0 then return ← atom e
      let hl ← linear (mons [p, q]) (fun mk => iLe (q.pExprWith mk) (p.pExprWith mk)) true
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
      let hl ← linear (mons [p]) (fun mk => mkAppM ``LT.lt #[p.pExprWith mk, K]) true
      let hz ← linear (mons [p]) fun mk => do mkEq (iSub (iSub K (iLit 1)) (p.pExprWith mk)) (r.pExprWith mk)
      return (r, mkAppN (mkConst ``nat_xor_ones) #[a, b, mkNatLit k, ← polyE p, ← polyE r, K, h1, tR, hK, hl, hz])
    | (``ite, #[_, c, inst, a, b]) =>
      let some (x, y, hc) ← (try cmp? c catch _ => pure none) | return ← atom e
      let (p, h1) ← fnf a; let (q, h2) ← fnf b
      let D := y.pAdd (x.pSmul (-1))
      let some (lo, hi) ← interval D | return ← atom e
      let some k := [16, 32, 64, 128].find? fun k => -(2 ^ k : Int) ≤ lo && hi < 2 ^ k | return ← atom e
      let kE := iLit (2 ^ k)
      let (d, hq) ← divP D (2 ^ k)
      let diff := p.pAdd (q.pSmul (-1))
      if diff.pConst?.isNone && d.pConst?.isNone then return ← atom e
      let r := q.pAdd (diff.pMul (d.pAdd (Poly.const 1)))
      let l1 ← linear (mons [x, y]) (fun mk => do iLe (iLit (-(2 ^ k))) (iSub (y.pExprWith mk) (x.pExprWith mk))) true
      let l2 ← linear (mons [x, y]) (fun mk => do mkAppM ``LT.lt #[iSub (y.pExprWith mk) (x.pExprWith mk), kE]) true
      let hD ← linear (mons [x, y]) fun mk => do mkEq (iSub (y.pExprWith mk) (x.pExprWith mk)) (D.pExprWith mk)
      let stmt (mk : Mon → Expr) := mkEq (iAdd (q.pExprWith mk) (iMul (iSub (p.pExprWith mk) (q.pExprWith mk)) (iAdd (d.pExprWith mk) (iLit 1)))) (r.pExprWith mk)
      let s ← get
      let h ← if p.pConst?.isSome && q.pConst?.isSome || d.pConst?.isSome then linear (mons [p, q, d]) stmt else ring (← stmt (monE fun i => s.atoms[i]!.e))
      return (r, mkAppN (mkConst ``le_num) #[c, inst, a, b, ← polyE x, ← polyE y, ← polyE p, ← polyE q, kE, ← polyE D, ← polyE d, ← polyE r, h1, h2, hc,
        ← mkDecideProof (← mkAppM ``LT.lt #[iLit 0, kE]), l1, l2, hD, hq, h])
    | _ => atom e
  ring (ty : Expr) : MetaM Expr := do
    let m ← mkFreshExprMVar ty
    let (gs, _) ← Lean.Elab.runTactic m.mvarId! (← `(tactic| grind))
    unless gs.isEmpty do throwError "ring"
    instantiateMVars m
  /-- `c = (x ≤ y)` in normal form. -/
  cmp? (c : Expr) : FM (Option (Poly × Poly × Expr)) := do
    let c := c.consumeMData
    match c.getAppFnArgs with
    | (``LE.le, #[.const ``Nat _, _, a, b]) =>
      let (x, h1) ← fnf a; let (y, h2) ← fnf b
      return some (x, y, ← mkAppM ``nat_le_int #[h1, h2])
    | (``LT.lt, #[.const ``Nat _, _, a, b]) =>
      let (x, h1) ← fnf a; let (y, h2) ← fnf b
      let x' := x.pAdd (Poly.const 1)
      let h ← mkAppM ``nat_lt_int #[h1, h2]
      let hl ← linear (mons [x]) fun mk => do mkEq (iAdd (x.pExprWith mk) (iLit 1)) (x'.pExprWith mk)
      let f ← withLocalDeclD `x intTy fun z => do mkLambdaFVars #[z] (← iLe z (← polyE y))
      let h' := mkExpectedPropHint (← mkCongrArg f hl) (← mkEq (← mkAppM ``LT.lt #[← polyE x, ← polyE y]) (← iLe (← polyE x') (← polyE y)))
      return some (x', y, ← mkEqTrans h h')
    | (``Not, #[p]) =>
      let some (x, y, h) ← cmp? p | return none
      let y' := y.pAdd (Poly.const 1)
      let h1 ← mkCongrArg (mkConst ``Not) h
      let h2 := mkApp2 (mkConst ``not_le') (← polyE x) (← polyE y)
      let hl ← linear (mons [y]) fun mk => do mkEq (iAdd (y.pExprWith mk) (iLit 1)) (y'.pExprWith mk)
      let f ← withLocalDeclD `x intTy fun z => do mkLambdaFVars #[z] (← iLe z (← polyE x))
      let h3 := mkExpectedPropHint (← mkCongrArg f hl) (← mkEq (← iLe (iAdd (← polyE y) (iLit 1)) (← polyE x)) (← iLe (← polyE y') (← polyE x)))
      return some (y', x, ← mkEqTrans h1 (← mkEqTrans h2 h3))
    | _ => return none

/-! ## The leaf rule -/
open Auto in
/-- Whether a term is computed from the high word of a product, itself or through the names of values. -/
partial def wide (names : Std.HashMap Expr (Expr × Expr)) (e : Expr) : Bool :=
  (e.find? fun t => t.isAppOf ``V.mulhu).isSome || (names.toList.any fun (x, v, _) => e.containsFVar x.fvarId! && wide (names.erase x) v)

/-- A comparison of numbers in normal form, stated from the values of the unknowns, with its proof from one of the comparison. -/
structure Fact where
  state : (Mon → Expr) → MetaM Expr
  ps : List Poly
  /-- the normal form is equal to the statement -/
  pf : Expr

partial def factOf (t : Expr) : FM (Option Fact) := do
  match t.consumeMData.getAppFnArgs with
  | (``Eq, #[.const ``Nat _, a, b]) =>
    let (x, h1) ← fnf a; let (y, h2) ← fnf b
    return some ⟨fun mk => mkEq (x.pExprWith mk) (y.pExprWith mk), [x, y], ← mkAppM ``nat_eq_int #[h1, h2]⟩
  | (``Ne, #[.const ``Nat _, a, b]) =>
    let (x, h1) ← fnf a; let (y, h2) ← fnf b
    let h ← mkCongrArg (mkConst ``Not) (← mkAppM ``nat_eq_int #[h1, h2])
    return some ⟨fun mk => return mkNot (← mkEq (x.pExprWith mk) (y.pExprWith mk)), [x, y], h⟩
  | (``Not, #[p]) =>
    let some f ← factOf p | return none
    return some ⟨fun mk => return mkNot (← f.state mk), f.ps, ← mkCongrArg (mkConst ``Not) f.pf⟩
  | (``LE.le, #[.const ``Nat _, _, a, b]) =>
    let (x, h1) ← fnf a; let (y, h2) ← fnf b
    return some ⟨fun mk => iLe (x.pExprWith mk) (y.pExprWith mk), [x, y], ← mkAppM ``nat_le_int #[h1, h2]⟩
  | (``LT.lt, #[.const ``Nat _, _, a, b]) =>
    let (x, h1) ← fnf a; let (y, h2) ← fnf b
    return some ⟨fun mk => mkAppM ``LT.lt #[x.pExprWith mk, y.pExprWith mk], [x, y], ← mkAppM ``nat_lt_int #[h1, h2]⟩
  | _ => return none

/-- Prove an equation between numbers: both sides have one normal form, or the path facts make them equal. -/
def close (goal : Expr) (facts : Array (Expr × Expr)) : FM (Option Expr) := do
  let some (_, a, b) := goal.app3? ``Eq | return none
  let (x, h1) ← fnf a; let (y, h2) ← fnf b
  if x == y then return some (← mkAppM ``eq_num #[h1, h2])
  let mut fs : Array (Fact × Expr) := #[]
  for (t, h) in facts do
    if let some f ← factOf t then fs := fs.push (f, h)
  let h ← linear (mons ([x, y] ++ (fs.toList.flatMap (·.1.ps)))) (facts := true) fun mk => do
    let g ← mkEq (x.pExprWith mk) (y.pExprWith mk)
    fs.foldrM (init := g) fun (f, _) g => return .forallE `h (← f.state mk) g .default
  let args ← fs.mapM fun (f, h) => mkEqMP f.pf h
  let h := mkAppN h args
  return some (← mkEqMPR (← mkAppM ``nat_eq_int #[h1, h2]) h)

end RV2Lean.Contract.Floor
