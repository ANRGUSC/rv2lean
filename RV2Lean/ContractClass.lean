import RV2Lean.ContractTactic

/-! # Statements about several bytes, by the few values that matter of each

A statement about four unknown bytes has 2^32 cases. Often each byte only matters through a few numbers computed from it
alone: the step of a scale it falls into, two bits of a digit, whether it is valid. Then the kernel checks, over the 256
values of each byte, which combinations of these numbers it can give, and checks the statement once for every choice of
one combination per byte.

Numbers that mix bytes, such as a word packed by shifts and ORs or a sum of digits with weights, are first taken apart
into bit fields, until each field comes from one byte. Nothing here names a function, and the limit on the number of
cases is the one of `contract_table`. -/
namespace RV2Lean.Contract.N

/-- `w` bits of `x` from bit `lo` up. -/
def fld (x lo w : Nat) : Nat := x / 2 ^ lo % 2 ^ w

theorem fld_bit (x lo w i : Nat) : (fld x lo w).testBit i = (decide (i < w) && x.testBit (lo + i)) := by
  unfold fld; rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]
theorem fld_none (x lo : Nat) : fld x lo 0 = 0 := by unfold fld; rw [Nat.pow_zero, Nat.mod_one]
/-- A number is its own lowest field, if that is wide enough. -/
theorem fld_all {x t m w : Nat} (h : x < m) (l : m = 2 ^ w) (e : fld x 0 w = t) : x = t := by
  subst l; rw [← e]; unfold fld; rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt h]
/-- Bits of a word: only the lowest `w` count. -/
theorem fld_word {x t w : Nat} (e : fld x 0 w = t) : BitVec.ofNat w x = BitVec.ofNat w t := by
  subst e; refine BitVec.eq_of_toNat_eq ?_
  unfold fld; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.pow_zero, Nat.div_one, Nat.mod_mod]
theorem fld_or {p q a b lo w : Nat} (h : fld p lo w = a) (k : fld q lo w = b) : fld (V.or p q) lo w = V.or a b := by
  subst h k
  refine Nat.eq_of_testBit_eq fun i => ?_
  unfold V.or
  simp only [fld_bit, Nat.testBit_or]
  cases decide (i < w) <;> simp
theorem fld_and {p q a b lo w : Nat} (h : fld p lo w = a) (k : fld q lo w = b) : fld (V.and p q) lo w = V.and a b := by
  subst h k
  refine Nat.eq_of_testBit_eq fun i => ?_
  unfold V.and
  simp only [fld_bit, Nat.testBit_and]
  cases decide (i < w) <;> simp
theorem fld_xor {p q a b lo w : Nat} (h : fld p lo w = a) (k : fld q lo w = b) : fld (V.xor p q) lo w = V.xor a b := by
  subst h k
  refine Nat.eq_of_testBit_eq fun i => ?_
  unfold V.xor
  simp only [fld_bit, Nat.testBit_xor]
  cases decide (i < w) <;> simp
theorem fld_mod {x m n lo w v t : Nat} (hm : m = 2 ^ n) (hv : v = min w (n - lo)) (h : fld x lo v = t) :
    fld (x % m) lo w = t := by
  subst hm hv h
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [fld_bit, Nat.testBit_mod_two_pow]
  rw [← Bool.and_assoc, ← Bool.decide_and]
  congr 2
  exact propext (by omega)
theorem fld_div {x m n lo w v t : Nat} (hm : m = 2 ^ n) (hv : v = lo + n) (h : fld x v w = t) :
    fld (x / m) lo w = t := by
  subst hm hv h
  unfold fld; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_comm n lo]
/-- A field above the shift. -/
theorem fld_mul_high {x m n lo w v t : Nat} (hm : m = 2 ^ n) (hv : lo = v + n) (h : fld x v w = t) :
    fld (x * m) lo w = t := by
  subst hm hv h
  unfold fld; rw [Nat.pow_add, Nat.mul_comm (2 ^ v), Nat.mul_comm x, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos n)]
/-- A field that the shift leaves empty. -/
theorem fld_mul_none (x : Nat) {m n lo w : Nat} (hm : m = 2 ^ n) (hv : Nat.ble (lo + w) n = true) : fld (x * m) lo w = 0 := by
  have hv := Nat.le_of_ble_eq_true hv
  subst hm
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [fld_bit, Nat.mul_comm, Nat.testBit_two_pow_mul, Nat.zero_testBit]
  by_cases h : i < w
  · rw [decide_eq_false (show ¬ (lo + i ≥ n) by omega)]; simp
  · rw [decide_eq_false h]; rfl
/-- A field that starts below the shift and ends above it. -/
theorem fld_mul_part {x m n lo w u v c t : Nat} (hm : m = 2 ^ n) (hu : n = lo + u) (hv : w = u + v) (hc : c = 2 ^ u)
    (h : fld x 0 v = t) : fld (x * m) lo w = t * c := by
  subst hm hu hv hc h
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.mul_comm _ (2 ^ u), Nat.mul_comm x, fld_bit, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, fld_bit]
  by_cases h : u ≤ i
  · rw [decide_eq_true (show lo + i ≥ lo + u by omega), decide_eq_true (show i ≥ u by omega), Bool.true_and, Bool.true_and,
      show lo + i - (lo + u) = 0 + (i - u) by omega]
    congr 2
    exact propext (by omega)
  · rw [decide_eq_false (show ¬ (lo + i ≥ lo + u) by omega), decide_eq_false (show ¬ (i ≥ u) by omega)]; simp
theorem fld_mul_swap {x m lo w t : Nat} (h : fld (x * m) lo w = t) : fld (m * x) lo w = t := by rwa [Nat.mul_comm]
/-- A sum without carries: one part ends below the bit where the other begins. -/
theorem fld_add {p q a b m k lo w : Nat} (l : p < m) (hm : m = 2 ^ k) (z : q % 2 ^ k = 0) (h : fld p lo w = a) (g : fld q lo w = b) :
    fld (p + q) lo w = V.or a b := by
  subst hm
  have e : p + q = V.or p q := by
    obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero z
    unfold V.or
    rw [Nat.add_comm, Nat.two_pow_add_eq_or_of_lt l, Nat.or_comm]
  rw [e]; exact fld_or h g
theorem fld_add_swap {p q lo w t : Nat} (h : fld (q + p) lo w = t) : fld (p + q) lo w = t := by rwa [Nat.add_comm]

/-! Low bits that are zero. -/
theorem low_none (x : Nat) : x % 2 ^ 0 = 0 := by rw [Nat.pow_zero, Nat.mod_one]
theorem low_mul {x m n j k : Nat} (hm : m = 2 ^ n) (hk : k = j + n) (h : x % 2 ^ j = 0) : x * m % 2 ^ k = 0 := by
  subst hm hk
  rw [Nat.pow_add, Nat.mul_mod_mul_right, h, Nat.zero_mul]
theorem low_factor (p : Nat) {q k : Nat} (h : q % 2 ^ k = 0) : p * q % 2 ^ k = 0 := by
  rw [Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod]
theorem low_mul_swap {x m k : Nat} (h : x * m % 2 ^ k = 0) : m * x % 2 ^ k = 0 := by rwa [Nat.mul_comm]
theorem low_add {p q k : Nat} (h : p % 2 ^ k = 0) (g : q % 2 ^ k = 0) : (p + q) % 2 ^ k = 0 := by
  rw [Nat.add_mod, h, g, Nat.zero_add, Nat.zero_mod]
theorem low_mod {x m n k : Nat} (hm : m = 2 ^ n) (l : Nat.ble k n = true) (h : x % 2 ^ k = 0) : x % m % 2 ^ k = 0 := by
  subst hm; rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_of_ble_eq_true l)), h]

/-! The values of a byte. -/
def all256 (p : BitVec 8 → Bool) : Bool := (List.range 256).all fun n => p (BitVec.ofNat 8 n)
theorem all256_ok {p : BitVec 8 → Bool} (h : all256 p = true) (y : BitVec 8) : p y = true := by
  have := List.all_eq_true.mp h y.toNat (List.mem_range.mpr y.isLt)
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
theorem byte_lt (f : BitVec 8 → Nat) (m : Nat) (h : all256 (fun y => Nat.blt (f y) m) = true) (y : BitVec 8) : f y < m :=
  Nat.le_of_ble_eq_true (all256_ok h y)
theorem byte_low0 (f : BitVec 8 → Nat) (k : Nat) (h : all256 (fun y => Nat.beq (f y % 2 ^ k) 0) = true) (y : BitVec 8) :
    f y % 2 ^ k = 0 := Nat.eq_of_beq_eq_true (all256_ok h y)
/-- What `f` gives over all bytes is in the list `D`. -/
theorem byte_in {α : Type} [DecidableEq α] (f : BitVec 8 → α) (D : List α)
    (h : all256 (fun y => D.any fun d => decide (f y = d)) = true) (y : BitVec 8) : f y ∈ D := by
  obtain ⟨d, hd, e⟩ := List.any_eq_true.mp (all256_ok h y)
  exact of_decide_eq_true e ▸ hd
theorem all_at_mem {α : Type} (p : α → Bool) (D : List α) (h : D.all p = true) (x : α) (m : x ∈ D) : p x = true :=
  List.all_eq_true.mp h x m
theorem as_decide (p : Prop) [Decidable p] : p = (decide p = true) := propext ⟨decide_eq_true, of_decide_eq_true⟩

end RV2Lean.Contract.N

namespace RV2Lean.Contract.Auto
open Lean Meta

/-- The bytes among `ys` in a term. -/
def bytesIn (ys : Array Expr) (e : Expr) : Array Expr := ys.filter fun y => e.containsFVar y.fvarId!

def log2? (n : Nat) : Option Nat := if n > 0 && 2 ^ n.log2 == n then some n.log2 else none
def vor (a b : Expr) : Expr := v2 "or" a b

/-- One layer of a word operation in the arithmetic it stands for. Both sides are the same by unfolding. -/
def spelled (x : Expr) : Expr := Id.run do
  let word (a : Expr) := modN a (lit two32)
  if let some (a, b) := isV "add" x then return word (addN a b)
  if let some (a, b) := isV "shl" x then
    if let some c := litOf? b then return word (mulN a (lit (2 ^ (c % 32))))
  if let some (a, b) := isV "shr" x then
    if let some c := litOf? b then return divN a (lit (2 ^ (c % 32)))
  if let some (a, b) := isV "byte" x then
    if let some k := litOf? b then if k < 4 then return modN (divN a (lit (256 ^ k))) (lit 256)
  if let some (a, b, c, d) := isCat x then
    let low (y : Expr) := modN y (lit 256)
    return addN (addN (addN (low a) (mulN (lit 256) (low b))) (mulN (lit 65536) (low c))) (mulN (lit 16777216) (low d))
  return x

/-- What the values of a term over one byte are. The kernel's own evaluator gives them. -/
def valuesOf (y e : Expr) : MetaM (Option (Array Nat)) := do
  let env ← getEnv
  let t ← whnfR (← inferType e)
  let num := if t.isAppOf ``BitVec then mkApp2 (.const ``BitVec.toNat []) t.appArg! e else e
  let mut out := #[]
  for n in [0:256] do
    let v := num.replaceFVar y (mkApp2 (.const ``BitVec.ofNat []) (lit 8) (lit n))
    let .ok r := Kernel.whnf env {} v | return none
    if r.isConstOf ``Bool.true then out := out.push 1
    else if r.isConstOf ``Bool.false || r.isConstOf ``Nat.zero then out := out.push 0
    else if let some k := litOf? r then out := out.push k
    else return none
  return some out

/-- Bytes of the statement, and the values already computed. -/
structure Classes where
  ys : Array Expr
  vals : IO.Ref (Std.HashMap Expr (Option (Array Nat)))

def Classes.values (c : Classes) (e : Expr) : MetaM (Option (Array Nat)) := do
  if let some r := (← c.vals.get)[e]? then return r
  let r ← match bytesIn c.ys e with
    | #[y] => valuesOf y e
    | _ => pure none
  c.vals.modify (·.insert e r)
  return r

/-- The function of its byte that a term is. -/
def Classes.fn (c : Classes) (e : Expr) : MetaM (Expr × Expr) := do
  let y := (bytesIn c.ys e)[0]!
  return (← mkLambdaFVars #[y] e, y)

def isNat (e : Expr) : MetaM Bool := do
  if e.hasLooseBVars then return false
  try return (← whnfR (← inferType e)) == nat catch _ => return false

/-- Bounds for the largest numbers that come from one byte alone. -/
partial def Classes.bounds (c : Classes) (e : Expr) (acc : Std.HashMap Expr (Nat × Expr)) : MetaM (Std.HashMap Expr (Nat × Expr)) := do
  if acc.contains e || (bytesIn c.ys e).isEmpty then return acc
  if (bytesIn c.ys e).size == 1 then
    if ← isNat e then
      let some vs ← c.values e | return acc
      let m := vs.foldl max 0 + 1
      let (f, y) ← c.fn e
      return acc.insert e (m, lem "byte_lt" #[f, lit m, reflTrue, y])
  match e with
  | .app f a => c.bounds a (← c.bounds f acc)
  | .lam _ t b _ | .forallE _ t b _ => c.bounds b (← c.bounds t acc)
  | .mdata _ b | .proj _ _ b => c.bounds b acc
  | _ => return acc

/-- How many low bits of `x` are zero for sure. -/
partial def Classes.zeros (c : Classes) (x : Expr) : MetaM Nat := do
  if let some n := litOf? x then
    return if n == 0 then 64 else ((List.range 64).find? fun i => n.testBit i).getD 64
  if (bytesIn c.ys x).size == 1 then
    let some vs ← c.values x | return 0
    return vs.foldl (fun k n => min k (((List.range 64).find? fun i => n.testBit i).getD 64)) 64
  let x := spelled x
  let a := x.getAppArgs
  match x.getAppFn.constName? with
  | some ``HMul.hMul =>
    for (p, q) in [(a[4]!, a[5]!), (a[5]!, a[4]!)] do
      if let some n := (litOf? q).bind log2? then return n + (← c.zeros p)
    return 0
  | some ``HAdd.hAdd => return min (← c.zeros a[4]!) (← c.zeros a[5]!)
  | some ``HMod.hMod =>
    let some n := (litOf? a[5]!).bind log2? | return 0
    return min n (← c.zeros a[4]!)
  | _ => return 0

/-- A proof of `x % 2 ^ k = 0`, for `k` up to `zeros x`. -/
partial def Classes.low (c : Classes) (x : Expr) (k : Nat) : MetaM (Option Expr) := do
  if k == 0 then return some (lem "low_none" #[x])
  if (litOf? x).isSome then return some (reflNat (lit 0))
  if (bytesIn c.ys x).size == 1 then
    let (f, y) ← c.fn x
    return some (lem "byte_low0" #[f, lit k, reflTrue, y])
  let x := spelled x
  let a := x.getAppArgs
  match x.getAppFn.constName? with
  | some ``HMul.hMul =>
    for (p, q, swap) in [(a[4]!, a[5]!, false), (a[5]!, a[4]!, true)] do
      if let some n := (litOf? q).bind log2? then
        let j := k - n
        if k < n then
          let h := lem "low_factor" #[p, q, lit k, reflNat (lit 0)]
          return some (if swap then lem "low_mul_swap" #[p, q, lit k, h] else h)
        let some h ← c.low p j | return none
        let h := lem "low_mul" #[p, q, lit n, lit j, lit k, reflNat q, reflNat (lit k), h]
        return some (if swap then lem "low_mul_swap" #[p, q, lit k, h] else h)
    return none
  | some ``HAdd.hAdd =>
    let some h ← c.low a[4]! k | return none
    let some g ← c.low a[5]! k | return none
    return some (lem "low_add" #[a[4]!, a[5]!, lit k, h, g])
  | some ``HMod.hMod =>
    let some n := (litOf? a[5]!).bind log2? | return none
    unless k ≤ n do return none
    let some h ← c.low a[4]! k | return none
    return some (lem "low_mod" #[a[4]!, a[5]!, lit n, lit k, reflNat a[5]!, reflTrue, h])
  | _ => return none

def fldE (x : Expr) (lo w : Nat) : Expr := lem "fld" #[x, lit lo, lit w]

/-- `fld x lo w` as fields that come from one byte each, put together by OR, AND and XOR, with a proof. -/
partial def Classes.field (c : Classes) (x : Expr) (lo w : Nat) : M (Option (Expr × Expr)) := do
  if w == 0 then return some (lit 0, lem "fld_none" #[x, lit lo])
  if (bytesIn c.ys x).size ≤ 1 then
    let e := fldE x lo w
    return some (e, reflNat e)
  for op in ["or", "and", "xor"] do
    if let some (p, q) := isV op x then
      let some (a, h) ← c.field p lo w | return none
      let some (b, g) ← c.field q lo w | return none
      return some (v2 op a b, lem s!"fld_{op}" #[p, q, a, b, lit lo, lit w, h, g])
  let x := spelled x
  let a := x.getAppArgs
  match x.getAppFn.constName? with
  | some ``HMod.hMod =>
    let m := a[5]!
    let some n := (litOf? m).bind log2? | return none
    let v := min w (n - lo)
    let some (t, h) ← c.field a[4]! lo v | return none
    return some (t, lem "fld_mod" #[a[4]!, m, lit n, lit lo, lit w, lit v, t, reflNat m, reflNat (lit v), h])
  | some ``HDiv.hDiv =>
    let m := a[5]!
    let some n := (litOf? m).bind log2? | return none
    let some (t, h) ← c.field a[4]! (lo + n) w | return none
    return some (t, lem "fld_div" #[a[4]!, m, lit n, lit lo, lit w, lit (lo + n), t, reflNat m, reflNat (lit (lo + n)), h])
  | some ``HMul.hMul =>
    for (p, m, swap) in [(a[4]!, a[5]!, false), (a[5]!, a[4]!, true)] do
      let some n := (litOf? m).bind log2? | continue
      let done (t h : Expr) := some (t, if swap then lem "fld_mul_swap" #[p, m, lit lo, lit w, t, h] else h)
      if lo + w ≤ n then return done (lit 0) (lem "fld_mul_none" #[p, m, lit n, lit lo, lit w, reflNat m, reflTrue])
      if n ≤ lo then
        let v := lo - n
        let some (t, h) ← c.field p v w | return none
        return done t (lem "fld_mul_high" #[p, m, lit n, lit lo, lit w, lit v, t, reflNat m, reflNat (lit lo), h])
      let u := n - lo
      let v := w - u
      let some (t, h) ← c.field p 0 v | return none
      let k := lit (2 ^ u)
      return done (mulN t k) (lem "fld_mul_part" #[p, m, lit n, lit lo, lit w, lit u, lit v, k, t, reflNat m, reflNat (lit n), reflNat (lit w), reflNat k, h])
    return none
  | some ``HAdd.hAdd =>
    for (p, q, swap) in [(a[4]!, a[5]!, false), (a[5]!, a[4]!, true)] do
      let k ← c.zeros q
      let some l ← below p (2 ^ k) | continue
      let some z ← c.low q k | continue
      let some (s, h) ← c.field p lo w | return none
      let some (t, g) ← c.field q lo w | return none
      let r := vor s t
      let pf := lem "fld_add" #[p, q, s, t, lit (2 ^ k), lit k, lit lo, lit w, l, reflNat (lit (2 ^ k)), z, h, g]
      return some (r, if swap then lem "fld_add_swap" #[q, p, lit lo, lit w, r, pf] else pf)
    return none
  | _ => return none

/-- A step of the rewriting from the outside in: a number that mixes bytes as its fields, a condition on one byte as a
truth value. -/
def Classes.step (c : Classes) (cx : Cx) (e : Expr) : Simp.SimpM Simp.Step := do
  if e.hasLooseBVars then return .continue
  let n := (bytesIn c.ys e).size
  if n == 0 then return .done { expr := e }
  let t ← whnfR (← inferType e)
  if n == 1 then
    if t.isProp then
      if let some (ty, _, b) := e.eq? then
        if ty.isConstOf ``Bool && b.isConstOf ``Bool.true then return .done { expr := e }
      let some inst ← synthInstance? (.app (.const ``Decidable []) e) | return .continue
      let b := mkApp2 (.const ``Decidable.decide []) e inst
      return .done { expr := ← mkEq b (.const ``Bool.true []), proof? := some (lem "as_decide" #[e, inst]) }
    if t == nat || t.isConstOf ``Bool then return .done { expr := e }
    return .continue
  if e.isAppOfArity ``BitVec.ofNat 2 then
    let some w := numOf? (e.getArg! 0) | return .continue
    let x := e.getArg! 1
    let (some (r, h), _) ← ((c.field x 0 w).run cx).run {} | return .continue
    return .done { expr := mkApp2 (.const ``BitVec.ofNat []) (e.getArg! 0) r, proof? := some (lem "fld_word" #[x, r, e.getArg! 0, h]) }
  unless t == nat do return .continue
  let mixes := (e.getAppFn.constName?.map (·.getPrefix)) == some `RV2Lean.Contract.V || e.isAppOfArity ``HAdd.hAdd 6 ||
    e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``HMod.hMod 6
  unless mixes do return .continue
  let go : M (Option (Expr × Expr)) := do
    let (m, _) ← try ub e catch _ => return none
    let w := ceilPow m
    let some l ← below e (2 ^ w) | return none
    let some (r, h) ← c.field e 0 w | return none
    return some (r, lem "fld_all" #[e, r, lit (2 ^ w), lit w, l, reflNat (lit (2 ^ w)), h])
  let (r, _) ← (go.run cx).run {}
  match r with
  | some (r, h) => return .done { expr := r, proof? := some h }
  | none => return .continue

/-- The largest parts that come from one byte, for each byte. -/
partial def Classes.parts (c : Classes) (e : Expr) (acc : Array (Array Expr)) : MetaM (Array (Array Expr)) := do
  let bs := bytesIn c.ys e
  if bs.isEmpty then return acc
  if bs.size == 1 && !e.hasLooseBVars then
    let i := (c.ys.findIdx? (· == bs[0]!)).getD 0
    let t ← try whnfR (← inferType e) catch _ => pure (.const ``True [])
    if t == nat || t.isConstOf ``Bool || e == bs[0]! then
      return if acc[i]!.contains e then acc else acc.modify i (·.push e)
  match e with
  | .app f a => c.parts a (← c.parts f acc)
  | .lam _ t b _ | .forallE _ t b _ => c.parts b (← c.parts t acc)
  | .mdata _ b | .proj _ _ b => c.parts b acc
  | .letE .. => throwError "contract_classes: a local definition"
  | _ => return acc

/-- Prove `P`, a statement about the bytes `ys` and nothing else, with at most `limit` cases. -/
def byClasses (cx : Cx) (ys : Array Expr) (P : Expr) (limit : Nat) : MetaM Expr := do
  let c : Classes := { ys, vals := ← IO.mkRef {} }
  let cx := { cx with bounds := ← c.bounds P cx.bounds }
  let ctx ← Simp.mkContext (config := { proj := false, beta := false, zeta := false, eta := false }) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← Simp.main P ctx (methods := { pre := c.step cx })
  let Q := r.expr
  let parts ← c.parts Q (ys.map fun _ => #[])
  let idx := (Array.range ys.size).filter fun i => !parts[i]!.isEmpty
  let mut size := 1
  let mut fs := #[]
  let mut Ds := #[]
  let mut tys := #[]
  for i in idx do
    let ps := parts[i]!
    let mut cols := #[]
    let mut ts := #[]
    for p in ps do
      let some vs ← c.values p | throwError "contract_classes: no values for {p}"
      cols := cols.push vs
      ts := ts.push (← whnfR (← inferType p))
    let mut seen : Std.HashSet (Array Nat) := {}
    let mut rows : Array (Array Nat) := #[]
    for n in [0:256] do
      let row := cols.map (·[n]!)
      unless seen.contains row do
        seen := seen.insert row
        rows := rows.push row
    size := size * rows.size
    if size > limit then
      trace[RV2Lean.contract] "more than {limit} classes: byte {ys[i]!} has {rows.size}, by {ps}"
      throwError "contract_classes: too many combinations"
    let value (t : Expr) (n : Nat) : Expr := if t.isConstOf ``Bool then .const (if n == 1 then ``Bool.true else ``Bool.false) []
      else if t == nat then lit n else mkApp2 (.const ``BitVec.ofNat []) t.appArg! (lit n)
    -- the parts as one tuple
    let k := ps.size - 1
    let mut ty := ts[k]!
    let mut f := ps[k]!
    let mut vs := rows.map fun r => value ts[k]! r[k]!
    for j in (List.range k).reverse do
      f := pairE ts[j]! ty ps[j]! f
      vs := (rows.zip vs).map fun (r, v) => pairE ts[j]! ty (value ts[j]! r[j]!) v
      ty := pairT ts[j]! ty
    tys := tys.push ty
    fs := fs.push (← mkLambdaFVars #[ys[i]!] f)
    Ds := Ds.push (vs.foldr (fun a r => mkApp3 (.const ``List.cons [0]) ty a r) (mkApp (.const ``List.nil [0]) ty))
  -- the statement over tuples, nested from the first byte in
  let rec nest (j : Nat) (R : Expr) : MetaM Expr := do
    if h : j < idx.size then
      withLocalDeclD `d tys[j]! fun d => do
        let ps := parts[idx[j]]!
        let mut projs := #[]
        let mut r := d
        for k in [0:ps.size] do
          if k + 1 == ps.size then projs := projs.push r
          else
            projs := projs.push (.proj ``Prod 0 r)
            r := .proj ``Prod 1 r
        let R := R.replace fun e => (ps.findIdx? (· == e)).map fun k => projs[k]!
        let body ← nest (j + 1) R
        let p ← mkLambdaFVars #[d] body
        return mkApp3 (.const ``List.all [0]) tys[j]! Ds[j]! p
    else
      if R.hasAnyFVar fun f => ys.any (· == .fvar f) then throwError "contract_classes: a byte is left over"
      return mkApp2 (.const ``Decidable.decide []) R (← synthInstance (.app (.const ``Decidable []) R))
  let all ← nest 0 Q
  if all.hasFVar then throwError "contract_classes: more than the bytes matter"
  let bool := Expr.const ``Bool []
  let mut pf ← addTheorem (← mkEq all (.const ``Bool.true [])) reflTrue (now := true)
  let mut body := all
  for j in [0:idx.size] do
    let y := ys[idx[j]!]!
    let some inst ← synthInstance? (.app (.const ``DecidableEq [1]) tys[j]!) | throwError "contract_classes: no equality"
    let cover := mkAppN (.const (nm "byte_in") []) #[tys[j]!, inst, fs[j]!, Ds[j]!]
    let covers := (← whnfR (← inferType cover)).bindingDomain!
    let h ← addTheorem covers reflTrue (now := true)
    let p := body.appArg!
    let x := fs[j]!.beta #[y]
    pf := mkAppN (.const (nm "all_at_mem") []) #[tys[j]!, p, Ds[j]!, pf, x, mkApp2 cover h y]
    body := p.beta #[x]
  let _ := bool
  let done := mkApp3 (.const ``of_decide_eq_true []) Q (← synthInstance (.app (.const ``Decidable []) Q)) pf
  trace[RV2Lean.contract] "{size} classes of {idx.size} bytes"
  match r.proof? with
  | some h => return mkApp4 (.const ``Eq.mpr [0]) P Q h done
  | none => return done

end RV2Lean.Contract.Auto
