import Lean
import RV2Lean.ContractLoop

/-! Loops that end on a byte they read: the search for the first `c` in a region.

The count of such a loop is no input. It is `l.idxOf c`, the place of the first `c` in the region `l`, and it is a bound only
if the precondition says that there is a `c` in `l`. Then a byte that is not `c` is not at that place, and a byte that is `c`
is not before it. These two facts are all that is added: the induction over the index, its statement at the head of the loop
and the proof that every access stays inside the region are those of every other loop (`ContractLoop`). Without a `c` promised
in the region there is no fact and no summary. -/
namespace RV2Lean.Contract

theorem first_inside {l : List (BitVec 8)} {c : BitVec 8} (h : c ∈ l) : l.idxOf c < l.length := List.idxOf_lt_length_iff.mpr h

theorem first_at (l : List (BitVec 8)) (c d : BitVec 8) (H : l.idxOf c < l.length) : l.getD (l.idxOf c) d = c := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem H, Option.getD_some]
  exact List.getElem_idxOf H

/-- A byte that is not `c` is not at the first `c`. -/
theorem first_ne (l : List (BitVec 8)) (c d : BitVec 8) (j n : Nat) (hc : c.toNat = n) (H : l.idxOf c < l.length)
    (h : (l.getD j d).toNat ≠ n) : j ≠ l.idxOf c := by
  intro e
  subst e
  rw [first_at l c d H] at h
  exact h hc

/-- A byte that is `c` is not before the first `c`. -/
theorem first_le (l : List (BitVec 8)) (c d : BitVec 8) (j n : Nat) (hc : c.toNat = n) (H : l.idxOf c < l.length)
    (h : (l.getD j d).toNat = n) : l.idxOf c ≤ j := by
  rcases Nat.lt_or_ge j (l.idxOf c) with hlt | hge
  · exfalso
    have hj : j < l.length := Nat.lt_trans hlt H
    have e : l[j] = c := by
      apply BitVec.eq_of_toNat_eq
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at h
      rw [h, hc]
    have no := List.not_of_lt_findIdx (p := (· == c)) (xs := l) (i := j) hlt
    simp [e] at no
  · exact hge

theorem first_gt (l : List (BitVec 8)) (c d : BitVec 8) (j n : Nat) (hc : c.toNat = n) (H : l.idxOf c < l.length)
    (lo : Nat) (hl : Nat.ble (n + 1) lo = true) (h : lo ≤ (l.getD j d).toNat) : j ≠ l.idxOf c :=
  first_ne l c d j n hc H (by have := Nat.le_of_ble_eq_true hl; omega)

theorem first_lt (l : List (BitVec 8)) (c d : BitVec 8) (j n : Nat) (hc : c.toNat = n) (H : l.idxOf c < l.length)
    (hi : Nat) (hl : Nat.ble hi n = true) (h : (l.getD j d).toNat < hi) : j ≠ l.idxOf c :=
  first_ne l c d j n hc H (by have := Nat.le_of_ble_eq_true hl; omega)

/-- A byte under a store of one byte that may or may not be at its place. -/
theorem over_sel {j x k a b : Nat} {f : Nat → Nat} (ha : V.byte x 0 = a) (hb : f k = b) : over j 1 x f k = V.sel j 1 k a b := by
  unfold over V.sel
  by_cases c : j ≤ k ∧ k < j + 1
  · rw [ite_eq_left c, ite_eq_left c, show k - j = 0 by omega]; exact ha
  · rw [ite_eq_right c, ite_eq_right c]; exact hb

/-- A store of one byte, without the power that the general form has. -/
theorem over_one (j x : Nat) (f : Nat → Nat) (k : Nat) : over j 1 x f k = if k = j then x % 256 else f k := by
  unfold over
  by_cases c : k = j
  · subst c; simp
  · rw [ite_eq_right (by omega), ite_eq_right c]

/-- One byte of a region that is given by a function. -/
theorem mout_at (n : Nat) (f : Nat → Nat) (j : Nat) : (mout n f)[j]?.getD 0#8 = if j < n then BitVec.ofNat 8 (f j) else 0#8 := by
  by_cases h : j < n
  · rw [mout_get j h, ite_eq_left h]; rfl
  · rw [ite_eq_right h]; simp [mout, h]

/-! A read at a place that is not a constant, in a block with values recorded at constant places: the value is the
recorded one if the place is that constant, for each constant that the facts don't rule out. -/

theorem dress_nil {f : Nat → Nat} {j b : Nat} (h : f j = b) : dress [] f j = b := h
theorem dress_skip {k v : Nat} {ks : List (Nat × Nat)} {f : Nat → Nat} {j b : Nat} (hk : j ≠ k) (h : dress ks f j = b) :
    dress ((k, v) :: ks) f j = b := by
  show (if j = k then v else dress ks f j) = b
  rw [ite_eq_right hk]; exact h
theorem dress_sel {k v : Nat} {ks : List (Nat × Nat)} {f : Nat → Nat} {j b : Nat} (h : dress ks f j = b) :
    dress ((k, v) :: ks) f j = V.sel k 1 j v b := by
  show (if j = k then v else dress ks f j) = _
  unfold V.sel
  by_cases c : j = k
  · rw [ite_eq_left c, ite_eq_left (by omega)]
  · rw [ite_eq_right c, ite_eq_right (by omega)]; exact h
theorem cell_dressed {t : Tr} {f : Nat → Nat} {all : List (Nat × Nat)} {j v : Nat}
    (cover : (t.every fun k => all.any fun p => Nat.beq p.1 k) = true) (keeps : Keeps t all) (h : dress all f j = v) : cell t f j = v :=
  (congrFun (cell_dress cover keeps) j).trans h

namespace Scan
open Lean Meta

/-- The first `byte` of the region `list`: the number `val` of the byte, the term `list.idxOf byte`, and a proof that it is
below the length of the region. -/
structure First where
  list : Expr
  byte : Expr
  val : Nat
  idx : Expr
  inside : Expr
  deriving Inhabited

private def natT : Expr := .const ``Nat []
private def natLit? : Expr → Option Nat
  | .lit (.natVal n) => some n
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal n))) _ => some n
  | _ => none

/-- The number of a byte that is written as a literal. -/
def byteLit? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``BitVec.ofNat 2 then natLit? (e.getArg! 1) else natLit? e

/-- `(l.getD j d).toNat`: the list, the place and the default. -/
def byteOf? (x : Expr) : Option (Expr × Expr × Expr) := do
  guard (x.isAppOfArity ``BitVec.toNat 2)
  let g := x.appArg!
  guard (g.isAppOfArity ``List.getD 4)
  return (g.getArg! 1, g.getArg! 2, g.getArg! 3)

partial def idxTerms (e : Expr) (acc : Array Expr) : Array Expr :=
  if e.isAppOfArity ``List.idxOf 4 then (if acc.contains e then acc else acc.push e) else
  match e with
  | .app f a => idxTerms a (idxTerms f acc)
  | .mdata _ e => idxTerms e acc
  | _ => acc

/-- The first occurrences that the facts speak about and that are inside their list: either a fact says `c ∈ l`, or `prove`
shows `l.idxOf c < l.length` from the facts. -/
def firsts (facts : Array (Expr × Expr)) (prove : Expr → MetaM (Option Expr)) : MetaM (Array First) := do
  let mut out : Array First := #[]
  let bv8 := mkApp (.const ``BitVec []) (mkNatLit 8)
  for (t, h) in facts do
    let t := t.consumeMData
    if t.isAppOfArity ``Membership.mem 5 then
      let (l, c) := (t.getArg! 3, t.getArg! 4)
      let some val := byteLit? c | continue
      unless (← inferType l) == mkApp (.const ``List [0]) bv8 do continue
      let idx ← mkAppM ``List.idxOf #[c, l]
      unless out.any (·.idx == idx) do
        out := out.push { list := l, byte := c, val, idx, inside := mkApp3 (.const ``first_inside []) l c h }
  for (t, _) in facts do
    for idx in idxTerms t #[] do
      if out.any (·.idx == idx) then continue
      let (c, l) := (idx.getArg! 2, idx.getArg! 3)
      let some val := byteLit? c | continue
      unless l.isFVar && idx.getArg! 0 == bv8 do continue
      let len := mkApp2 (.const ``List.length [0]) bv8 l
      let some inside ← prove (mkApp4 (.const ``LT.lt [0]) natT (.const ``instLTNat []) idx len) | continue
      out := out.push { list := l, byte := c, val, idx, inside }
  return out

/-- What a fact says about one byte: the term, and how it compares with a constant. -/
inductive About where
  | ne (n : Nat)
  | eq (n : Nat)
  | ge (n : Nat)
  | lt (n : Nat)

def about (t : Expr) : Option (Expr × About) :=
  let t := t.consumeMData
  match t.getAppFn.constName?, t.getAppArgs with
  | some ``Ne, #[_, x, n] => (natLit? n).map fun n => (x, .ne n)
  | some ``Eq, #[_, x, n] => (natLit? n).map fun n => (x, .eq n)
  | some ``Not, #[e] => match e.getAppFn.constName?, e.getAppArgs with
    | some ``Eq, #[_, x, n] => (natLit? n).map fun n => (x, .ne n)
    | _, _ => none
  | some ``LE.le, #[_, _, n, x] => (natLit? n).map fun n => (x, .ge n)
  | some ``LT.lt, #[_, _, x, n] => (natLit? n).map fun n => (x, .lt n)
  | _, _ => none

/-- The fact excludes the byte `v`. -/
def About.excludes (a : About) (v : Nat) : Bool :=
  match a with
  | .ne m => m == v
  | .eq _ => false
  | .ge m => v < m
  | .lt m => m ≤ v

/-- The number of bytes at constant places that an unrolled search may use for `facts`: enough for the bytes that code looks at
before its loop, and few enough to end a search that has no summary. -/
def unrolled : Nat := 16

/-- What facts about single bytes say about first occurrences: `j ≠ l.idxOf c` for a byte at `j` that is not `c`, and
`l.idxOf c ≤ j` for one that is. Each comes with its proof from the proof of the fact. -/
def facts (fs : Array First) (all : Array (Expr × Expr)) : Array (Expr × Expr) := Id.run do
  if fs.isEmpty then return #[]
  let mut out := #[]
  -- An unrolled search gets these facts for its first bytes only. With them each further byte can be read, so a search
  -- without a summary would go on to the end of its region, one path for each place.
  let mut fixed := 0
  let lit (n : Nat) : Expr := .lit (.natVal n)
  let rfl' := mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true [])
  for (t, h) in all do
    let some (x, a) := about t | continue
    let some (l, j, d) := byteOf? x | continue
    if (natLit? j).isSome then
      fixed := fixed + 1
      if fixed > unrolled then continue
    for f in fs do
      unless f.list == l do continue
      let base := #[l, f.byte, d, j, lit f.val, mkApp2 (.const ``Eq.refl [1]) natT (lit f.val), f.inside]
      let ne := mkApp3 (.const ``Ne [1]) natT j f.idx
      match a with
      | .ne m => if m == f.val then out := out.push (ne, mkAppN (.const ``first_ne []) (base.push h))
      | .eq m =>
        if m == f.val then
          out := out.push (mkApp4 (.const ``LE.le [0]) natT (.const ``instLENat []) f.idx j, mkAppN (.const ``first_le []) (base.push h))
      | .ge m => if f.val < m then out := out.push (ne, mkAppN (.const ``first_gt []) (base ++ #[lit m, rfl', h]))
      | .lt m => if m ≤ f.val then out := out.push (ne, mkAppN (.const ``first_lt []) (base ++ #[lit m, rfl', h]))
  return out

/-- A condition to stay in a loop that says that a byte of a list is not `c`, where a first `c` is known to be inside the
list: the candidate is that the place of the byte is at or below the first `c`, as a function of the index `i`. Whether it
holds before the loop and after each iteration is for the caller to prove. `ok` says which places are allowed. -/
def bound (fs : Array First) (c i : Expr) (ok : Expr → Bool) : Option Expr := do
  let (x, a) ← about c
  let (l, j, _) ← byteOf? x
  guard (j.containsFVar i.fvarId! && ok j)
  let f ← fs.find? fun f => f.list == l && a.excludes f.val
  return .lam `i natT ((mkApp4 (.const ``LE.le [0]) natT (.const ``instLENat []) j f.idx).abstract #[i]) .default

end Scan
end RV2Lean.Contract
