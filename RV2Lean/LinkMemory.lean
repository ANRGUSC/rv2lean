import RV2Lean.Caller
import RV2Lean.Bytes

/-! Memory for the two-run check in `RV2Lean.Link`.

    The same bytes run twice, once with return address 0 and once with an
    arbitrary one. A cell records what is known about a word in both runs.
    Where nothing is recorded, the two runs hold equal bytes. -/
open Machine.RiscV
namespace RV2Lean.Return
noncomputable section

/-- A map from `Nat` that reduces in the kernel in a few steps per bit. -/
inductive Trie (α : Type) where
  | nil
  | node (left : Trie α) (value : Option α) (right : Trie α)

namespace Trie
variable {α : Type}

def left : Trie α → Trie α
  | .nil => .nil
  | .node l _ _ => l

def value : Trie α → Option α
  | .nil => none
  | .node _ v _ => v

def right : Trie α → Trie α
  | .nil => .nil
  | .node _ _ r => r

/-- Direct recursors and `Nat` primitives keep kernel evaluation short. -/
def get (t : Trie α) : Nat → Option α :=
  Trie.rec (motive := fun _ => Nat → Option α) (fun _ => none)
    (fun _ v _ left right k =>
      bif Nat.beq k 0 then v else
      bif Nat.beq (Nat.mod k 2) 1 then left (Nat.div k 2) else right (Nat.sub (Nat.div k 2) 1)) t

def set : Nat → Trie α → Nat → α → Trie α
  | 0, t, _, _ => t
  | f+1, t, k, v =>
    bif Nat.beq k 0 then .node t.left (some v) t.right else
    bif Nat.beq (k%2) 1 then .node (set f t.left (k/2) v) t.value t.right
    else .node t.left t.value (set f t.right (k/2-1) v)

/-- `set` that hands a fully evaluated tree to its continuation. -/
def put {β : Type} (f : Nat) (t : Trie α) (k : Nat) (v : α) (c : Trie α → β) : β :=
  Nat.rec (motive := fun _ => Trie α → Nat → (Trie α → β) → β) (fun t _ c => c t)
    (fun _ go t k c =>
      Trie.casesOn (motive := fun _ => β) t
        (bif Nat.beq k 0 then c (.node .nil (some v) .nil) else
         bif Nat.beq (Nat.mod k 2) 1 then go .nil (Nat.div k 2) fun l => c (.node l none .nil)
         else go .nil (Nat.sub (Nat.div k 2) 1) fun r => c (.node .nil none r))
        (fun l x r =>
         bif Nat.beq k 0 then c (.node l (some v) r) else
         bif Nat.beq (Nat.mod k 2) 1 then go l (Nat.div k 2) fun l => c (.node l x r)
         else go r (Nat.sub (Nat.div k 2) 1) fun r => c (.node l x r)))
    f t k c

theorem put_eq {β : Type} (f : Nat) (t : Trie α) (k : Nat) (v : α) (c : Trie α → β) :
    put f t k v c = c (set f t k v) := by
  induction f generalizing t k c with
  | zero => rfl
  | succ f ih =>
    have ih (t : Trie α) (k : Nat) (c : Trie α → β) := ih t k c
    unfold put at ih ⊢
    cases t <;> simp only [ih,set,left,right,value] <;>
      (rw [show Nat.mod k 2 = k%2 from rfl]; cases Nat.beq k 0 <;> cases Nat.beq (k%2) 1 <;> rfl)

theorem get_nil (k : Nat) : (nil : Trie α).get k = none := rfl
theorem get_cons (l r : Trie α) (v : Option α) (k : Nat) : (node l v r).get k =
    bif Nat.beq k 0 then v else bif Nat.beq (k%2) 1 then l.get (k/2) else r.get (k/2-1) := rfl

theorem get_node (t : Trie α) (j : Nat) : t.get j =
    if j = 0 then t.value else if j%2 = 1 then t.left.get (j/2) else t.right.get (j/2-1) := by
  cases t with
  | nil => simp [get_nil,value,left,right]
  | node l v r =>
    simp only [get_cons,value,left,right]
    cases h : Nat.beq j 0
    · have := Nat.ne_of_beq_eq_false h
      rw [ite_eq_right this]
      cases e : Nat.beq (j%2) 1
      · rw [ite_eq_right (Nat.ne_of_beq_eq_false e)]; rfl
      · rw [ite_eq_left (Nat.eq_of_beq_eq_true e)]; rfl
    · rw [ite_eq_left (Nat.eq_of_beq_eq_true h)]; rfl

theorem get_set (f : Nat) (t : Trie α) (k j : Nat) (v : α) (small : k+1 < 2^f) :
    (set f t k v).get j = if j = k then some v else t.get j := by
  induction f generalizing t k j with
  | zero => simp at small
  | succ f ih =>
    rw [Nat.pow_succ] at small
    rw [get_node _ j, get_node t j]
    simp only [set]
    cases h : Nat.beq k 0
    · have k0 := Nat.ne_of_beq_eq_false h
      cases e : Nat.beq (k%2) 1
      · have k1 := Nat.ne_of_beq_eq_false e
        simp only [Bool.cond_false,left,right,value]
        by_cases j0 : j = 0
        · simp [j0, Ne.symm k0]
        by_cases j1 : j%2 = 1
        · simp [j0,j1,show j ≠ k by omega]
        · simp only [j0,j1,ite_false]
          rw [ih _ _ _ (by omega)]
          by_cases jk : j = k
          · simp [jk]
          · rw [ite_eq_right (by omega), ite_eq_right jk]
      · have k1 := Nat.eq_of_beq_eq_true e
        simp only [Bool.cond_false,Bool.cond_true,left,right,value]
        by_cases j0 : j = 0
        · simp [j0, Ne.symm k0]
        by_cases j1 : j%2 = 1
        · simp only [j0,j1,ite_false,ite_true]
          rw [ih _ _ _ (by omega)]
          by_cases jk : j = k
          · simp [jk]
          · rw [ite_eq_right (by omega), ite_eq_right jk]
        · simp [j0,j1,show j ≠ k by omega]
    · have k0 := Nat.eq_of_beq_eq_true h
      subst k
      simp only [Bool.cond_true,left,right,value]
      by_cases j0 : j = 0 <;> simp [j0]

/-- Combine two maps entry by entry. -/
def zip (f : Option α → Option α → Option α) (a : Trie α) : Trie α → Trie α :=
  Trie.rec (motive := fun _ => Trie α → Trie α)
    (fun b => Trie.rec (motive := fun _ => Trie α) .nil (fun _ v _ l r => .node l (f none v) r) b)
    (fun _ v _ left right b => Trie.casesOn (motive := fun _ => Trie α) b
      (.node (left .nil) (f v none) (right .nil))
      (fun l w r => .node (left l) (f v w) (right r))) a

theorem get_zip (f : Option α → Option α → Option α) (empty : f none none = none) (a b : Trie α)
    (k : Nat) : (zip f a b).get k = f (a.get k) (b.get k) := by
  induction a generalizing b k with
  | nil =>
    induction b generalizing k with
    | nil => rw [get_nil]; exact empty.symm
    | node l v r il ir =>
      change (Trie.node (zip f .nil l) (f none v) (zip f .nil r)).get k = _
      rw [get_cons, get_cons, il, ir]
      cases Nat.beq k 0 <;> cases Nat.beq (k%2) 1 <;> rfl
  | node l v r il ir =>
    cases b with
    | nil =>
      change (Trie.node (zip f l .nil) (f v none) (zip f r .nil)).get k = _
      rw [get_cons, get_cons, il, ir]
      cases Nat.beq k 0 <;> cases Nat.beq (k%2) 1 <;> rfl
    | node l' w r' =>
      change (Trie.node (zip f l l') (f v w) (zip f r r')).get k = _
      rw [get_cons, get_cons, get_cons, il, ir]
      cases Nat.beq k 0 <;> cases Nat.beq (k%2) 1 <;> rfl
end Trie

/-- What both runs know about a 32-bit value. -/
inductive Val where
  /-- The same constant in both runs. -/
  | num (x : Nat)
  /-- Some value, equal in both runs. -/
  | same
  /-- The caller's address: 0 in one run, `back` in the other. -/
  | link
  /-- The caller's address on some path only. Never used. -/
  | any

def Val.Ok (back : Nat) (x y : Nat) : Val → Prop
  | .num n => x = n ∧ y = n
  | .same => x = y
  | .link => x = 0 ∧ y = back
  | .any => True

/-- The two runs agree on this value. -/
def Val.plain : Val → Bool
  | .num _ => true
  | .same => true
  | _ => false

inductive Slot where
  | num (x : Nat)
  | part (a b c d : Option Nat)
  | link
  /-- Bytes left over from the caller's address. Never read. -/
  | dirty

inductive View where
  | known (b : Nat)
  | same
  | taint

def View.of : Option Nat → View
  | some b => .known b
  | none => .same

def Slot.view (s : Slot) (k : Nat) : View :=
  match s with
  | .num x => .known (x / 256^k % 256)
  | .part a b c d => .of (match k with | 0 => a | 1 => b | 2 => c | _ => d)
  | .link => .taint
  | .dirty => .taint

abbrev Cells := Trie Slot

def view (m : Cells) (i : Nat) : View :=
  match m.get (i/4) with
  | none => .same
  | some s => s.view (i%4)

def Val.byte (v : Val) (k : Nat) : View :=
  match v with
  | .num x => .known (x / 256^k % 256)
  | .same => .same
  | _ => .taint

/-- Overwrite one byte. A partly overwritten caller address stays unreadable. -/
def Slot.patch (s : Option Slot) (k : Nat) (b : Option Nat) : Slot :=
  let go := fun (w x y z : Option Nat) => match k with
    | 0 => Slot.part b x y z
    | 1 => Slot.part w b y z
    | 2 => Slot.part w x b z
    | _ => Slot.part w x y b
  match s with
  | none => go none none none none
  | some (.num n) => go (some (n%256)) (some (n/256%256)) (some (n/65536%256)) (some (n/16777216%256))
  | some (.part w x y z) => go w x y z
  | some .link => .dirty
  | some .dirty => .dirty

def Val.octet (v : Val) (k : Nat) : Option Nat :=
  match v with
  | .num x => some (x / 256^k % 256)
  | _ => none

def storeByte (m : Cells) (i : Nat) (b : Option Nat) : Cells :=
  m.set 32 (i/4) (Slot.patch (m.get (i/4)) (i%4) b)

def storeBytes (m : Cells) (p : Nat) (v : Val) : Nat → Cells
  | 0 => m
  | n+1 => storeByte (storeBytes m p v n) (p+n) (v.octet n)

def Val.slot : Val → Slot
  | .num x => .num x
  | .same => .part none none none none
  | .link => .link
  | .any => .dirty

/-- The effect of a store on the byte views. -/
structure Sets (m k : Cells) (p n : Nat) (v : Val) : Prop where
  outside : ∀ i, i < p ∨ p+n ≤ i → view k i = view m i
  inside : ∀ i, p ≤ i → i < p+n → view k i = .taint ∨ view k i = v.byte (i-p)
  links : ∀ w, k.get w = some .link →
    (m.get w = some .link ∧ ∀ i, p ≤ i → i < p+n → i < 4*w ∨ 4*w+4 ≤ i) ∨ (4*w = p ∧ n = 4 ∧ v = .link)

theorem patch_view (s : Option Slot) (k j : Nat) (b : Option Nat) (hk : k < 4) (hj : j < 4) :
    (Slot.patch s k b).view j =
      if j = k then (match s with | some .link | some .dirty => .taint | _ => .of b)
      else (match s with | none => .same | some s => s.view j) := by
  have ks : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have js : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases s with _ | (_ | _ | _ | _) <;> rcases ks with rfl | rfl | rfl | rfl <;>
    rcases js with rfl | rfl | rfl | rfl <;> simp [Slot.patch,Slot.view,View.of]

theorem patch_link (s : Option Slot) (k : Nat) (b : Option Nat) : Slot.patch s k b ≠ .link := by
  rcases s with _ | (_ | _ | _ | _) <;> simp only [Slot.patch, ne_eq] <;> (try split) <;>
    exact Slot.noConfusion

theorem storeByte_view (m : Cells) (i j : Nat) (b : Option Nat) (small : i < modulus) :
    view (storeByte m i b) j =
      if j = i then (match m.get (i/4) with | some .link | some .dirty => .taint | _ => .of b)
      else view m j := by
  have key : i/4+1 < 2^32 := by unfold modulus at small; omega
  unfold view storeByte
  rw [Trie.get_set _ _ _ _ _ key]
  by_cases h : j/4 = i/4
  · simp only [h,ite_true]
    rw [patch_view _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
    by_cases e : j = i
    · subst j; simp
    · rw [ite_eq_right (show j%4 ≠ i%4 by omega), ite_eq_right e]
  · rw [ite_eq_right h, ite_eq_right (show j ≠ i by intro e; exact h (by rw [e]))]

theorem storeBytes_sets (m : Cells) (p n : Nat) (v : Val) (plain : v.plain = true) (small : p+n ≤ modulus) :
    Sets m (storeBytes m p v n) p n v := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun i a b => by omega, fun w h => Or.inl ⟨h, fun i a b => by omega⟩⟩
  | succ n ih =>
    have ih := ih (by omega)
    refine ⟨?_,?_,?_⟩
    · intro i hi
      rw [storeBytes, storeByte_view _ _ _ _ (by omega), ite_eq_right (by omega)]
      exact ih.outside i (by omega)
    · intro i lo hi
      rw [storeBytes, storeByte_view _ _ _ _ (by omega)]
      by_cases e : i = p+n
      · rw [ite_eq_left e]
        split
        · exact Or.inl rfl
        · exact Or.inl rfl
        · right
          rw [e, Nat.add_sub_cancel_left]
          cases v <;> first | rfl | contradiction
      · rw [ite_eq_right e]
        exact ih.inside i lo (by omega)
    · intro w h
      rw [storeBytes, storeByte, Trie.get_set _ _ _ _ _ (by unfold modulus at small; omega)] at h
      split at h
      · exact absurd (Option.some.inj h) (patch_link _ _ _)
      next ne =>
        rcases ih.links w h with a | a
        · refine Or.inl ⟨a.1, fun i lo hi => ?_⟩
          by_cases e : i = p+n
          · omega
          · exact a.2 i lo (by omega)
        · rw [a.2.2] at plain; contradiction

theorem storeWord_sets (m : Cells) (p : Nat) (v : Val) (al : p%4 = 0) (small : p+4 ≤ modulus) :
    Sets m (m.set 32 (p/4) v.slot) p 4 v := by
  have key : p/4+1 < 2^32 := by unfold modulus at small; omega
  refine ⟨?_,?_,?_⟩
  · intro i hi
    unfold view
    rw [Trie.get_set _ _ _ _ _ key, ite_eq_right (by omega)]
  · intro i lo hi
    unfold view
    rw [Trie.get_set _ _ _ _ _ key, ite_eq_left (by omega), show i%4 = i-p by omega]
    right
    cases v with
    | num => rfl
    | same => simp only [Val.slot,Slot.view,Val.byte]; split <;> rfl
    | link => rfl
    | any => rfl
  · intro w h
    rw [Trie.get_set _ _ _ _ _ key] at h
    split at h
    next e =>
      right
      refine ⟨by omega, rfl, ?_⟩
      cases v <;> simp [Val.slot] at h ⊢
    next e => exact Or.inl ⟨h, fun i _ _ => by omega⟩

def View.Ok (a b : Option Byte) : View → Prop
  | .known n => (a.getD 0).val = n ∧ a = b
  | .same => a = b
  | .taint => True

/-- The memories of the two runs. -/
structure Mem (back : Nat) (m : Cells) (size : Nat) (r t : List Byte) : Prop where
  size : size ≤ r.length
  length : t.length = r.length
  bytes : ∀ i, (view m i).Ok r[i]? t[i]?
  links : ∀ w, m.get w = some .link → 4*w+4 ≤ modulus ∧
    Stride.fetch r (4*w) 4 = 0 ∧ Stride.fetch t (4*w) 4 = back

theorem Mem.store {back : Nat} {m k : Cells} {size p n x y : Nat} {r t : List Byte} {v : Val}
    (h : Mem back m size r t) (sets : Sets m k p n v) (fits : Stride.Fits size n p)
    (ok : v.Ok back x y) (small : back < modulus) (pos : 0 < n) :
    Mem back k size (Stride.put r p n x) (Stride.put t p n y) := by
  have fr : Stride.Fits r.length n p := ⟨Nat.le_trans fits.1 h.size, fits.2⟩
  have ft : Stride.Fits t.length n p := by rw [h.length]; exact fr
  have lim := fits.2
  refine ⟨by rw [Stride.length_put]; exact h.size, by rw [Stride.length_put,Stride.length_put,h.length], ?_, ?_⟩
  · intro i
    by_cases inside : p ≤ i ∧ i < p+n
    · rcases sets.inside i inside.1 inside.2 with e | e
      · rw [e]; trivial
      · rw [e]
        have a := Flow.Layout.writtenByte r p n x i fr inside
        have b := Flow.Layout.writtenByte t p n y i ft inside
        have la : i < (Stride.put r p n x).length := by
          rw [Stride.length_put]; have := fr.1; omega
        have lb : i < (Stride.put t p n y).length := by
          rw [Stride.length_put]; have := ft.1; omega
        rw [List.getElem?_eq_getElem la] at a ⊢
        rw [List.getElem?_eq_getElem lb] at b ⊢
        simp only [Option.getD_some] at a b
        cases v with
        | link => trivial
        | any => trivial
        | num z =>
          obtain ⟨rfl,rfl⟩ := ok
          exact ⟨a, congrArg some (Fin.ext (a.trans b.symm))⟩
        | same =>
          cases (show x = y from ok)
          exact congrArg some (Fin.ext (a.trans b.symm))
    · have away : ∀ j, j < n → mask (p+j) ≠ i := by
        intro j hj
        rw [mask, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [sets.outside i (by omega), Stride.get_put _ _ _ _ _ away, Stride.get_put _ _ _ _ _ away]
      exact h.bytes i
  · intro w hw
    rcases sets.links w hw with ⟨old,sep⟩ | ⟨rfl,rfl,rfl⟩
    · obtain ⟨lt,a,b⟩ := h.links w old
      have s1 := sep p (Nat.le_refl _) (by omega)
      have s2 := sep (4*w)
      have apart : 4*w+4 ≤ p ∨ p+n ≤ 4*w := by omega
      refine ⟨lt,?_,?_⟩
      · rw [Flow.Layout.away _ _ _ _ _ lim lt apart]; exact a
      · rw [Flow.Layout.away _ _ _ _ _ lim lt apart]; exact b
    · obtain ⟨rfl,rfl⟩ := ok
      refine ⟨lim,?_,?_⟩
      · rw [StackSlot.restore _ _ _ fr]; rfl
      · rw [StackSlot.restore _ _ _ ft]; exact Nat.mod_eq_of_lt small

/-- Combine byte views, first byte lowest. The outer `none` means unreadable,
    the inner one that the runs agree on an unknown value. -/
def gather (m : Cells) (p : Nat) : Nat → Option (Option Nat)
  | 0 => some (some 0)
  | n+1 =>
    match view m (p+n) with
    | .taint => none
    | .known b => (gather m p n).map fun x => x.map fun x => x + b*256^n
    | .same => (gather m p n).map fun _ => none

def Val.of : Option Nat → Val
  | some x => .num x
  | none => .same

theorem gather_ok {back : Nat} {m : Cells} {size p : Nat} {r t : List Byte}
    (h : Mem back m size r t) (n : Nat) (lim : p+n ≤ modulus) (v : Option Nat)
    (eq : gather m p n = some v) :
    (Val.of v).Ok back (Stride.fetch r p n) (Stride.fetch t p n) := by
  have grow (ram : List Byte) (n : Nat) (lt : p+n < modulus) : Stride.fetch ram p (n+1) =
      Stride.fetch ram p n + ((ram[p+n]?).getD 0).val * 256^n := by
    unfold Stride.fetch
    rw [List.range_succ, List.map_append, List.sum_append]
    simp [mask, Nat.mod_eq_of_lt lt]
  have agree {v : Option Nat} {x y : Nat} (a : (Val.of v).Ok back x y) : x = y := by
    cases v with
    | none => exact a
    | some => exact a.1.trans a.2.symm
  induction n generalizing v with
  | zero => cases eq; exact ⟨rfl,rfl⟩
  | succ n ih =>
    have b := h.bytes (p+n)
    rw [grow r n (by omega), grow t n (by omega)]
    rw [gather] at eq
    split at eq
    · contradiction
    next c hc =>
      rw [hc] at b
      obtain ⟨b1,b2⟩ := b
      cases g : gather m p n with
      | none => simp [g] at eq
      | some u =>
        have a := ih (by omega) u g
        simp only [g,Option.map_some,Option.some.injEq] at eq
        subst v
        rw [← b2, b1]
        cases u with
        | none => exact congrArg (· + _) (agree a)
        | some x => exact ⟨congrArg (· + _) a.1, congrArg (· + _) a.2⟩
    next hc =>
      rw [hc] at b
      cases g : gather m p n with
      | none => simp [g] at eq
      | some u =>
        simp only [g,Option.map_some,Option.some.injEq] at eq
        subst v
        rw [← show r[p+n]? = t[p+n]? from b]
        exact congrArg (· + _) (agree (ih (by omega) u g))

/-! ### Joining two paths -/

def Val.join : Val → Val → Val
  | .num x, .num y => if x = y then .num x else .same
  | .num _, .same => .same
  | .same, .num _ => .same
  | .same, .same => .same
  | .link, .link => .link
  | _, _ => .any

theorem Val.join_ok {back x y : Nat} {a b : Val} (h : a.Ok back x y ∨ b.Ok back x y) :
    (a.join b).Ok back x y := by
  cases a <;> cases b <;> simp only [Val.join] <;> (try trivial)
  · split
    next e => subst e; exact h.elim id id
    next => rcases h with h | h <;> exact h.1.trans h.2.symm
  · exact h.elim (fun h => h.1.trans h.2.symm) id
  · exact h.elim id (fun h => h.1.trans h.2.symm)
  · exact h.elim id id
  · exact h.elim id id

def View.join : View → View → View
  | .known a, .known b => if a = b then .known a else .same
  | .taint, _ => .taint
  | _, .taint => .taint
  | _, _ => .same

theorem View.join_ok {x y : Option Byte} {a b : View} (h : a.Ok x y ∨ b.Ok x y) :
    (a.join b).Ok x y := by
  cases a <;> cases b <;> simp only [View.join] <;> (try trivial)
  · split
    next e => subst e; exact h.elim id id
    next => rcases h with h | h <;> exact h.2
  · exact h.elim (·.2) id
  · exact h.elim id (·.2)
  · exact h.elim id id

def shown : Option Slot → Nat → View
  | none, _ => .same
  | some s, k => s.view k

def View.octet : View → Option Nat
  | .known b => some b
  | _ => none

def Slot.join (a b : Option Slot) : Option Slot :=
  let bytes := fun (_ : Unit) => let g := fun k => ((shown a k).join (shown b k)).octet
    some (Slot.part (g 0) (g 1) (g 2) (g 3))
  match a, b with
  | none, none => none
  | some .link, some .link => some .link
  | some .link, _ => some .dirty
  | _, some .link => some .dirty
  | some .dirty, _ => some .dirty
  | _, some .dirty => some .dirty
  | some (.num x), some (.num y) => if x = y then some (.num x) else bytes ()
  | _, _ => bytes ()

theorem slot_join_view (a b : Option Slot) (k : Nat) (hk : k < 4) (x y : Option Byte)
    (h : (shown a k).Ok x y ∨ (shown b k).Ok x y) : (shown (Slot.join a b) k).Ok x y := by
  have pack : ((shown a k).join (shown b k) ≠ .taint) →
      (shown (some (Slot.part ((shown a 0).join (shown b 0)).octet ((shown a 1).join (shown b 1)).octet
        ((shown a 2).join (shown b 2)).octet ((shown a 3).join (shown b 3)).octet)) k).Ok x y := by
    intro nt
    have j := View.join_ok h
    have e : shown (some (Slot.part ((shown a 0).join (shown b 0)).octet ((shown a 1).join (shown b 1)).octet
        ((shown a 2).join (shown b 2)).octet ((shown a 3).join (shown b 3)).octet)) k =
        (shown a k).join (shown b k) := by
      have ks : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      have back (v : View) (n : v ≠ .taint) : View.of v.octet = v := by
        cases v <;> first | rfl | exact absurd rfl n
      rcases ks with rfl | rfl | rfl | rfl <;> exact back _ nt
    rw [e]; exact j
  have safe (s : Option Slot) (hs : s ≠ some .link) (hd : s ≠ some .dirty) : shown s k ≠ .taint := by
    rcases s with _ | (_ | _ | _ | _)
    · exact View.noConfusion
    · exact View.noConfusion
    · simp only [shown,Slot.view]
      have of (o : Option Nat) : View.of o ≠ .taint := by cases o <;> simp [View.of]
      split <;> exact of _
    · exact absurd rfl hs
    · exact absurd rfl hd
  have mix (u v : View) (hu : u ≠ .taint) (hv : v ≠ .taint) : u.join v ≠ .taint := by
    cases u <;> cases v <;> simp only [View.join] <;> first | contradiction | (try split) <;> exact View.noConfusion
  unfold Slot.join
  dsimp only
  split
  · exact h.elim id id
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  next p q =>
    split
    next e => subst e; exact h.elim id id
    next => exact pack (mix _ _ (safe _ (by simp) (by simp)) (safe _ (by simp) (by simp)))
  next =>
    exact pack (mix _ _ (safe _ (by assumption) (by assumption)) (safe _ (by assumption) (by assumption)))

theorem Mem.join {back : Nat} {m k : Cells} {n o : Nat} {r t : List Byte}
    (h : Mem back m n r t ∨ Mem back k o r t) :
    Mem back (Trie.zip Slot.join m k) (min n o) r t := by
  refine ⟨?_,h.elim Mem.length Mem.length,?_,?_⟩
  · exact h.elim (fun h => Nat.le_trans (Nat.min_le_left ..) h.size) (fun h => Nat.le_trans (Nat.min_le_right ..) h.size)
  · intro i
    have view_shown (m : Cells) : view m i = shown (m.get (i/4)) (i%4) := by
      unfold view; cases m.get (i/4) <;> rfl
    rw [view_shown, Trie.get_zip _ rfl]
    apply slot_join_view _ _ _ (Nat.mod_lt _ (by decide))
    rw [← view_shown, ← view_shown]
    exact h.imp (fun h => h.bytes i) (fun h => h.bytes i)
  · intro w hw
    rw [Trie.get_zip _ rfl] at hw
    have both : m.get w = some .link ∧ k.get w = some .link := by
      revert hw
      generalize m.get w = a
      generalize k.get w = b
      intro hw
      unfold Slot.join at hw
      dsimp only at hw
      split at hw <;> first | exact ⟨rfl,rfl⟩ | (exfalso; simp at hw; done) | (exfalso; split at hw <;> simp at hw)
    exact h.elim (fun h => h.links w both.1) (fun h => h.links w both.2)

end
end RV2Lean.Return
