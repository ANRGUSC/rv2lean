import RV2Lean.ContractTruth
import RV2Lean.ContractLoop
/-!
Constant tables at an index of many bits. The method and most proofs are from ARM2Lean (`Arm64/Prove/Blocks.lean`).

A data segment is one number (`Seg.bits`), and so is every part of it. `V.tab T n i` is the word of `n` bytes at place `i` of the
table `T`: a shift and a mask. `Tab` says that a part of a memory block holds the table; the kernel checks that once for each table
(`tab_of`). A load at an index that has too many values for one path each gives `V.tab T n i` (`tab_word`).

At the end of a path, a truth table over many input bits is compared with the table block by block (`TV.blk`): inside a block of `2 ^ o`
assignments the index runs through consecutive entries, so the block is a slice of the packed bit planes of the table.
-/
namespace RV2Lean.Contract.Truth

theorem testBit_add_mul {b a i : Nat} (hb : b < 2 ^ i) (j : Nat) :
    (b + 2 ^ i * a).testBit j = if j < i then b.testBit j else a.testBit (j - i) := by
  rw [Nat.add_comm]; exact Nat.testBit_two_pow_mul_add a hb j

theorem and_dec_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (x : Bool) : (decide p && x) = (decide q && x) := by
  by_cases hp : p
  · rw [decide_eq_true hp, decide_eq_true (h.1 hp)]
  · rw [decide_eq_false hp, decide_eq_false (fun hq => hp (h.2 hq))]

theorem tshr (x i j : Nat) : (Nat.shiftRight x i).testBit j = x.testBit (i + j) := Nat.testBit_shiftRight x

/-- `n` bytes at byte `i` of a packed number. -/
def rdP (T i n : Nat) : Nat := Nat.land (Nat.shiftRight T (8 * i)) (2 ^ (8 * n) - 1)

theorem rdP_bit (T i n j : Nat) : (rdP T i n).testBit j = (decide (j < 8 * n) && T.testBit (8 * i + j)) := by
  show (Nat.land (Nat.shiftRight T (8 * i)) (2 ^ (8 * n) - 1)).testBit j = _
  rw [tland, tshr, Nat.testBit_two_pow_sub_one, Bool.and_comm]

theorem rdP_lt (T i n : Nat) : rdP T i n < 2 ^ (8 * n) := by
  show (T >>> (8 * i)) &&& (2 ^ (8 * n) - 1) < _
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem rdP_succ (T i n : Nat) : rdP T i (n + 1) = rdP T i 1 + 2 ^ 8 * rdP T (i + 1) n := by
  have hb : rdP T i 1 < 2 ^ 8 := rdP_lt T i 1
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_add_mul hb, rdP_bit, rdP_bit, rdP_bit]
  by_cases h : j < 8
  · rw [ite_eq_left h]; exact and_dec_congr ⟨fun _ => by omega, fun _ => by omega⟩ _
  · rw [ite_eq_right h, show 8 * (i + 1) + (j - 8) = 8 * i + j by omega]
    exact and_dec_congr ⟨fun _ => by omega, fun _ => by omega⟩ _

theorem rdP2 (T i : Nat) : rdP T i 2 = rdP T i 1 + 2 ^ 8 * rdP T (i + 1) 1 := rdP_succ T i 1
theorem rdP4 (T i : Nat) : rdP T i 4 = rdP T i 1 + 2 ^ 8 * (rdP T (i + 1) 1 + 2 ^ 8 * (rdP T (i + 2) 1 + 2 ^ 8 * rdP T (i + 3) 1)) := by
  have h1 : rdP T i 4 = rdP T i 1 + 2 ^ 8 * rdP T (i + 1) 3 := rdP_succ T i 3
  have h2 : rdP T (i + 1) 3 = rdP T (i + 1) 1 + 2 ^ 8 * rdP T (i + 2) 2 := rdP_succ T (i + 1) 2
  have h3 : rdP T (i + 2) 2 = rdP T (i + 2) 1 + 2 ^ 8 * rdP T (i + 3) 1 := rdP_succ T (i + 2) 1
  rw [h1, h2, h3]

end RV2Lean.Contract.Truth
namespace RV2Lean.Contract
open Truth

/-- The word of `n` bytes at place `i` of a table that is given as one number. -/
def V.tab (T n i : Nat) : Nat := rdP T i n

/-- The part `[lo, lo + len)` of a memory block holds the table `T`. -/
structure Tab (start : Nat → Nat) (lo len T : Nat) : Prop where
  bytes : ∀ i, i < len → start (lo + i) % 256 = rdP T i 1

/-- One evaluation by the kernel for a whole table. -/
theorem tab_of {start : Nat → Nat} {g : Seg} {lo len T : Nat} (hs : start = g.byte)
    (h : Nat.beq (rdP g.bits lo len) T = true) : Tab start lo len T := by
  constructor; intro i hi
  subst hs
  rw [← Nat.eq_of_beq_eq_true h]
  apply Nat.eq_of_testBit_eq; intro b
  show (g.bits >>> (8 * (lo + i)) % 256 % 2 ^ 8).testBit b = _
  rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, rdP_bit, rdP_bit]
  by_cases hb : b < 8
  · have h2 : 8 * i + b < 8 * len := by omega
    rw [decide_eq_true hb, decide_eq_true h2, show 8 * lo + (8 * i + b) = 8 * (lo + i) + b by omega]
  · rw [decide_eq_false hb]; simp

/-- A load from a table. -/
theorem tab_word {start : Nat → Nat} {lo len T n i j : Nat} (h : Tab start lo len T)
    (hn : (Nat.beq n 1 || Nat.beq n 2 || Nat.beq n 4) = true) (hj : j = i + lo) (hi : i + n ≤ len) :
    word n (cell .nil start) j = V.tab T n i := by
  subst hj
  have b (k : Nat) (hk : i + k < len) : cell .nil start (i + lo + k) % 256 = rdP T (i + k) 1 := by
    have := h.bytes _ hk
    rwa [show lo + (i + k) = i + lo + k by omega] at this
  have z : (0 : Nat) % 256 = 0 := rfl
  have hn : (n = 1 ∨ n = 2) ∨ n = 4 := by
    simp only [Bool.or_eq_true] at hn
    exact hn.imp (·.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true) Nat.eq_of_beq_eq_true
  rcases hn with (rfl | rfl) | rfl
  · have b0 := b 0 (by omega)
    rw [word_one]; unfold V.cat V.tab
    rw [show cell .nil start (i + lo) % 256 = _ from b0]; simp
  · have b0 := b 0 (by omega)
    have b1 := b 1 (by omega)
    rw [word_two]; unfold V.cat V.tab
    rw [show cell .nil start (i + lo) % 256 = _ from b0, b1, rdP2]; simp
  · have b0 := b 0 (by omega)
    have b1 := b 1 (by omega)
    have b2 := b 2 (by omega)
    have b3 := b 3 (by omega)
    rw [word_four]; unfold V.cat V.tab
    rw [show cell .nil start (i + lo) % 256 = _ from b0, b1, b2, b3, rdP4]
    simp only [Nat.add_zero, Nat.reducePow]; omega

theorem lt_tab {T n i m : Nat} (e : 2 ^ (8 * n) = m) : V.tab T n i < m := e ▸ rdP_lt T i n

/-- A value from a table is at most the largest entry that the index can reach. -/
theorem tab_le {T n S N B i : Nat} (hi : i < N * S) (hs : i % S = 0)
    (hB : ∀ e, e < N → Nat.ble (rdP T (e * S) n) B = true) : V.tab T n i < B + 1 := by
  have hd : i / S * S = i := by have := Nat.div_add_mod i S; rw [hs, Nat.add_zero, Nat.mul_comm] at this; exact this
  have he : i / S < N := Nat.lt_of_not_le fun hle => by
    have := Nat.mul_le_mul_right S hle
    rw [hd] at this; omega
  have := Nat.le_of_ble_eq_true (hB _ he)
  rw [hd] at this
  exact Nat.lt_succ_of_le this

/-- A mask that only clears low bits. -/
theorem and_high {a M m : Nat} (ha : a < 4294967296) (hM : Nat.beq (M + 2 ^ m) 4294967296 = true) :
    V.and a M = a / 2 ^ m * 2 ^ m := by
  have hM := Nat.eq_of_beq_eq_true hM
  have hm : m ≤ 32 := by
    refine Nat.le_of_not_lt fun h => ?_
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show 33 ≤ m from h)
    simp only [Nat.reducePow] at this; omega
  unfold V.and
  apply Nat.eq_of_testBit_eq; intro b
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  have e : M = 2 ^ m * (2 ^ (32 - m) - 1) := by
    rw [Nat.mul_sub, ← Nat.pow_add, show m + (32 - m) = 32 by omega]; simp only [Nat.reducePow]; omega
  rw [e, Nat.mul_comm, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h : m ≤ b
  · rw [show b - m + m = b by omega, decide_eq_true h]
    by_cases h' : b < 32
    · rw [decide_eq_true (show b - m < 32 - m by omega)]; simp
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (n := 2) (by omega) (show 32 ≤ b by omega)))]; simp
  · rw [decide_eq_false h]; simp

/-- The same for a word that is shifted down first: the entry size times a quotient. -/
theorem and_shr {x k M m Q R : Nat} (hx : x < 4294967296) (hM : Nat.beq (M + 2 ^ m) 4294967296 = true)
    (hQ : 2 ^ (k % 32 + m) = Q) (hR : 2 ^ m = R) : V.and (V.shr x k) M = x / Q * R := by
  rw [and_high (V.shr_lt k hx) hM, ← hQ, ← hR, Nat.pow_add, ← Nat.div_div_eq_div_mul]; rfl

theorem tab_fits {i lo n m z : Nat} (h : i < m) (k : Nat.ble (m - 1 + lo + n) z = true) : i + lo + n ≤ z := by
  have := Nat.le_of_ble_eq_true k; omega
theorem tab_in {i n m l : Nat} (h : i < m) (e : m - 1 + n = l) : i + n ≤ l := by omega

end RV2Lean.Contract
namespace RV2Lean.Contract.Truth

/-! ### Bit planes of a function of an index -/

/-- Bit `j` of the planes is the number `v`. -/
def eqBits (v j : Nat) : List Nat → Bool
  | [] => Nat.beq v 0
  | p :: ps => Nat.beq (Nat.land (Nat.shiftRight p j) 1) (v % 2) && eqBits (v / 2) j ps

theorem eqBits_val : ∀ (P : List Nat) (v j : Nat), eqBits v j P = true → val j P = v
  | [], v, j, h => by
    simp only [eqBits] at h
    have hv := Nat.eq_of_beq_eq_true h
    subst hv; rfl
  | p :: ps, v, j, h => by
    simp only [eqBits, Bool.and_eq_true] at h
    have h1 : (p >>> j) &&& 1 = v % 2 := Nat.eq_of_beq_eq_true h.1
    have h2 := eqBits_val ps _ _ h.2
    have h3 : (p.testBit j).toNat = v % 2 := by
      rw [Nat.toNat_testBit, ← h1, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    simp only [val, h2, h3]; omega

/-- The planes hold `F` on a stretch of indices. One stretch is one check of the kernel, so that what it keeps of the
numbers of one stretch is given back before the next. -/
theorem planes_part {F : Nat → Nat} {Pl : List Nat} {j0 m : Nat}
    (h : allB m (fun i => eqBits (F (j0 + i)) (j0 + i) Pl) = true) : ∀ i, i < m → val (j0 + i) Pl = F (j0 + i) :=
  fun i hi => eqBits_val Pl _ _ (allB_spec _ h i hi)

theorem upto_zero {Q : Nat → Prop} : ∀ j, j < 0 → Q j := fun _ h => absurd h (Nat.not_lt_zero _)
theorem upto_more {Q : Nat → Prop} {n m : Nat} (h : ∀ j, j < n → Q j) (h' : ∀ i, i < m → Q (n + i)) : ∀ j, j < n + m → Q j := by
  intro j hj
  by_cases hn : j < n
  · exact h j hn
  · have := h' (j - n) (by omega)
    rwa [show n + (j - n) = j by omega] at this
theorem part_of {p : Nat → Bool} {j0 m : Nat} (h : allB m (fun i => p (j0 + i)) = true) : ∀ i, i < m → p (j0 + i) = true :=
  fun i hi => allB_spec _ h i hi

/-! ### Blocks of a truth table -/

/-- `2 ^ o` bits of each table from bit `a` are the bits of the planes from bit `c`. `M` is `2 ^ 2 ^ o - 1`. -/
def eqSl (a c M : Nat) : List Nat → List Nat → Bool
  | z :: zs, p :: ps => Nat.beq (Nat.land (Nat.shiftRight z a) M) (Nat.land (Nat.shiftRight p c) M) && eqSl a c M zs ps
  | [], [] => true
  | _, _ => false

theorem eqSl_val {o : Nat} : ∀ (Z P : List Nat) (a c : Nat), eqSl a c (2 ^ 2 ^ o - 1) Z P = true →
    ∀ l, l < 2 ^ o → val (a + l) Z = val (c + l) P
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _, _ => by simp [eqSl] at h
  | _ :: _, [], _, _, h, _, _ => by simp [eqSl] at h
  | z :: zs, p :: ps, a, c, h, l, hl => by
    simp only [eqSl, Bool.and_eq_true] at h
    have h1 := Nat.eq_of_beq_eq_true h.1
    have h2 := eqSl_val zs ps a c h.2 l hl
    have h3 : z.testBit (a + l) = p.testBit (c + l) := by
      have := congrArg (fun x => Nat.testBit x l) h1
      simp only [tland, tshr, Nat.testBit_two_pow_sub_one, decide_eq_true hl, Bool.and_true] at this
      exact this
    simp only [val, h2, h3]

/-- Block `h` of the tables is the stretch of the planes that starts at `base h`, and that stretch is inside the planes. -/
def blkOk (o n : Nat) (base : Nat → Nat) (Z Pl : List Nat) (h : Nat) : Bool :=
  Nat.ble (base h + 2 ^ o) n && eqSl (h * 2 ^ o) (base h) (2 ^ 2 ^ o - 1) Z Pl

/-- Every table is below `2 ^ b`. -/
def allLtB (b : Nat) : List Nat → Bool
  | [] => true
  | z :: zs => Nat.blt z (2 ^ b) && allLtB b zs

theorem val_zero_of_lt {a b : Nat} (hab : b ≤ a) : ∀ Z, allLtB b Z = true → val a Z = 0
  | [], _ => rfl
  | z :: zs, h => by
    simp only [allLtB, Bool.and_eq_true, Nat.blt_eq] at h
    have hz : z.testBit a = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by omega) hab))
    simp [val, hz, val_zero_of_lt hab zs h.2]

/-- The block rule. The only input `t` is the whole assignment. In the blocks below `H` the value is `F` at an index that
starts at `base` of the block and runs with the low `o` bits; the tables are checked block by block against the planes of
`F`. Above `H` the tables are 0. -/
theorem TV.blk {a N o H n t : Nat} {Z Pl : List Nat} {F base : Nat → Nat}
    (ha : a < 2 ^ N) (hat : a / 2 ^ 0 % 2 ^ N = t)
    (hPl : ∀ j, j < n → val j Pl = F j)
    (hB : ∀ h, h < H → blkOk o n base Z Pl h = true)
    (hZ : allLtB (H * 2 ^ o) Z = true) :
    TV a Z (if t / 2 ^ o < H then F (base (t / 2 ^ o) + t % 2 ^ o) else 0) := by
  have e : t = a := by rw [← hat, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt ha]
  rw [e]
  show val a Z = _
  by_cases h : a / 2 ^ o < H
  · rw [ite_eq_left h]
    have hb := hB _ h
    simp only [blkOk, Bool.and_eq_true] at hb
    have h1 := Nat.le_of_ble_eq_true hb.1
    have hl : a % 2 ^ o < 2 ^ o := Nat.mod_lt _ (Nat.two_pow_pos o)
    have h2 := eqSl_val Z Pl _ _ hb.2 _ hl
    have e2 : a / 2 ^ o * 2 ^ o + a % 2 ^ o = a := by rw [Nat.mul_comm]; exact Nat.div_add_mod a (2 ^ o)
    rw [e2] at h2
    rw [h2]; exact hPl _ (by omega)
  · rw [ite_eq_right h]
    have h' : H ≤ a / 2 ^ o := Nat.le_of_not_lt h
    exact val_zero_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ h') (Nat.div_mul_le_self a (2 ^ o))) Z hZ

theorem ite_pos' {c : Prop} [Decidable c] (h : c) (x y : Nat) : (if c then x else y) = x := by simp [h]

/-- Values of `F` on a stretch as one number, 64 bits each: for the search, not for a proof. -/
def packVals (F : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | j, m + 1 => F j + 2 ^ 64 * packVals F (j + 1) m

/-- A signed value as a number: negative values give 0. -/
theorem tn_toInt_toNat {w : Nat} (x : BitVec w) : x.toInt.toNat = if 2 * x.toNat < 2 ^ w then x.toNat else 0 := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  by_cases h : 2 * x.toNat < 2 ^ w
  · simp only [ite_eq_left h]; omega
  · simp only [ite_eq_right h]; omega

/-! Linear arithmetic takes a conditional value as an unknown: its two cases as implications. -/
theorem ite_imp_pos {α : Type} {c : Prop} [Decidable c] (a b : α) : c → (if c then a else b) = a := fun h => by simp [h]
theorem ite_imp_neg {α : Type} {c : Prop} [Decidable c] (a b : α) : ¬ c → (if c then a else b) = b := fun h => by simp [h]
theorem eq_ite_pos {α : Type} {c : Prop} [Decidable c] {t a b : α} (h : t = if c then a else b) : c → t = a := fun hc => h.trans (by simp [hc])
theorem eq_ite_neg {α : Type} {c : Prop} [Decidable c] {t a b : α} (h : t = if c then a else b) : ¬ c → t = b := fun hc => h.trans (by simp [hc])

/-! ### A signed value against a literal: both moved by `2 ^ (w - 1)`, as numbers -/

theorem tint_lt_lit {w : Nat} (hw : w ≠ 0) (x : BitVec w) (c : Int) (n : Nat) (h : c + ((2 ^ (w - 1) : Nat) : Int) = (n : Int)) :
    (x.toInt < c) = ((x.toNat + 2 ^ (w - 1)) % 2 ^ w < n) := by
  have e := sext_int hw x
  generalize (x.toNat + 2 ^ (w - 1)) % 2 ^ w = a at *
  generalize 2 ^ (w - 1) = p at *
  apply propext; omega
theorem tint_le_lit {w : Nat} (hw : w ≠ 0) (x : BitVec w) (c : Int) (n : Nat) (h : c + ((2 ^ (w - 1) : Nat) : Int) = (n : Int)) :
    (x.toInt ≤ c) = ((x.toNat + 2 ^ (w - 1)) % 2 ^ w ≤ n) := by
  have e := sext_int hw x
  generalize (x.toNat + 2 ^ (w - 1)) % 2 ^ w = a at *
  generalize 2 ^ (w - 1) = p at *
  apply propext; omega
theorem lit_lt_tint {w : Nat} (hw : w ≠ 0) (x : BitVec w) (c : Int) (n : Nat) (h : c + ((2 ^ (w - 1) : Nat) : Int) = (n : Int)) :
    (c < x.toInt) = (n < (x.toNat + 2 ^ (w - 1)) % 2 ^ w) := by
  have e := sext_int hw x
  generalize (x.toNat + 2 ^ (w - 1)) % 2 ^ w = a at *
  generalize 2 ^ (w - 1) = p at *
  apply propext; omega
theorem lit_le_tint {w : Nat} (hw : w ≠ 0) (x : BitVec w) (c : Int) (n : Nat) (h : c + ((2 ^ (w - 1) : Nat) : Int) = (n : Int)) :
    (c ≤ x.toInt) = (n ≤ (x.toNat + 2 ^ (w - 1)) % 2 ^ w) := by
  have e := sext_int hw x
  generalize (x.toNat + 2 ^ (w - 1)) % 2 ^ w = a at *
  generalize 2 ^ (w - 1) = p at *
  apply propext; omega

/-! ### Comparisons with literals that a bound of the term decides -/

theorem le_of_lb {c L t : Nat} (hc : Nat.ble c L = true) (h : L ≤ t) : c ≤ t := Nat.le_trans (Nat.le_of_ble_eq_true hc) h
theorem lt_of_lb {c L t : Nat} (hc : Nat.ble (c + 1) L = true) (h : L ≤ t) : c < t := Nat.le_trans (Nat.le_of_ble_eq_true hc) h
theorem not_le_of_lb {c L t : Nat} (hc : Nat.ble (c + 1) L = true) (h : L ≤ t) : ¬ t ≤ c := Nat.not_le.2 (lt_of_lb hc h)
theorem not_lt_of_lb {c L t : Nat} (hc : Nat.ble c L = true) (h : L ≤ t) : ¬ t < c := Nat.not_lt.2 (le_of_lb hc h)
theorem le_of_ub {c U t : Nat} (hc : Nat.ble U c = true) (h : t ≤ U) : t ≤ c := Nat.le_trans h (Nat.le_of_ble_eq_true hc)
theorem lt_of_ub {c U t : Nat} (hc : Nat.ble (U + 1) c = true) (h : t ≤ U) : t < c :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_of_le h) (Nat.le_of_ble_eq_true hc)
theorem not_le_of_ub {c U t : Nat} (hc : Nat.ble (U + 1) c = true) (h : t ≤ U) : ¬ c ≤ t := Nat.not_le.2 (lt_of_ub hc h)
theorem not_lt_of_ub {c U t : Nat} (hc : Nat.ble U c = true) (h : t ≤ U) : ¬ c < t := Nat.not_lt.2 (le_of_ub hc h)
theorem band_ff_l {x y : Bool} (h : x = false) : (x && y) = false := by subst h; rfl
theorem band_ff_r {x y : Bool} (h : y = false) : (x && y) = false := by subst h; cases x <;> rfl
theorem band_tt {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by subst hx hy; rfl
theorem bor_tt_l {x y : Bool} (h : x = true) : (x || y) = true := by subst h; rfl
theorem bor_tt_r {x y : Bool} (h : y = true) : (x || y) = true := by subst h; cases x <;> rfl
theorem bor_ff {x y : Bool} (hx : x = false) (hy : y = false) : (x || y) = false := by subst hx hy; rfl
theorem bnot_tt {x : Bool} (h : x = false) : (!x) = true := by subst h; rfl
theorem bnot_ff {x : Bool} (h : x = true) : (!x) = false := by subst h; rfl
theorem dec_tt' {p : Prop} [Decidable p] (h : p) : decide p = true := decide_eq_true h
theorem dec_ff' {p : Prop} [Decidable p] (h : ¬ p) : decide p = false := decide_eq_false h

/-! Values of conditional terms, for the evaluation of a contract by bounds. -/
theorem ite_val_pos {α : Type} {c : Prop} [Decidable c] {a b v : α} (hc : c) (ha : a = v) : (if c then a else b) = v := by simp [hc, ha]
theorem ite_val_neg {α : Type} {c : Prop} [Decidable c] {a b v : α} (hc : ¬ c) (hb : b = v) : (if c then a else b) = v := by simp [hc, hb]
theorem ite_val_same {α : Type} {c : Prop} [Decidable c] {a b v : α} (ha : c → a = v) (hb : ¬ c → b = v) : (if c then a else b) = v := by
  by_cases h : c
  · simp [h, ha h]
  · simp [h, hb h]
theorem cond_val_tt {α : Type} {c : Bool} {a b v : α} (hc : c = true) (ha : a = v) : (bif c then a else b) = v := by subst hc ha; rfl
theorem cond_val_ff {α : Type} {c : Bool} {a b v : α} (hc : c = false) (hb : b = v) : (bif c then a else b) = v := by subst hc hb; rfl
theorem beq_val_tt {a b x y : Nat} (ha : a = x) (hb : b = y) (h : Nat.beq x y = true) : (a == b) = true := by
  subst ha hb; exact beq_iff_eq.2 (Nat.eq_of_beq_eq_true h)
theorem beq_val_ff {a b x y : Nat} (ha : a = x) (hb : b = y) (h : Nat.beq x y = false) : (a == b) = false := by
  subst ha hb; exact beq_eq_false_iff_ne.2 (fun e => by subst e; rw [Nat.beq_refl] at h; cases h)
theorem any_nil_val {α : Type} (f : α → Bool) : List.any [] f = false := rfl
theorem any_cons_val {α : Type} (f : α → Bool) (x : α) (xs : List α) : List.any (x :: xs) f = (f x || List.any xs f) := rfl

end RV2Lean.Contract.Truth
