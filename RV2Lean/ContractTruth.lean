import RV2Lean.ContractNorm
/-!
Truth tables, the exhaustive check of goals about few input bits. From ARM2Lean (`Arm64/Prove/Truth.lean`).

For `N` input bits, a truth table is a number of `2 ^ N` bits: bit `a` is the value under assignment `a`. A number that
depends on the input is a list of truth tables, lowest bit first. Operations on tables are operations on
numbers, which the kernel does with its built-in arithmetic, all assignments at once.
-/
namespace RV2Lean.Contract.Truth

/-! ### Checks of all numbers below a bound -/

def allB : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allB n p
theorem allB_spec {p : Nat → Bool} : ∀ n, allB n p = true → ∀ k < n, p k = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    simp only [allB, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h' | rfl
    · exact allB_spec n h.2 k h'
    · exact h.1

/-- The number that the tables stand for under assignment `a`. -/
def val (a : Nat) : List Nat → Nat
  | [] => 0
  | t :: ts => (t.testBit a).toNat + 2 * val a ts

def andL : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => Nat.land x y :: andL xs ys
  | _, _ => []
def orL : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => Nat.lor x y :: orL xs ys
def xorL : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => Nat.xor x y :: xorL xs ys
/-- `2 ^ w - 1 - x`. `M` is the table of `true`. -/
def notL (M : Nat) : Nat → List Nat → List Nat
  | 0, _ => []
  | w + 1, [] => M :: notL M w []
  | w + 1, x :: xs => Nat.xor M x :: notL M w xs
/-- `x + c`. -/
def incL (c : Nat) : List Nat → List Nat
  | [] => [c]
  | x :: xs => Nat.xor x c :: incL (Nat.land x c) xs
def addL (c : Nat) : List Nat → List Nat → List Nat
  | [], ys => incL c ys
  | x :: xs, [] => incL c (x :: xs)
  | x :: xs, y :: ys => Nat.xor (Nat.xor x y) c :: addL (Nat.lor (Nat.land x y) (Nat.land c (Nat.xor x y))) xs ys
def maskL (c : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => Nat.land c x :: maskL c xs
/-- `x * y`. -/
def mulL (xs : List Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => bif Nat.beq y 0 then 0 :: mulL xs ys else addL 0 (maskL y xs) (0 :: mulL xs ys)
/-- `if c then x else y`. -/
def muxL (M c : Nat) (xs ys : List Nat) : List Nat := orL (maskL c xs) (maskL (Nat.xor M c) ys)
def anyL : List Nat → Nat
  | [] => 0
  | y :: ys => Nat.lor y (anyL ys)
/-- Table of `x ≠ y`. -/
def neL : List Nat → List Nat → Nat
  | [], ys => anyL ys
  | x :: xs, [] => Nat.lor x (anyL xs)
  | x :: xs, y :: ys => Nat.lor (Nat.xor x y) (neL xs ys)
/-- Table of `x < y`, where `l` is the answer for the lower bits. -/
def ltL (M : Nat) : Nat → List Nat → List Nat → Nat
  | l, [], ys => Nat.lor l (anyL ys)
  | l, x :: xs, [] => ltL M (Nat.land (Nat.xor M x) l) xs []
  | l, x :: xs, y :: ys => ltL M (Nat.lor (Nat.land (Nat.xor M x) y) (Nat.land (Nat.xor M (Nat.xor x y)) l)) xs ys
def zerosL : Nat → List Nat → List Nat
  | 0, x => x
  | n + 1, x => 0 :: zerosL n x
/-- Tables of a constant. -/
def litL (M : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, k => (bif Nat.testBit k 0 then M else 0) :: litL M n (k / 2)
/-- Entry `y` of a list of constants, by halves. -/
def tabL (M w : Nat) (get : Nat → Nat) : List Nat → Nat → List Nat
  | [], i => litL M w (get i)
  | y :: ys, i => muxL M y (tabL M w get ys (2 * i + 1)) (tabL M w get ys (2 * i))
def shlL (xs : List Nat) (k : Nat) (M : Nat) : List Nat → List Nat
  | [] => xs
  | y :: ys => shlL (muxL M y (zerosL k xs) xs) (2 * k) M ys
def shrL (xs : List Nat) (k : Nat) (M : Nat) : List Nat → List Nat
  | [] => xs
  | y :: ys => shrL (muxL M y (xs.drop k) xs) (2 * k) M ys
def eqLits : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => bif Nat.beq x y then eqLits xs ys else false
  | _, _ => false

theorem eqLits_eq : ∀ {x y : List Nat}, eqLits x y = true → x = y
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqLits] at h
  | _ :: _, [], h => by simp [eqLits] at h
  | x :: xs, y :: ys, h => by
    simp only [eqLits] at h
    cases h' : Nat.beq x y
    · simp [h'] at h
    · simp only [h', Bool.cond_true] at h
      rw [Nat.eq_of_beq_eq_true h', eqLits_eq h]

section
variable {a M : Nat} {x y : List Nat} {m n : Nat}

theorem two_and (b c : Bool) (u v : Nat) : (b.toNat + 2 * u) &&& (c.toNat + 2 * v) = (b && c).toNat + 2 * (u &&& v) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => cases b <;> cases c <;> simp [Nat.testBit_zero, Nat.add_mod]
  | succ i =>
    have h (d : Bool) (z : Nat) : (d.toNat + 2 * z).testBit (i + 1) = z.testBit i := by
      rw [Nat.testBit_succ]; congr 1; cases d <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega
    simp only [Nat.testBit_and, h]
theorem two_or (b c : Bool) (u v : Nat) : (b.toNat + 2 * u) ||| (c.toNat + 2 * v) = (b || c).toNat + 2 * (u ||| v) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => cases b <;> cases c <;> simp [Nat.testBit_zero, Nat.add_mod]
  | succ i =>
    have h (d : Bool) (z : Nat) : (d.toNat + 2 * z).testBit (i + 1) = z.testBit i := by
      rw [Nat.testBit_succ]; congr 1; cases d <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega
    simp only [Nat.testBit_or, h]
theorem two_xor (b c : Bool) (u v : Nat) : (b.toNat + 2 * u) ^^^ (c.toNat + 2 * v) = (b ^^ c).toNat + 2 * (u ^^^ v) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => cases b <;> cases c <;> simp [Nat.testBit_zero, Nat.add_mod]
  | succ i =>
    have h (d : Bool) (z : Nat) : (d.toNat + 2 * z).testBit (i + 1) = z.testBit i := by
      rw [Nat.testBit_succ]; congr 1; cases d <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega
    simp only [Nat.testBit_xor, h]

@[simp] theorem tland (x y : Nat) : (Nat.land x y).testBit a = (x.testBit a && y.testBit a) := Nat.testBit_and ..
@[simp] theorem tlor (x y : Nat) : (Nat.lor x y).testBit a = (x.testBit a || y.testBit a) := Nat.testBit_or ..
@[simp] theorem tlxor (x y : Nat) : (Nat.xor x y).testBit a = (x.testBit a ^^ y.testBit a) := Nat.testBit_xor ..

theorem val_andL : ∀ x y, val a (andL x y) = val a x &&& val a y
  | [], y => by simp [andL, val]
  | _ :: _, [] => by simp [andL, val]
  | x :: xs, y :: ys => by simp only [andL, val, val_andL xs ys, two_and, tland]
theorem val_orL : ∀ x y, val a (orL x y) = val a x ||| val a y
  | [], y => by simp [orL, val]
  | _ :: _, [] => by simp [orL, val]
  | x :: xs, y :: ys => by simp only [orL, val, val_orL xs ys, two_or, tlor]
theorem val_xorL : ∀ x y, val a (xorL x y) = val a x ^^^ val a y
  | [], y => by simp [xorL, val]
  | _ :: _, [] => by simp [xorL, val]
  | x :: xs, y :: ys => by simp only [xorL, val, val_xorL xs ys, two_xor, tlxor]
theorem val_notL (hM : M.testBit a = true) : ∀ w x, val a x < 2 ^ w → val a (notL M w x) = 2 ^ w - 1 - val a x
  | 0, x, h => by simp [notL, val]
  | w + 1, [], h => by
    have := val_notL hM w [] (by simp [val]; exact Nat.two_pow_pos w)
    simp only [notL, val, hM, this, Bool.toNat_true, Nat.pow_succ]; have := Nat.two_pow_pos w; omega
  | w + 1, x :: xs, h => by
    simp only [val, Nat.pow_succ] at h
    have := val_notL hM w xs (by omega)
    simp only [notL, val, tlxor, hM, this, Nat.pow_succ]
    cases h' : x.testBit a <;> simp only [h', Bool.toNat_true, Bool.toNat_false, Bool.xor_false, Bool.xor_true, Bool.not_true] at * <;> omega
theorem val_incL : ∀ (c : Nat) (x : List Nat), val a (incL c x) = val a x + (c.testBit a).toNat
  | c, [] => by simp [incL, val]
  | c, x :: xs => by
    simp only [incL, val, val_incL, tlxor, tland]
    cases x.testBit a <;> cases c.testBit a <;> simp <;> omega
theorem val_addL : ∀ (c : Nat) (x y : List Nat), val a (addL c x y) = val a x + val a y + (c.testBit a).toNat
  | c, [], y => by simp [addL, val_incL, val]
  | c, x :: xs, [] => by simp [addL, val_incL, val]
  | c, x :: xs, y :: ys => by
    simp only [addL, val, val_addL, tlxor, tland, tlor]
    cases x.testBit a <;> cases y.testBit a <;> cases c.testBit a <;> simp <;> omega
theorem val_maskL (c : Nat) : ∀ x, val a (maskL c x) = if c.testBit a then val a x else 0
  | [] => by simp [maskL, val]
  | x :: xs => by simp only [maskL, val, val_maskL, tland]; cases c.testBit a <;> simp
theorem val_mulL (x : List Nat) : ∀ y, val a (mulL x y) = val a x * val a y
  | [] => by simp [mulL, val]
  | y :: ys => by
    simp only [mulL]
    cases h : Nat.beq y 0
    · simp only [Bool.cond_false, val_addL, val_maskL, val, val_mulL, Nat.zero_testBit, Bool.toNat_false, Nat.mul_add]
      cases y.testBit a <;> simp [Nat.mul_left_comm]
    · rw [Nat.eq_of_beq_eq_true h]; simp [val, val_mulL, Nat.mul_left_comm]
theorem val_muxL (hM : M.testBit a = true) (c : Nat) (x y : List Nat) :
    val a (muxL M c x y) = if c.testBit a then val a x else val a y := by
  simp only [muxL, val_orL, val_maskL, tlxor, hM]; cases c.testBit a <;> simp
theorem val_anyL : ∀ x, ((anyL x).testBit a = false) = (val a x = 0)
  | [] => by simp [anyL, val]
  | x :: xs => by
    have := val_anyL xs
    simp only [anyL, val, tlor, Bool.or_eq_false_iff, this]; apply propext
    cases x.testBit a <;> simp <;> omega
theorem val_neL : ∀ x y, ((neL x y).testBit a = false) = (val a x = val a y)
  | [], y => by
    simp only [neL, val_anyL, val]; apply propext; omega
  | x :: xs, [] => by
    have := val_anyL (a := a) xs
    simp only [neL, val, tlor, Bool.or_eq_false_iff, this]; apply propext
    cases x.testBit a <;> simp <;> omega
  | x :: xs, y :: ys => by
    have := val_neL xs ys
    simp only [neL, val, tlor, tlxor, Bool.or_eq_false_iff, this]; apply propext
    cases x.testBit a <;> cases y.testBit a <;> simp <;> omega
theorem val_ltL (hM : M.testBit a = true) : ∀ x y l, ((ltL M l x y).testBit a = true) =
    (val a x < val a y ∨ (val a x = val a y ∧ l.testBit a = true))
  | [], y, l => by
    have := val_anyL (a := a) y
    simp only [ltL, val, tlor]; apply propext
    cases h : (anyL y).testBit a <;> simp only [h] at this <;> cases l.testBit a <;> simp at this ⊢ <;> omega
  | x :: xs, [], l => by
    simp only [ltL, val_ltL hM xs [], val, tland, tlxor, hM]; apply propext
    cases x.testBit a <;> cases l.testBit a <;> simp <;> omega
  | x :: xs, y :: ys, l => by
    simp only [ltL, val_ltL hM xs ys, val, tlor, tland, tlxor, hM]; apply propext
    cases x.testBit a <;> cases y.testBit a <;> cases l.testBit a <;> simp <;> omega
theorem val_zerosL : ∀ n x, val a (zerosL n x) = val a x * 2 ^ n
  | 0, x => by simp [zerosL]
  | n + 1, x => by simp only [zerosL, val, val_zerosL n, Nat.zero_testBit, Bool.toNat_false, Nat.pow_succ]; rw [Nat.zero_add, Nat.mul_comm (2 ^ n) 2]; exact Nat.mul_left_comm _ _ _
theorem val_take : ∀ n x, val a (x.take n) = val a x % 2 ^ n
  | 0, x => by simp [val, Nat.mod_one]
  | n + 1, [] => by simp [val]
  | n + 1, x :: xs => by
    simp only [List.take_succ_cons, val, val_take n, Nat.pow_succ]
    rw [Nat.mul_comm (2 ^ n) 2, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega)]
    cases x.testBit a <;> simp
theorem val_drop : ∀ n x, val a (x.drop n) = val a x / 2 ^ n
  | 0, x => by simp
  | n + 1, [] => by simp [val]
  | n + 1, x :: xs => by
    simp only [List.drop_succ_cons, val, val_drop n, Nat.pow_succ]
    rw [Nat.mul_comm (2 ^ n) 2, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega)]
    cases x.testBit a <;> simp
theorem val_litL (hM : M.testBit a = true) : ∀ n k, val a (litL M n k) = k % 2 ^ n
  | 0, k => by simp [litL, val, Nat.mod_one]
  | n + 1, k => by
    simp only [litL, val, val_litL hM n, Nat.testBit_zero, Nat.pow_succ]
    rw [Nat.mul_comm (2 ^ n) 2, Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h, hM]
theorem val_lt : ∀ x, val a x < 2 ^ x.length
  | [] => by simp [val]
  | x :: xs => by have := val_lt xs; simp only [val, List.length_cons, Nat.pow_succ]; cases x.testBit a <;> simp <;> omega
/-- Value with the highest bit first in the list. -/
def valR (a : Nat) : List Nat → Nat → Nat
  | [], i => i
  | y :: ys, i => valR a ys (2 * i + (y.testBit a).toNat)
theorem val_tabL (hM : M.testBit a = true) (w : Nat) (get : Nat → Nat) : ∀ ys i,
    val a (tabL M w get ys i) = get (valR a ys i) % 2 ^ w
  | [], i => by simp [tabL, valR, val_litL hM]
  | y :: ys, i => by
    simp only [tabL, val_muxL hM, val_tabL hM w get ys, valR]; cases y.testBit a <;> simp
theorem valR_append : ∀ xs ys i, valR a (xs ++ ys) i = valR a ys (valR a xs i)
  | [], _, _ => rfl
  | _ :: xs, ys, _ => by simp only [List.cons_append, valR, valR_append xs ys]
theorem valR_reverse : ∀ x i, valR a x.reverse i = i * 2 ^ x.length + val a x
  | [], i => by simp [valR, val]
  | x :: xs, i => by
    simp only [List.reverse_cons, valR_append, valR_reverse xs, valR, val, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc]
    have : 2 * i * 2 ^ xs.length = i * (2 ^ xs.length * 2) := by rw [Nat.mul_comm 2 i, Nat.mul_assoc, Nat.mul_comm 2]
    rw [this]; omega
theorem val_shlL (hM : M.testBit a = true) : ∀ (y x : List Nat) (k : Nat), val a (shlL x k M y) = val a x * 2 ^ (k * val a y)
  | [], x, k => by simp [shlL, val]
  | y :: ys, x, k => by
    simp only [shlL, val_shlL hM ys, val_muxL hM, val_zerosL, val]
    cases y.testBit a
    · simp [Nat.mul_left_comm, Nat.mul_assoc]
    · simp only [↓reduceIte, Bool.toNat_true, Nat.mul_add, Nat.pow_add, Nat.mul_one, Nat.mul_assoc]; congr 3; rw [Nat.mul_left_comm]
theorem val_shrL (hM : M.testBit a = true) : ∀ (y x : List Nat) (k : Nat), val a (shrL x k M y) = val a x / 2 ^ (k * val a y)
  | [], x, k => by simp [shrL, val]
  | y :: ys, x, k => by
    simp only [shrL, val_shrL hM ys, val_muxL hM, val_drop, val]
    cases y.testBit a
    · simp [Nat.mul_left_comm, Nat.mul_assoc]
    · simp only [↓reduceIte, Bool.toNat_true, Nat.mul_add, Nat.pow_add, Nat.mul_one, Nat.div_div_eq_div_mul]; congr 3
      rw [Nat.mul_left_comm, Nat.mul_assoc]
end

/-! ### Input bits -/

/-- Table of `true` for `n` input bits. -/
def maskT (n : Nat) : Nat := 2 ^ 2 ^ n - 1
/-- Table of input bit `k`. -/
def bitT (k : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bif Nat.beq n k then maskT n * 2 ^ 2 ^ n else Nat.lor (bitT k n) (bitT k n * 2 ^ 2 ^ n)
def varL (n : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | off, w + 1 => bitT off n :: varL n (off + 1) w

theorem maskT_bit {n a : Nat} (h : a < 2 ^ n) : (maskT n).testBit a = true := by
  simp [maskT, Nat.testBit_two_pow_sub_one, h]
theorem bitT_lt (k : Nat) : ∀ n, bitT k n < 2 ^ 2 ^ n
  | 0 => by simp [bitT]
  | n + 1 => by
    have h1 := bitT_lt k n
    have e : 2 ^ 2 ^ (n + 1) = 2 ^ 2 ^ n * 2 ^ 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
    have hp := Nat.two_pow_pos (2 ^ n)
    simp only [bitT]
    cases Nat.beq n k
    · simp only [Bool.cond_false]; rw [e]
      rw [← Nat.pow_add]
      exact Nat.or_lt_two_pow (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)))
        (by rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right h1 hp)
    · simp only [Bool.cond_true, maskT]; rw [e]; exact Nat.mul_lt_mul_of_pos_right (by omega) hp
theorem bitT_bit (k : Nat) : ∀ n a, a < 2 ^ n → k < n → (bitT k n).testBit a = a.testBit k
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, a, ha, hk => by
    simp only [bitT]
    rw [Nat.pow_succ] at ha
    cases h : Nat.beq n k
    · have hne : n ≠ k := fun e => by simp [e] at h
      simp only [Bool.cond_false, tlor, Nat.testBit_mul_two_pow]
      by_cases h1 : a < 2 ^ n
      · rw [bitT_bit k n a h1 (by omega)]
        simp [show ¬ 2 ^ n ≤ a by omega]
      · rw [bitT_bit k n (a - 2 ^ n) (by omega) (by omega), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bitT_lt k n) (Nat.pow_le_pow_right (by omega) (by omega)))]
        have e : a = 2 ^ n + (a - 2 ^ n) := by omega
        simp only [show 2 ^ n ≤ a by omega, decide_true, Bool.true_and, Bool.false_or]
        conv => rhs; rw [e]
        rw [Nat.testBit_two_pow_add_gt (by omega)]
    · have := Nat.eq_of_beq_eq_true h; subst this
      simp only [Bool.cond_true, Nat.testBit_mul_two_pow, maskT, Nat.testBit_two_pow_sub_one]
      by_cases h1 : a < 2 ^ n
      · rw [Nat.testBit_lt_two_pow h1]; simp [show ¬ 2 ^ n ≤ a by omega]
      · have e : a = 2 ^ n + (a - 2 ^ n) := by omega
        have : a.testBit n = true := by
          rw [e, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]; rfl
        rw [this]; simp; omega
theorem val_varL {n a : Nat} (ha : a < 2 ^ n) : ∀ w off, off + w ≤ n → val a (varL n off w) = a / 2 ^ off % 2 ^ w
  | 0, off, _ => by simp [varL, val, Nat.mod_one]
  | w + 1, off, h => by
    simp only [varL, val, val_varL ha w (off + 1) (by omega), bitT_bit off n a ha (by omega)]
    rw [Nat.pow_succ 2 w, Nat.mul_comm (2 ^ w) 2, Nat.mod_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ off) with h | h <;> simp [h]

/-- Several numbers in one. -/
theorem pack_lt {x r w n : Nat} (hx : x < 2 ^ w) (hr : r < 2 ^ n) : x + 2 ^ w * r < 2 ^ (w + n) := by
  rw [Nat.pow_add]
  calc x + 2 ^ w * r < 2 ^ w + 2 ^ w * r := by omega
    _ = 2 ^ w * (r + 1) := by rw [Nat.mul_add]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ hr
theorem pack_head {x r w : Nat} (hx : x < 2 ^ w) : (x + 2 ^ w * r) / 2 ^ 0 % 2 ^ w = x := by
  simp [Nat.mod_eq_of_lt hx]
theorem pack_tail {x r w o u y : Nat} (hx : x < 2 ^ w) (h : r / 2 ^ o % 2 ^ u = y) : (x + 2 ^ w * r) / 2 ^ (w + o) % 2 ^ u = y := by
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hx, Nat.zero_add, h]

/-! ### One rule per operation. `z` is the result as literal tables. -/

/-- `l` stands for `x` under `a`. -/
abbrev TV (a : Nat) (l : List Nat) (x : Nat) : Prop := val a l = x
/-- Table `t` stands for the proposition. -/
abbrev TP (a : Nat) (t : Nat) (p : Prop) : Prop := (t.testBit a = true) = p

section
variable {a M : Nat} {X Y Z : List Nat} {x y : Nat} {w v : Nat} {t t1 t2 : Nat} {p q : Prop}
theorem TV.var {n o : Nat} (ha : a < 2 ^ n) (h : a / 2 ^ o % 2 ^ w = x) (hn : Nat.ble (o + w) n = true) (hz : eqLits (varL n o w) Z = true) : TV a Z x := by
  rw [← eqLits_eq hz, TV, val_varL ha w o (Nat.le_of_ble_eq_true hn), h]
theorem TV.lit (hM : M.testBit a = true) (n : Nat) (h : Nat.blt x (2 ^ n) = true) (hz : eqLits (litL M n x) Z = true) : TV a Z x := by
  rw [← eqLits_eq hz, TV, val_litL hM, Nat.mod_eq_of_lt (by simpa using h)]
theorem TV.add (hx : TV a X x) (hy : TV a Y y) (hz : eqLits (addL 0 X Y) Z = true) : TV a Z (x + y) := by
  rw [← eqLits_eq hz, TV, val_addL, hx, hy]; simp
theorem TV.mul (hx : TV a X x) (hy : TV a Y y) (hz : eqLits (mulL X Y) Z = true) : TV a Z (x * y) := by
  rw [← eqLits_eq hz, TV, val_mulL, hx, hy]
theorem TV.and (hx : TV a X x) (hy : TV a Y y) (hz : eqLits (andL X Y) Z = true) : TV a Z (x &&& y) := by
  rw [← eqLits_eq hz, TV, val_andL, hx, hy]
theorem TV.or (hx : TV a X x) (hy : TV a Y y) (hz : eqLits (orL X Y) Z = true) : TV a Z (x ||| y) := by
  rw [← eqLits_eq hz, TV, val_orL, hx, hy]
theorem TV.xor (hx : TV a X x) (hy : TV a Y y) (hz : eqLits (xorL X Y) Z = true) : TV a Z (x ^^^ y) := by
  rw [← eqLits_eq hz, TV, val_xorL, hx, hy]
theorem TV.mod (k : Nat) (hx : TV a X x) (hk : Nat.beq m (2 ^ k) = true) (hz : eqLits (X.take k) Z = true) : TV a Z (x % m) := by
  rw [← eqLits_eq hz, TV, val_take, hx, Nat.eq_of_beq_eq_true hk]
theorem TV.div (k : Nat) (hx : TV a X x) (hk : Nat.beq m (2 ^ k) = true) (hz : eqLits (X.drop k) Z = true) : TV a Z (x / m) := by
  rw [← eqLits_eq hz, TV, val_drop, hx, Nat.eq_of_beq_eq_true hk]
theorem TV.sub (hM : M.testBit a = true) (k : Nat) (hx : TV a X x) (hy : TV a Y y) (hl : (Nat.ble X.length k && Nat.ble Y.length k) = true)
    (hz : eqLits (maskL (Nat.xor M (ltL M 0 X Y)) ((addL M X (notL M k Y)).take k)) Z = true) : TV a Z (x - y) := by
  simp only [Bool.and_eq_true] at hl
  have h1 : x < 2 ^ k := hx ▸ Nat.lt_of_lt_of_le (val_lt X) (Nat.pow_le_pow_right (by omega) (Nat.le_of_ble_eq_true hl.1))
  have h2 : y < 2 ^ k := hy ▸ Nat.lt_of_lt_of_le (val_lt Y) (Nat.pow_le_pow_right (by omega) (Nat.le_of_ble_eq_true hl.2))
  have h3 := val_ltL hM X Y 0
  rw [hx, hy] at h3
  rw [← eqLits_eq hz, TV, val_maskL, tlxor, hM, val_take, val_addL, val_notL hM k Y (by rw [hy]; exact h2), hx, hy, hM]
  by_cases h : x < y
  · rw [show (ltL M 0 X Y).testBit a = true by rw [h3]; exact .inl h]; simp; omega
  · rw [show (ltL M 0 X Y).testBit a = false by
      cases hc : (ltL M 0 X Y).testBit a
      · rfl
      · rw [hc] at h3; simp at h3; omega]
    simp only [Bool.xor_false, ↓reduceIte, Bool.toNat_true]
    rw [show x + (2 ^ k - 1 - y) + 1 = (x - y) + 2 ^ k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
theorem TV.ite {d : Decidable p} (hM : M.testBit a = true) (hp : TP a t p) (hx : TV a X x) (hy : TV a Y y)
    (hz : eqLits (muxL M t X Y) Z = true) : TV a Z (@_root_.ite Nat p d x y) := by
  rw [← eqLits_eq hz, TV, val_muxL hM, hx, hy]
  by_cases h : p
  · rw [ite_eq_left (hp ▸ h), ite_eq_left h]
  · rw [ite_eq_right (hp ▸ h), ite_eq_right h]
theorem TV.tab {get : Nat → Nat} (hM : M.testBit a = true) (hx : TV a X x) {f : Nat → Nat} (k : Nat)
    (hg : allB (2 ^ k) (fun i => Nat.beq (get i) (f i) && Nat.blt (get i) (2 ^ w)) = true) (hl : Nat.ble X.length k = true)
    (hz : eqLits (tabL M w get X.reverse 0) Z = true) : TV a Z (f x) := by
  have h1 : x < 2 ^ k := hx ▸ Nat.lt_of_lt_of_le (val_lt X) (Nat.pow_le_pow_right (by omega) (Nat.le_of_ble_eq_true hl))
  have h2 := allB_spec _ hg x h1
  simp only [Bool.and_eq_true, Nat.blt_eq] at h2
  rw [← eqLits_eq hz, TV, val_tabL hM, valR_reverse, hx, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt h2.2, Nat.eq_of_beq_eq_true h2.1]
theorem TV.shl (hM : M.testBit a = true) (hx : TV a X x) (hy : TV a Y y) (hz : eqLits (shlL X 1 M Y) Z = true) : TV a Z (x * 2 ^ y) := by
  rw [← eqLits_eq hz, TV, val_shlL hM, hx, hy, Nat.one_mul]
theorem TV.shr (hM : M.testBit a = true) (hx : TV a X x) (hy : TV a Y y) (hz : eqLits (shrL X 1 M Y) Z = true) : TV a Z (x / 2 ^ y) := by
  rw [← eqLits_eq hz, TV, val_shrL hM, hx, hy, Nat.one_mul]
theorem TV.cast (hx : TV a X x) (h : y = x) : TV a X y := h ▸ hx

theorem TP.eq (hM : M.testBit a = true) (hx : TV a X x) (hy : TV a Y y) (hz : Nat.beq (Nat.xor M (neL X Y)) t = true) : TP a t (x = y) := by
  rw [← Nat.eq_of_beq_eq_true hz, TP, tlxor, hM, ← hx, ← hy, ← val_neL X Y]
  cases (neL X Y).testBit a <;> simp
theorem TP.lt (hM : M.testBit a = true) (hx : TV a X x) (hy : TV a Y y) (hz : Nat.beq (ltL M 0 X Y) t = true) : TP a t (x < y) := by
  rw [← Nat.eq_of_beq_eq_true hz, TP, val_ltL hM, hx, hy]; simp
theorem TP.le (hM : M.testBit a = true) (hx : TV a X x) (hy : TV a Y y) (hz : Nat.beq (Nat.xor M (ltL M 0 Y X)) t = true) : TP a t (x ≤ y) := by
  have h := TP.lt hM hy hx (Nat.beq_refl _)
  rw [← Nat.eq_of_beq_eq_true hz, TP, tlxor, hM, ← Nat.not_lt, ← h]
  cases (ltL M 0 Y X).testBit a <;> simp
theorem TP.not (hM : M.testBit a = true) (h : TP a t1 p) (hz : Nat.beq (Nat.xor M t1) t = true) : TP a t (¬ p) := by
  rw [← Nat.eq_of_beq_eq_true hz, TP, tlxor, hM, ← h]; cases t1.testBit a <;> simp
theorem TP.and (h : TP a t1 p) (h' : TP a t2 q) (hz : Nat.beq (Nat.land t1 t2) t = true) : TP a t (p ∧ q) := by
  rw [← Nat.eq_of_beq_eq_true hz, TP, tland, ← h, ← h']; simp
theorem TP.or (h : TP a t1 p) (h' : TP a t2 q) (hz : Nat.beq (Nat.lor t1 t2) t = true) : TP a t (p ∨ q) := by
  rw [← Nat.eq_of_beq_eq_true hz, TP, tlor, ← h, ← h']; simp
theorem TP.imp (hM : M.testBit a = true) (h : TP a t1 p) (h' : TP a t2 q) (hz : Nat.beq (Nat.lor (Nat.xor M t1) t2) t = true) : TP a t (p → q) := by
  rw [← Nat.eq_of_beq_eq_true hz, TP, tlor, tlxor, hM, ← h, ← h']; cases t1.testBit a <;> cases t2.testBit a <;> simp
theorem TP.iff (hM : M.testBit a = true) (h : TP a t1 p) (h' : TP a t2 q) (hz : Nat.beq (Nat.xor M (Nat.xor t1 t2)) t = true) : TP a t (p = q) := by
  rw [← Nat.eq_of_beq_eq_true hz, TP, tlxor, tlxor, hM, ← h, ← h']; cases t1.testBit a <;> cases t2.testBit a <;> simp
theorem TP.tt (hM : M.testBit a = true) : TP a M True := by simp [TP, hM]
theorem TP.ff : TP a 0 False := by simp [TP]
theorem TP.cast (h : TP a t p) (e : q = p) : TP a t q := e ▸ h
theorem TP.get (hM : M.testBit a = true) (h : TP a t p) (hz : Nat.beq t M = true) : p := by
  rw [← h, Nat.eq_of_beq_eq_true hz]; exact hM
end

/-! Words as numbers -/
section
variable {w v : Nat} (x y : BitVec w)
theorem tn_not : (~~~x).toNat = 2 ^ w - 1 - x.toNat := by rw [BitVec.toNat_not]
theorem tn_sub : (x - y).toNat = (x.toNat + (2 ^ w - y.toNat)) % 2 ^ w := by rw [BitVec.toNat_sub, Nat.add_comm]
theorem tn_neg : (-x).toNat = (2 ^ w - x.toNat) % 2 ^ w := BitVec.toNat_neg x
theorem tn_shl (n : Nat) : (x <<< n).toNat = (x.toNat * 2 ^ n) % 2 ^ w := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
theorem tn_shr (n : Nat) : (x >>> n).toNat = x.toNat / 2 ^ n := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
theorem tn_ext (o n : Nat) : (x.extractLsb' o n).toNat = x.toNat / 2 ^ o % 2 ^ n := by rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
theorem tn_app (z : BitVec v) : (x ++ z).toNat = x.toNat * 2 ^ v + z.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt z.isLt, Nat.shiftLeft_eq]
theorem tn_ite {p : Prop} [Decidable p] : (if p then x else y).toNat = if p then x.toNat else y.toNat := by split <;> rfl
theorem msb_true : (x.msb = true) = (2 ^ (w - 1) ≤ x.toNat ∧ w ≠ 0) := by
  rw [BitVec.msb_eq_decide]; apply propext
  cases w with
  | zero => simp [BitVec.of_length_zero]
  | succ w => simp
theorem tn_sext : (x.signExtend v).toNat = (if 2 ^ (w - 1) ≤ x.toNat ∧ w ≠ 0 then x.toNat + (2 ^ (w + v) - 2 ^ w) else x.toNat) % 2 ^ v := by
  by_cases h : x.msb = true
  · have h' := msb_true x ▸ h
    rw [ite_eq_left h', BitVec.signExtend_eq_not_setWidth_not_of_msb_true h, BitVec.toNat_not, BitVec.toNat_setWidth, BitVec.toNat_not]
    have hx := x.isLt
    have hv := Nat.two_pow_pos v
    have hw := Nat.two_pow_pos w
    have hm := Nat.mod_lt (2 ^ w - 1 - x.toNat) hv
    have hd := Nat.div_add_mod (2 ^ w - 1 - x.toNat) (2 ^ v)
    generalize (2 ^ w - 1 - x.toNat) % 2 ^ v = m at *
    generalize (2 ^ w - 1 - x.toNat) / 2 ^ v = q at *
    have hq : q < 2 ^ w := by
      apply Nat.lt_of_le_of_lt (m := 2 ^ v * q) (Nat.le_mul_of_pos_left _ hv); omega
    have e : x.toNat + (2 ^ (w + v) - 2 ^ w) = (2 ^ v - 1 - m) + 2 ^ v * (2 ^ w - 1 - q) := by
      rw [Nat.pow_add, Nat.mul_comm (2 ^ w), Nat.sub_sub (2 ^ w), Nat.mul_sub, Nat.add_comm 1 q, Nat.mul_succ]
      have h3 : 2 ^ v * q + 2 ^ v ≤ 2 ^ v * 2 ^ w := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq
      have h4 : 2 ^ w ≤ 2 ^ v * 2 ^ w := Nat.le_mul_of_pos_left _ hv
      omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · have h' : ¬ (2 ^ (w - 1) ≤ x.toNat ∧ w ≠ 0) := fun hh => h (msb_true x ▸ hh)
    rw [ite_eq_right h', BitVec.signExtend_eq_setWidth_of_msb_false (by simpa using h), BitVec.toNat_setWidth]
theorem tn_asr (n : Nat) : (x.sshiftRight n).toNat = ((x.signExtend (w + n)).toNat / 2 ^ n) % 2 ^ w := by
  rw [show x.sshiftRight n = (x.signExtend (w + n)).extractLsb' n w by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
      show ¬ w ≤ i by omega, decide_false, Bool.not_false, show n + i < w + n by omega]
    ]
  rw [tn_ext]
theorem tn_ror (n : Nat) : (x.rotateRight n).toNat = (x.toNat / 2 ^ (n % w) + x.toNat * 2 ^ (w - n % w)) % 2 ^ w := by
  by_cases h0 : w = 0
  · subst h0; simp [BitVec.of_length_zero]
  have h : n % w < w := Nat.mod_lt _ (by omega)
  rw [BitVec.toNat_rotateRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  generalize n % w = k at *
  have hx := x.isLt
  have e : 2 ^ w = 2 ^ (w - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have h1 : x.toNat / 2 ^ k < 2 ^ (w - k) := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← e]; exact hx
  rw [e, Nat.mul_comm (2 ^ (w - k)), Nat.mul_mod_mul_right, Nat.or_comm]
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt h1, Nat.shiftLeft_eq, Nat.add_mod, Nat.mul_mod_mul_right]
  have h2 := Nat.mod_lt x.toNat (Nat.two_pow_pos k)
  have h3 : x.toNat % 2 ^ k * 2 ^ (w - k) + 2 ^ (w - k) ≤ 2 ^ k * 2 ^ (w - k) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h2
  have h4 : 2 ^ (w - k) ≤ 2 ^ k * 2 ^ (w - k) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)
  generalize x.toNat % 2 ^ k * 2 ^ (w - k) = m at *
  generalize x.toNat / 2 ^ k = q at *
  generalize 2 ^ (w - k) = P at *
  generalize 2 ^ k * P = l at *
  rw [Nat.mod_eq_of_lt (a := q) (by omega), Nat.mod_eq_of_lt (a := q + m) (by omega), Nat.add_comm]
theorem bv_eq : (x = y) = (x.toNat = y.toNat) := propext BitVec.toNat_inj.symm
theorem bv_lt : (x < y) = (x.toNat < y.toNat) := rfl
theorem bv_le : (x ≤ y) = (x.toNat ≤ y.toNat) := rfl
theorem bit_true (i : Nat) : (x.getLsbD i = true) = (x.toNat / 2 ^ i % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]; simp
theorem tn_boolNat (b : Bool) : b.toNat = if b = true then 1 else 0 := by cases b <;> rfl
theorem tn_ofBool (b : Bool) : (BitVec.ofBool b).toNat = if b = true then 1 else 0 := by cases b <;> rfl
theorem bool_eq (a b : Bool) : (a = b) = ((a = true) = (b = true)) := by cases a <;> cases b <;> simp
theorem ult_true : (x.ult y = true) = (x.toNat < y.toNat) := by simp [BitVec.ult]
theorem ule_true : (x.ule y = true) = (x.toNat ≤ y.toNat) := by simp [BitVec.ule]
end

def allZero : List Nat → Bool
  | [] => true
  | x :: xs => bif Nat.beq x 0 then allZero xs else false
theorem val_allZero {a : Nat} : ∀ x, allZero x = true → val a x = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [allZero] at h
    cases h' : Nat.beq x 0
    · simp [h'] at h
    · simp only [h', Bool.cond_true] at h
      simp [val, val_allZero xs h, Nat.eq_of_beq_eq_true h']
theorem TV.trim {a x : Nat} {X Z : List Nat} (k : Nat) (hx : TV a X x) (h : allZero (X.drop k) = true) (hz : eqLits (X.take k) Z = true) : TV a Z x := by
  have h1 := val_allZero (a := a) _ h
  rw [val_drop, hx] at h1
  rw [← eqLits_eq hz, TV, val_take, hx, Nat.mod_eq_of_lt]
  rcases Nat.lt_or_ge x (2 ^ k) with h2 | h2
  · exact h2
  · have := Nat.div_pos h2 (Nat.two_pow_pos k); omega
/-- A table at an index whose low bits are 0, as a smaller table. -/
theorem TV.tabLow {a x m : Nat} {X Z : List Nat} {f : Nat → Nat} (k : Nat) (hx : TV a X x) (h : allZero (X.take k) = true) (hm : Nat.beq m (2 ^ k) = true)
    (hz : TV a Z ((fun y => f (y * m)) (x / m))) : TV a Z (f x) := by
  have h1 := val_allZero (a := a) _ h
  rw [val_take, hx, ← Nat.eq_of_beq_eq_true hm] at h1
  have h2 := Nat.div_add_mod x m
  rw [h1, Nat.add_zero, Nat.mul_comm] at h2
  simp only [h2] at hz; exact hz
theorem cond_ite {α} (b : Bool) (x y : α) : (cond b x y) = if b = true then x else y := by cases b <;> rfl
theorem pow_shl (x y : Nat) : x <<< y = x * 2 ^ y := Nat.shiftLeft_eq ..
theorem pow_shr (x y : Nat) : x >>> y = x / 2 ^ y := Nat.shiftRight_eq_div_pow ..
theorem and_tt (x y : Bool) : ((x && y) = true) = (x = true ∧ y = true) := by simp
theorem or_tt (x y : Bool) : ((x || y) = true) = (x = true ∨ y = true) := by simp
theorem not_tt (x : Bool) : ((!x) = true) = ¬ (x = true) := by simp
theorem xor_tt (x y : Bool) : ((x ^^ y) = true) = ¬ ((x = true) = (y = true)) := by cases x <;> cases y <;> simp
theorem dec_tt (p : Prop) [Decidable p] : (decide p = true) = p := by simp
theorem beq_tt {α} [BEq α] [LawfulBEq α] (x y : α) : ((x == y) = true) = (x = y) := by simp
theorem bne_tt {α} [BEq α] [LawfulBEq α] (x y : α) : ((x != y) = true) = ¬ (x = y) := by simp
theorem ite_tt (p : Prop) [Decidable p] (x y : Bool) : ((if p then x else y) = true) = ((p → x = true) ∧ (¬ p → y = true)) := by by_cases h : p <;> simp [h]
theorem itep (p a b : Prop) [Decidable p] : (if p then a else b) = ((p → a) ∧ (¬ p → b)) := by by_cases h : p <;> simp [h]
theorem test_tt (x i : Nat) : (x.testBit i = true) = (x / 2 ^ i % 2 = 1) := by rw [Nat.testBit_eq_decide_div_mod_eq]; simp
theorem eq_ff (b : Bool) : (b = false) = ¬ (b = true) := by cases b <;> simp
theorem sext_int {w : Nat} (hw : w ≠ 0) (x : BitVec w) : x.toInt = ((x.toNat + 2 ^ (w - 1)) % 2 ^ w : Nat) - (2 ^ (w - 1) : Nat) := by
  cases w with
  | zero => exact absurd rfl hw
  | succ w =>
    have hx := x.isLt
    have hp := Nat.two_pow_pos w
    rw [BitVec.toInt_eq_toNat_cond]
    have e : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
    generalize 2 ^ (w + 1) = q at *
    simp only [Nat.add_sub_cancel]
    by_cases h : 2 * x.toNat < q
    · rw [ite_eq_left h, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [ite_eq_right h, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
theorem slt_tt {w : Nat} (x y : BitVec w) : (x.slt y = true) = ((x.toNat + 2 ^ (w - 1)) % 2 ^ w < (y.toNat + 2 ^ (w - 1)) % 2 ^ w) := by
  by_cases hw : w = 0
  · subst hw; simp [BitVec.of_length_zero, BitVec.slt]
  simp only [BitVec.slt, sext_int hw, decide_eq_true_eq]; apply propext; omega
theorem sle_tt {w : Nat} (x y : BitVec w) : (x.sle y = true) = ((x.toNat + 2 ^ (w - 1)) % 2 ^ w ≤ (y.toNat + 2 ^ (w - 1)) % 2 ^ w) := by
  by_cases hw : w = 0
  · subst hw; simp [BitVec.of_length_zero, BitVec.sle]
  simp only [BitVec.sle, sext_int hw, decide_eq_true_eq]; apply propext; omega
theorem tint_eq {w : Nat} (x y : BitVec w) : (x.toInt = y.toInt) = (x.toNat = y.toNat) := by
  apply propext; rw [BitVec.toInt_inj, BitVec.toNat_inj]
/-! Digits of a sum `a + 2 ^ j * r` with `a < 2 ^ j` -/
theorem sum_div {a r c m : Nat} (j k : Nat) (ha : a < 2 ^ j) (hc : Nat.beq c (2 ^ j) = true) (hm : Nat.beq m (2 ^ k) = true) (h : Nat.ble j k = true) :
    (a + c * r) / m = r / 2 ^ (k - j) := by
  rw [Nat.eq_of_beq_eq_true hc, Nat.eq_of_beq_eq_true hm]
  have : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← Nat.pow_add]; congr 1; have := Nat.le_of_ble_eq_true h; omega
  rw [this, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt ha, Nat.zero_add]
theorem sum_mod {a r c m : Nat} (j k : Nat) (ha : a < 2 ^ j) (hc : Nat.beq c (2 ^ j) = true) (hm : Nat.beq m (2 ^ k) = true) (h : Nat.ble j k = true) :
    (a + c * r) % m = a + 2 ^ j * (r % 2 ^ (k - j)) := by
  rw [Nat.eq_of_beq_eq_true hc, Nat.eq_of_beq_eq_true hm]
  have : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← Nat.pow_add]; congr 1; have := Nat.le_of_ble_eq_true h; omega
  rw [this, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt ha, Nat.zero_add, Nat.mod_eq_of_lt ha]
theorem sum_low {a r c m : Nat} (j k : Nat) (hc : Nat.beq c (2 ^ j) = true) (hm : Nat.beq m (2 ^ k) = true) (h : Nat.ble k j = true) :
    (a + c * r) % m = a % 2 ^ k := by
  rw [Nat.eq_of_beq_eq_true hc, Nat.eq_of_beq_eq_true hm]
  have : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← Nat.pow_add]; congr 1; have := Nat.le_of_ble_eq_true h; omega
  rw [this, Nat.mul_assoc, Nat.add_mul_mod_self_left]
theorem div_low {x d m : Nat} (k n : Nat) (hd : Nat.beq d (2 ^ k) = true) (hm : Nat.beq m (2 ^ n) = true) :
    x / d % m = x % 2 ^ (k + n) / 2 ^ k := by
  rw [Nat.eq_of_beq_eq_true hd, Nat.eq_of_beq_eq_true hm, Nat.pow_add, Nat.mod_mul_right_div_self]
theorem tn_lt {w : Nat} (x : BitVec w) (j : Nat) (h : Nat.ble w j = true) : x.toNat < 2 ^ j :=
  Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_of_ble_eq_true h))

/-- `x` times the matrix with these rows, over bits. -/
def linTab (base : Nat) : List Nat → Nat → Nat
  | [], _ => base
  | r :: rs, i => linTab (bif Nat.testBit i 0 then Nat.xor base r else base) rs (i / 2)
/-- Tables of `linTab`. -/
def linL (M w : Nat) : List Nat → List Nat → List Nat → List Nat
  | b, r :: rs, y :: ys => linL M w (xorL b (maskL y (litL M w r))) rs ys
  | b, _, _ => b
theorem linTab_xor : ∀ (rs : List Nat) (b c i : Nat), linTab (b ^^^ c) rs i = b ^^^ linTab c rs i
  | [], _, _, _ => rfl
  | r :: rs, b, c, i => by
    simp only [linTab]
    cases Nat.testBit i 0
    · simp only [Bool.cond_false]; rw [linTab_xor rs]
    · simp only [Bool.cond_true]; rw [show Nat.xor (b ^^^ c) r = b ^^^ (Nat.xor c r) from Nat.xor_assoc .., linTab_xor rs]
theorem linTab_zero : ∀ (rs : List Nat) (b : Nat), linTab b rs 0 = b
  | [], _ => rfl
  | r :: rs, b => by simp [linTab, linTab_zero rs]
def allLt (w : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => bif Nat.blt x (2 ^ w) then allLt w xs else false
theorem val_linL {a M : Nat} (hM : M.testBit a = true) (w : Nat) : ∀ (rs b ys : List Nat), allLt w rs = true → ys.length ≤ rs.length →
    val a (linL M w b rs ys) = linTab (val a b) rs (val a ys)
  | [], b, [], _, _ => by simp [linL, linTab]
  | [], b, _ :: _, _, h => by simp at h
  | r :: rs, b, [], _, _ => by simp only [linL, val, linTab_zero]
  | r :: rs, b, y :: ys, hr, h => by
    simp only [allLt] at hr
    cases h' : Nat.blt r (2 ^ w)
    · simp [h'] at hr
    simp only [h', Bool.cond_true] at hr
    have h1 : r < 2 ^ w := by simpa using h'
    simp only [linL, linTab, val]
    rw [val_linL hM w rs _ ys hr (by simpa using h), val_xorL, val_maskL, val_litL hM, Nat.mod_eq_of_lt h1]
    have e : ((y.testBit a).toNat + 2 * val a ys) / 2 = val a ys := by cases y.testBit a <;> simp <;> omega
    rw [e]
    congr 1
    cases y.testBit a <;> simp [Nat.testBit_zero, Nat.add_mod] <;> rfl
theorem TV.tabLin {a M x w : Nat} {X Z : List Nat} (hM : M.testBit a = true) (hx : TV a X x) {f : Nat → Nat} (k b : Nat) (rs : List Nat)
    (hg : allB (2 ^ k) (fun i => Nat.beq (linTab b rs i) (f i)) = true) (hl : (Nat.ble X.length k && Nat.beq rs.length k && Nat.blt b (2 ^ w) && allLt w rs) = true)
    (hz : eqLits (linL M w (litL M w b) rs X) Z = true) : TV a Z (f x) := by
  simp only [Bool.and_eq_true] at hl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hl
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.eq_of_beq_eq_true h2
  have hlt : x < 2 ^ k := hx ▸ Nat.lt_of_lt_of_le (val_lt X) (Nat.pow_le_pow_right (by omega) h1)
  rw [← eqLits_eq hz, TV, val_linL hM w rs _ X h4 (by omega), val_litL hM, Nat.mod_eq_of_lt (by simpa using h3), hx]
  exact Nat.eq_of_beq_eq_true (allB_spec _ hg x hlt)

end RV2Lean.Contract.Truth
