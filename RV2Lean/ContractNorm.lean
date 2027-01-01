import RV2Lean.ContractMeets

/-! Rewrites for the symbolic run. Each keeps a value short: constants outermost, words
that are made of bytes in the form `V.cat`. -/
namespace RV2Lean.Contract
/-- The bit length of a number: the position of its highest set bit, counted from 1, and 0 for 0. -/
def V.len (x : Nat) : Nat := if x = 0 then 0 else Nat.log2 x + 1
/-- The low `k` bits set. -/
def V.ones (k : Nat) : Nat := 2 ^ k - 1
end RV2Lean.Contract
namespace RV2Lean.Contract.N

theorem trans3 {a b c : Nat} (h : a = b) (k : b = c) : a = c := h.trans k
theorem two (f : Nat → Nat → Nat) {a b c d : Nat} (h : a = c) (k : b = d) : f a b = f c d := by rw [h, k]
theorem one (f : Nat → Nat) {a c : Nat} (h : a = c) : f a = f c := by rw [h]
theorem four {a b c d a' b' c' d' : Nat} (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
    V.cat a b c d = V.cat a' b' c' d' := by rw [ha, hb, hc, hd]

theorem add_zero {x : Nat} (h : x < 4294967296) : V.add x 0 = x := by unfold V.add; omega
theorem zero_add {x : Nat} (h : x < 4294967296) : V.add 0 x = x := by unfold V.add; omega
theorem add_swap (x y : Nat) : V.add x y = V.add y x := by unfold V.add; rw [Nat.add_comm]
theorem add_lit {a b c : Nat} (x : Nat) (h : (a + b) % 4294967296 = c) : V.add (V.add x a) b = V.add x c := by
  unfold V.add; omega
theorem add_left (x a y : Nat) : V.add (V.add x a) y = V.add (V.add x y) a := by unfold V.add; omega
theorem add_right (x a y : Nat) : V.add x (V.add y a) = V.add (V.add x y) a := by unfold V.add; omega
theorem sub_lit {b c : Nat} (x : Nat) (h : (4294967296 - b) % 4294967296 = c) (hb : b ≤ 4294967296) :
    V.sub x b = V.add x c := by unfold V.sub V.add; omega
theorem sub_self {x : Nat} : V.sub x x = 0 := by unfold V.sub; omega
theorem sub_zero {x : Nat} (h : x < 4294967296) : V.sub x 0 = x := by unfold V.sub; omega
theorem sub_left {x a y : Nat} (h : y < 4294967296) : V.sub (V.add x a) y = V.add (V.sub x y) a := by
  unfold V.sub V.add; omega
theorem sub_right {x y a b : Nat} (hy : y < 4294967296) (h : (4294967296 - a) % 4294967296 = b)
    (ha : a < 4294967296) : V.sub x (V.add y a) = V.add (V.sub x y) b := by
  unfold V.sub V.add; omega
theorem sub_cancel {x y : Nat} (hx : x < 4294967296) (hy : y < 4294967296) : V.sub (V.add x y) x = y := by
  unfold V.sub V.add; omega
theorem sub_cancel' {x y : Nat} (hx : x < 4294967296) (hy : y < 4294967296) : V.sub (V.add y x) x = y := by
  unfold V.sub V.add; omega
theorem mul_emod (x y : Int) : (x % 4294967296) * (y % 4294967296) % 4294967296 = x * y % 4294967296 := by
  rw [← Int.mul_emod]
theorem int_mod {a : Nat} (h : a < 4294967296) : V.int a % 4294967296 = (a : Int) := by
  unfold V.int; split <;> omega
theorem nat_cast (x : Int) : ((V.nat x : Nat) : Int) = x % 4294967296 := by unfold V.nat; omega
/-- The usual way to get a remainder from a quotient. -/
theorem sub_div {x y : Nat} (hx : x < 4294967296) (hy : y < 4294967296) :
    V.sub x (V.mul (V.div x y) y) = V.rem x y := by
  have key (a b q : Nat) (hq : (q : Int) = Int.tdiv (V.int a) (V.int b) % 4294967296) (ha : a < 4294967296)
      (hb : b < 4294967296) : ((V.mul q b : Nat) : Int) = (Int.tdiv (V.int a) (V.int b) * V.int b) % 4294967296 := by
    unfold V.mul
    rw [Int.natCast_emod, Int.natCast_mul, hq, ← int_mod hb]
    exact mul_emod _ _
  unfold V.rem
  split
  · rename_i z
    subst z
    unfold V.mul V.sub; rw [Nat.mul_zero]; omega
  · rename_i z
    have k := key x y (V.div x y) (by unfold V.div; rw [ite_eq_right z]; exact nat_cast _) hx hy
    have m := Int.tmod_add_mul_tdiv (V.int x) (V.int y)
    have i := int_mod hx
    rw [Int.mul_comm] at m
    apply Int.ofNat.inj
    change ((V.sub x _ : Nat) : Int) = ((V.nat _ : Nat) : Int)
    rw [nat_cast]
    generalize V.mul (V.div x y) y = q at k ⊢
    generalize Int.tdiv (V.int x) (V.int y) * V.int y = r at k m
    unfold V.sub
    omega
/-- The same with a constant divisor, whatever way the product is written. -/
theorem sub_quot {x y c : Nat} (hx : x < 4294967296) (h : y = c * (x / c)) : V.sub x y = x % c := by
  have := Nat.div_add_mod x c
  rw [← h] at this
  unfold V.sub; omega
theorem quot_add {x y z c m n k : Nat} (h : y = m * (x / c)) (g : z = n * (x / c)) (e : m + n = k)
    (hx : x < 4294967296) (l : k ≤ c) : V.add y z = k * (x / c) := by
  have a := Nat.mul_div_le x c
  have b := Nat.mul_le_mul_right (x / c) l
  subst e h g
  rw [Nat.add_mul] at *
  unfold V.add; exact Nat.mod_eq_of_lt (by omega)
theorem quot_mul {x y c m n k : Nat} (h : y = m * (x / c)) (e : m * n = k)
    (hx : x < 4294967296) (l : k ≤ c) : V.mul y n = k * (x / c) := by
  have a := Nat.mul_div_le x c
  have b := Nat.mul_le_mul_right (x / c) l
  subst e h
  unfold V.mul
  rw [show m * (x / c) * n = m * n * (x / c) by ac_rfl]
  exact Nat.mod_eq_of_lt (by omega)
theorem quot_shl {x y c m n k : Nat} (h : y = m * (x / c)) (e : m * 2 ^ (n % 32) = k)
    (hx : x < 4294967296) (l : k ≤ c) : V.shl y n = k * (x / c) := by
  have := quot_mul h e hx l
  unfold V.mul at this
  exact this
theorem quot_one (x c : Nat) : x / c = 1 * (x / c) := (Nat.one_mul _).symm
theorem sub_divu {x y : Nat} (hx : x < 4294967296) :
    V.sub x (V.mul (V.divu x y) y) = V.remu x y := by
  unfold V.remu V.divu V.mul V.sub
  split
  · rename_i z; subst z; rw [Nat.mul_zero]; omega
  · have d := Nat.div_add_mod x y
    rw [Nat.mul_comm] at d
    generalize x / y * y = q at d ⊢
    omega
theorem and_mask {m k : Nat} (x : Nat) (h : 2 ^ k - 1 = m) : V.and x m = x % 2 ^ k := by
  subst h; exact Nat.and_two_pow_sub_one_eq_mod x k
theorem and_id {x m k : Nat} (h : 2 ^ k - 1 = m) (hx : x < 2 ^ k) : V.and x m = x := by
  rw [and_mask x h, Nat.mod_eq_of_lt hx]
theorem and_zero (x : Nat) : V.and x 0 = 0 := Nat.and_zero x
theorem zero_and (x : Nat) : V.and 0 x = 0 := Nat.zero_and x
theorem and_self (x : Nat) : V.and x x = x := Nat.and_self x
theorem or_zero (x : Nat) : V.or x 0 = x := Nat.or_zero x
theorem zero_or (x : Nat) : V.or 0 x = x := Nat.zero_or x
theorem or_self (x : Nat) : V.or x x = x := Nat.or_self x
theorem xor_zero (x : Nat) : V.xor x 0 = x := Nat.xor_zero x
theorem zero_xor (x : Nat) : V.xor 0 x = x := Nat.zero_xor x
/-- Compilers test two words for being equal by their xor. -/
theorem xor_same (a b : Nat) : (a = b ∧ V.xor a b = 0) ∨ (¬ a = b ∧ ¬ V.xor a b = 0) := by
  unfold V.xor
  by_cases h : a = b
  · subst h; exact .inl ⟨rfl, Nat.xor_self a⟩
  · exact .inr ⟨h, fun e => h (Nat.eq_of_testBit_eq fun i => by
      have := congrArg (fun x => x.testBit i) e
      simpa [Nat.testBit_xor] using this)⟩
theorem xor_self (x : Nat) : V.xor x x = 0 := Nat.xor_self x
theorem shl_zero {x : Nat} (h : x < 4294967296) : V.shl x 0 = x := by
  unfold V.shl; simp only [Nat.zero_mod, Nat.pow_zero, Nat.mul_one]; exact Nat.mod_eq_of_lt h
theorem shr_zero (x : Nat) : V.shr x 0 = x := by unfold V.shr; simp
theorem sra_small {x n : Nat} (h : x < 2147483648) : V.sra x n = V.shr x n := by
  unfold V.sra V.shr; rw [ite_eq_left h]
theorem shr_none {x n m : Nat} (h : x < m) (k : m ≤ 2 ^ (n % 32)) : V.shr x n = 0 :=
  Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h k)
theorem shr_shr {x a b c : Nat} (h : a % 32 + b % 32 = c) (hc : c < 32) : V.shr (V.shr x a) b = V.shr x c := by
  unfold V.shr; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, h, Nat.mod_eq_of_lt hc]
theorem byte_low {a b k : Nat} (h : a % 256 ^ (k + 1) = b % 256 ^ (k + 1)) : V.byte a k = V.byte b k := by
  have e (x : Nat) : V.byte x k = x % 256 ^ (k + 1) / 256 ^ k := by
    unfold V.byte; rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
  rw [e, e, h]
/-- A shifted summand doesn't reach the low bytes. -/
theorem byte_add_shl {h c y k : Nat} (l : 8 * (k + 1) ≤ c % 32) : V.byte (V.add (V.shl h c) y) k = V.byte y k := by
  have p : (256 : Nat) = 2 ^ 8 := by decide
  have d : 256 ^ (k + 1) ∣ 2 ^ (c % 32) := by rw [p, ← Nat.pow_mul]; exact Nat.pow_dvd_pow 2 l
  have m : 256 ^ (k + 1) ∣ 4294967296 :=
    Nat.dvd_trans d (Nat.pow_dvd_pow 2 (Nat.le_of_lt (Nat.mod_lt c (by decide))) : 2 ^ (c % 32) ∣ 2 ^ 32)
  refine byte_low ?_
  unfold V.add V.shl
  rw [Nat.mod_mod_of_dvd _ m, Nat.add_mod, Nat.mod_mod_of_dvd _ m,
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans d (Nat.dvd_mul_left _ h)), Nat.zero_add, Nat.mod_mod]
theorem byte_mod {x m k : Nat} (d : m % 256 ^ (k + 1) = 0) : V.byte (x % m) k = V.byte x k :=
  byte_low (Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero d))
theorem byte_sx16 {x k : Nat} (h : k < 2) : V.byte (V.sx16 x) k = V.byte x k := by
  have : k = 0 ∨ k = 1 := by omega
  unfold V.sx16 V.byte
  rcases this with rfl | rfl <;> split <;> omega
theorem byte_sx8 (x : Nat) : V.byte (V.sx8 x) 0 = V.byte x 0 := by
  unfold V.sx8 V.byte; split <;> omega
theorem shl_twice (x a b : Nat) : V.shl (V.shl x a) b = x * 2 ^ (a % 32 + b % 32) % 4294967296 := by
  unfold V.shl; rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add]
theorem shl_shl {x a b c : Nat} (h : a % 32 + b % 32 = c) (hc : c < 32) : V.shl (V.shl x a) b = V.shl x c := by
  rw [shl_twice, h]; unfold V.shl; rw [Nat.mod_eq_of_lt hc]
theorem shl_out {x a b : Nat} (h : 32 ≤ a % 32 + b % 32) : V.shl (V.shl x a) b = 0 := by
  rw [shl_twice]
  refine Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ?_ (Nat.dvd_mul_left _ x))
  exact Nat.pow_dvd_pow 2 h
theorem mul_one {x : Nat} (h : x < 4294967296) : V.mul x 1 = x := by unfold V.mul; omega
theorem mul_zero (x : Nat) : V.mul x 0 = 0 := by unfold V.mul; simp
theorem mul_swap (x y : Nat) : V.mul x y = V.mul y x := by unfold V.mul; rw [Nat.mul_comm]
theorem mulhu_swap (x y : Nat) : V.mulhu x y = V.mulhu y x := by unfold V.mulhu; rw [Nat.mul_comm]

theorem and_swap (x y : Nat) : V.and x y = V.and y x := Nat.and_comm x y
theorem xor_swap (x y : Nat) : V.xor x y = V.xor y x := Nat.xor_comm x y
theorem or_swap (x y : Nat) : V.or x y = V.or y x := Nat.or_comm x y
theorem and_byte (x : Nat) : V.and x 255 = V.byte x 0 := by
  rw [and_mask (k := 8) _ rfl]; unfold V.byte; rw [Nat.pow_zero, Nat.div_one]
/-- The low bits of a value that is shifted left are 0. -/
theorem mod_shl {z k q : Nat} (h : 2 ^ (k % 32) % q = 0) : V.shl z k % q = 0 := by
  have h1 : q ∣ 2 ^ (k % 32) := Nat.dvd_of_mod_eq_zero h
  have h2 : 2 ^ (k % 32) ∣ 4294967296 := by
    rw [show 4294967296 = 2 ^ 32 by decide]; exact Nat.pow_dvd_pow 2 (Nat.le_of_lt (Nat.mod_lt _ (by decide)))
  unfold V.shl
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_trans h1 h2)]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h1 (Nat.dvd_mul_left _ _))
theorem mod_low {x q : Nat} (h : 256 % q = 0) : V.byte x 0 % q = x % q := by
  unfold V.byte; rw [Nat.pow_zero, Nat.div_one]; exact Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h)
theorem mod_byte (x : Nat) : x % 256 = V.byte x 0 := by
  unfold V.byte; rw [Nat.pow_zero, Nat.div_one]
theorem divu_lit {c : Nat} (x : Nat) (h : Nat.beq c 0 = false) : V.divu x c = x / c := by
  unfold V.divu; rw [ite_eq_right (fun e => by subst e; cases h)]
theorem remu_lit {c : Nat} (x : Nat) (h : Nat.beq c 0 = false) : V.remu x c = x % c := by
  unfold V.remu; rw [ite_eq_right (fun e => by subst e; cases h)]
theorem mod_id {x m : Nat} (h : x < m) : x % m = x := Nat.mod_eq_of_lt h
theorem shl_shr {x a m : Nat} (ha : Nat.blt a 32 = true) (h : 2 ^ (32 - a) = m) :
    V.shr (V.shl x a) a = x % m := by
  have ha : a < 32 := Nat.le_of_ble_eq_true ha
  subst h
  unfold V.shr V.shl
  rw [Nat.mod_eq_of_lt ha, show 4294967296 = 2 ^ (32 - a) * 2 ^ a by
      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt ha)],
    Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (Nat.two_pow_pos a)]
theorem shl_shr_byte (x : Nat) : V.shr (V.shl x 16) 24 = V.byte x 1 := by
  unfold V.shr V.shl V.byte
  rw [show 2 ^ (16 % 32) = 65536 by decide, show 2 ^ (24 % 32) = 16777216 by decide]; omega
theorem shl_sra8 (x : Nat) : V.sra (V.shl x 24) 24 = V.sx8 (V.byte x 0) := by
  unfold V.sra V.shl V.byte V.sx8
  rw [show 2 ^ (24 % 32) = 16777216 by decide, Nat.pow_zero, Nat.div_one]
  split <;> split <;> omega
theorem shl_sra16 (x : Nat) : V.sra (V.shl x 16) 16 = V.sx16 (x % 65536) := by
  unfold V.sra V.shl V.sx16
  rw [show 2 ^ (16 % 32) = 65536 by decide]
  split <;> split <;> omega
theorem slti_lit {a c : Nat} {x : Int} (ha : a < 4294967296) (hc : c < 4294967296) (h : V.int c = x) :
    V.slti a x = V.slt a c := by
  subst h
  unfold V.slti V.slt
  have : V.lts a c = (V.int a < V.int c) := by rw [← V.lts_eq ha hc, V.int_eq ha, V.int_eq hc]
  simp only [this]
theorem sra_or (x n : Nat) : (x < 2147483648 ∧ V.sra x n = x / 2 ^ (n % 32)) ∨
    (¬ x < 2147483648 ∧ V.sra x n = 4294967295 - (4294967295 - x) / 2 ^ (n % 32)) := by
  unfold V.sra; split <;> simp_all
theorem sra_lit {n m : Nat} (x : Nat) (h : 2 ^ (n % 32) = m) : (x < 2147483648 ∧ V.sra x n = x / m) ∨
    (¬ x < 2147483648 ∧ V.sra x n = 4294967295 - (4294967295 - x) / m) := h ▸ sra_or x n
theorem add_exact {a b m n : Nat} (h : a < m) (k : b < n) (l : m + n ≤ 4294967297) : V.add a b = a + b := by
  unfold V.add; exact Nat.mod_eq_of_lt (by omega)
theorem shl_exact {a b m : Nat} (h : a < m) (l : (m - 1) * 2 ^ (b % 32) ≤ 4294967295) : V.shl a b = a * 2 ^ (b % 32) := by
  unfold V.shl
  have := Nat.mul_le_mul_right (2 ^ (b % 32)) (Nat.le_sub_one_of_lt h)
  exact Nat.mod_eq_of_lt (by omega)
theorem mul_exact {a b m n : Nat} (h : a < m) (k : b < n) (l : (m - 1) * (n - 1) ≤ 4294967295) : V.mul a b = a * b := by
  unfold V.mul
  have := Nat.mul_le_mul (Nat.le_sub_one_of_lt h) (Nat.le_sub_one_of_lt k)
  exact Nat.mod_eq_of_lt (by omega)
theorem sub_or {a b : Nat} (h : a < 4294967296) (k : b < 4294967296) :
    (b ≤ a ∧ V.sub a b + b = a) ∨ (a < b ∧ V.sub a b + b = a + 4294967296) := by unfold V.sub; omega
theorem xor_mask {x k m : Nat} (h : 2 ^ k - 1 = m) (hx : x < 2 ^ k) (hm : m < 4294967296) :
    V.xor x m = V.sub m x := by
  subst h
  have := Nat.testBit_two_pow_sub_succ (n := k) (x := x) hx
  unfold V.sub V.xor
  rw [show (4294967296 + (2 ^ k - 1) - x) % 4294967296 = 2 ^ k - (x + 1) by omega]
  apply Nat.eq_of_testBit_eq; intro i
  rw [this i, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases l : i < k
  · simp [l]
  · have : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this, l]
/-- A reduction of a number below twice the modulus, without `%`. -/
theorem mod_or {x m : Nat} (h : x < m + m) : (x < m ∧ x % m = x) ∨ (m ≤ x ∧ x % m + m = x) := by
  by_cases c : x < m
  · exact .inl ⟨c, Nat.mod_eq_of_lt c⟩
  · refine .inr ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
theorem add_or {a b : Nat} (h : a < 4294967296) (k : b < 4294967296) :
    (a + b < 4294967296 ∧ V.add a b = a + b) ∨ (4294967296 ≤ a + b ∧ V.add a b + 4294967296 = a + b) := by unfold V.add; omega
theorem min_or (a b : Nat) : (a ≤ b ∧ min a b = a) ∨ (¬ a ≤ b ∧ min a b = b) := by
  by_cases h : a ≤ b
  · exact .inl ⟨h, Nat.min_eq_left h⟩
  · exact .inr ⟨h, Nat.min_eq_right (by omega)⟩
theorem max_or (a b : Nat) : (a ≤ b ∧ max a b = b) ∨ (¬ a ≤ b ∧ max a b = a) := by
  by_cases h : a ≤ b
  · exact .inl ⟨h, Nat.max_eq_right h⟩
  · exact .inr ⟨h, Nat.max_eq_left (by omega)⟩
theorem ite_or {α : Sort u} (c : Prop) (i : Decidable c) (a b : α) :
    (c ∧ @ite α c i a b = a) ∨ (¬ c ∧ @ite α c i a b = b) := by
  by_cases h : c
  · exact .inl ⟨h, ite_eq_left h⟩
  · exact .inr ⟨h, ite_eq_right h⟩
theorem int_or (a : Nat) : (a < 2147483648 ∧ V.int a = (a : Int)) ∨ (¬ a < 2147483648 ∧ V.int a = (a : Int) - 4294967296) := by
  unfold V.int; split <;> simp_all
theorem nat_or (x : Int) : ((V.nat x : Nat) : Int) = x % 4294967296 := by unfold V.nat; omega
/-- Signed division as the hardware does it, against the floor quotient and remainder. -/
theorem div_or (a b : Nat) : b = 0 ∧ V.div a b = 4294967295 ∨
    ¬ b = 0 ∧ ((V.div a b : Nat) : Int) = (Int.tdiv (V.int a) (V.int b)) % 4294967296 := by
  unfold V.div; split <;> simp_all [nat_or]
theorem rem_or (a b : Nat) : b = 0 ∧ V.rem a b = a ∨
    ¬ b = 0 ∧ ((V.rem a b : Nat) : Int) = (Int.tmod (V.int a) (V.int b)) % 4294967296 := by
  unfold V.rem; split <;> simp_all [nat_or]
theorem ediv_facts (x y : Int) : y ≤ 0 ∨ (0 ≤ x % y ∧ x % y < y ∧
    ((0 ≤ x ∧ 0 ≤ x / y ∧ x / y ≤ x) ∨ (x < 0 ∧ x ≤ x / y ∧ x / y < 0)) ∧
    (y = 1 ∨ ((0 ≤ x ∧ (x = 0 ∨ x / y < x)) ∨ (x < 0 ∧ (x = -1 ∨ x < x / y))))) := by
  by_cases h : y ≤ 0
  · exact .inl h
  have hy : 0 < y := by omega
  have r0 := Int.emod_nonneg x (Int.ne_of_gt hy)
  have r1 := Int.emod_lt_of_pos x hy
  refine .inr ⟨r0, r1, ?_, ?_⟩
  · by_cases p : 0 ≤ x
    · exact .inl ⟨p, Int.ediv_nonneg p (by omega), Int.ediv_le_self _ p⟩
    · refine .inr ⟨by omega, ?_, Int.ediv_neg_of_neg_of_pos (by omega) hy⟩
      apply Int.le_ediv_of_mul_le hy
      calc x * y ≤ x * 1 := Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
        _ = x := Int.mul_one x
  · by_cases o : y = 1
    · exact .inl o
    refine .inr ?_
    by_cases p : 0 ≤ x
    · refine .inl ⟨p, ?_⟩
      by_cases z : x = 0
      · exact .inl z
      · right
        apply Int.ediv_lt_of_lt_mul hy
        calc x = x * 1 := (Int.mul_one x).symm
          _ < x * y := Int.mul_lt_mul_of_pos_left (by omega) (by omega)
    · refine .inr ⟨by omega, ?_⟩
      by_cases z : x = -1
      · exact .inl z
      · right
        have : x + 1 ≤ x / y := by
          apply Int.le_ediv_of_mul_le hy
          calc (x + 1) * y ≤ (x + 1) * 2 := Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
            _ ≤ x := by omega
        omega
theorem tdiv_or (x y : Int) : y ≤ 0 ∨ ((0 ≤ x ∨ x % y = 0) ∧ Int.tdiv x y = x / y ∧ Int.tmod x y = x % y) ∨
    (x < 0 ∧ ¬ x % y = 0 ∧ Int.tdiv x y = x / y + 1 ∧ Int.tmod x y = x % y - y) := by
  by_cases h : y ≤ 0
  · exact .inl h
  refine .inr ?_
  have d := Int.tdiv_eq_ediv (a := x) (b := y)
  have m := Int.tmod_eq_emod (a := x) (b := y)
  have s : y.sign = 1 := Int.sign_eq_one_of_pos (by omega)
  have n : (y.natAbs : Int) = y := by omega
  by_cases c : 0 ≤ x ∨ y ∣ x
  · left
    rw [ite_eq_left c] at d m
    refine ⟨?_, by omega, by omega⟩
    rcases c with c | c
    · exact .inl c
    · exact .inr (Int.emod_eq_zero_of_dvd c)
  · right
    rw [ite_eq_right c] at d m
    refine ⟨by omega, fun z => c (.inr (Int.dvd_of_emod_eq_zero z)), by omega, by omega⟩
theorem mulh_or (a b : Nat) : ((V.mulh a b : Nat) : Int) = (V.int a * V.int b / 4294967296) % 4294967296 := nat_or _
theorem mulhsu_or (a b : Nat) : ((V.mulhsu a b : Nat) : Int) = (V.int a * (b : Int) / 4294967296) % 4294967296 := nat_or _
/-- A 32-bit value read as signed, in the words of the machine. -/
theorem toInt32 (v : BitVec 64) : (BitVec.setWidth 32 v).toInt = V.int (v.toNat % 4294967296) := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_setWidth]
  unfold V.int
  split <;> split <;> omega
theorem not_ne {a b : Nat} (h : ¬ a ≠ b) : a = b := Classical.not_not.mp h

/-- A field of a region, byte by byte. Bytes behind the end count as 0 on both sides. -/
theorem le_slice (l : List (BitVec 8)) (o n : Nat) : CC2Lean.le (CC2Lean.slice l o (n + 1)) =
    (l.getD o 0).toNat + 256 * CC2Lean.le (CC2Lean.slice l (o + 1) n) := by
  unfold CC2Lean.slice
  by_cases h : o < l.length
  · rw [List.drop_eq_getElem_cons h, List.take_succ_cons, CC2Lean.le]
    simp [List.getD, h]
  · have z (k : Nat) : List.drop (o + k) l = [] := List.drop_eq_nil_of_le (by omega)
    have e := z 0
    rw [Nat.add_zero] at e
    rw [e, z 1]
    have : l.getD o 0 = 0 := by simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]
    rw [this]
    simp [CC2Lean.le]
theorem le_none (l : List (BitVec 8)) (o : Nat) : CC2Lean.le (CC2Lean.slice l o 0) = 0 := by simp [CC2Lean.slice, CC2Lean.le]

/-- A field moved up and down again: the high bits are gone, and one shift is left. -/
theorem shl_mask {x a q : Nat} (ha : a ≤ 32) (hq : 2 ^ (32 - a) = q) : x * 2 ^ a % 4294967296 = x % q * 2 ^ a := by
  subst hq
  rw [show 4294967296 = 2 ^ (32 - a) * 2 ^ a by rw [← Nat.pow_add, Nat.sub_add_cancel ha]]
  exact Nat.mul_mod_mul_right _ _ _
theorem shl_shr_up {x a k q d : Nat} (ha : a + 1 ≤ 32) (hq : 2 ^ (32 - a) = q) (hd : k + d = a) :
    V.shr (V.shl x a) k = V.shl (x % q) d := by
  unfold V.shr V.shl
  rw [Nat.mod_eq_of_lt (by omega : a < 32), Nat.mod_eq_of_lt (by omega : k < 32), Nat.mod_eq_of_lt (by omega : d < 32),
    shl_mask (by omega) hq]
  subst hd
  rw [Nat.pow_add, Nat.mul_comm (2 ^ k), ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
  have r : x % q < q := Nat.mod_lt _ (by rw [← hq]; exact Nat.two_pow_pos _)
  refine (Nat.mod_eq_of_lt (?_ : _ < 2 ^ 32)).symm
  calc x % q * 2 ^ d < q * 2 ^ d := Nat.mul_lt_mul_of_pos_right r (Nat.two_pow_pos d)
    _ = 2 ^ (32 - (k + d) + d) := by rw [← hq, Nat.pow_add]
    _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
theorem shl_shr_down {x a k q d : Nat} (hk : k + 1 ≤ 32) (hq : 2 ^ (32 - a) = q) (hd : a + d = k) :
    V.shr (V.shl x a) k = V.shr (x % q) d := by
  unfold V.shr V.shl
  rw [Nat.mod_eq_of_lt (by omega : a < 32), Nat.mod_eq_of_lt (by omega : k < 32), Nat.mod_eq_of_lt (by omega : d < 32),
    shl_mask (by omega) hq]
  subst hd
  rw [Nat.pow_add, Nat.mul_comm (x % q), Nat.mul_div_mul_left _ _ (Nat.two_pow_pos a)]
theorem cat_bytes3 {x : Nat} (h : x < 16777216) : V.cat (V.byte x 0) (V.byte x 1) (V.byte x 2) 0 = x := by
  unfold V.cat V.byte; omega
/-- `xor` keeps the bits apart. -/
theorem mod_xor {a b m : Nat} (k : Nat) (h : 2 ^ k = m) : V.xor a b % m = V.xor (a % m) (b % m) := by
  subst h; exact Nat.xor_mod_two_pow

/-! The low `k` bits, `m = 2 ^ k`, of an operation are those of the operation on the low bits of its operands. -/
theorem low_self (a m : Nat) : a % m = a % m % m := (Nat.mod_mod a m).symm
theorem low_low {a r n m : Nat} (hn : n % m = 0) (ha : a % m = r % m) : a % n % m = r % m := by
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hn), ha]
theorem low_xor {a b r s m : Nat} (k : Nat) (h : 2 ^ k = m) (ha : a % m = r % m) (hb : b % m = s % m) : V.xor a b % m = V.xor r s % m := by
  subst h; unfold V.xor; rw [Nat.xor_mod_two_pow, ha, hb, ← Nat.xor_mod_two_pow]
theorem low_and {a b r s m : Nat} (k : Nat) (h : 2 ^ k = m) (ha : a % m = r % m) (hb : b % m = s % m) : V.and a b % m = V.and r s % m := by
  subst h; unfold V.and; rw [Nat.and_mod_two_pow, ha, hb, ← Nat.and_mod_two_pow]
theorem low_or {a b r s m : Nat} (k : Nat) (h : 2 ^ k = m) (ha : a % m = r % m) (hb : b % m = s % m) : V.or a b % m = V.or r s % m := by
  subst h; unfold V.or; rw [Nat.or_mod_two_pow, ha, hb, ← Nat.or_mod_two_pow]
theorem low_swap {x a b m : Nat} (h : x % m = a % m) (e : a = b) : x % m = b % m := e ▸ h
theorem low_plus {a b r s m : Nat} (ha : a % m = r % m) (hb : b % m = s % m) : (a + b) % m = (r + s) % m := by
  rw [Nat.add_mod, ha, hb, ← Nat.add_mod]
theorem low_times {a b r s m : Nat} (ha : a % m = r % m) (hb : b % m = s % m) : a * b % m = r * s % m := by
  rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]
theorem low_zero {a b m : Nat} (ha : a % m = 0) : a * b % m = 0 % m := by
  rw [Nat.mul_mod, ha, Nat.zero_mul]
theorem low_add {a b r s m : Nat} (hm : 4294967296 % m = 0) (ha : a % m = r % m) (hb : b % m = s % m) : V.add a b % m = (r + s) % m := by
  unfold V.add; rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hm)]; exact low_plus ha hb
theorem low_mul {a b r s m : Nat} (hm : 4294967296 % m = 0) (ha : a % m = r % m) (hb : b % m = s % m) : V.mul a b % m = r * s % m := by
  unfold V.mul; rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hm)]; exact low_times ha hb
theorem low_shl {a b r c m : Nat} (hm : 4294967296 % m = 0) (ha : a % m = r % m) (hc : 2 ^ (b % 32) % m = c % m) : V.shl a b % m = r * c % m := by
  unfold V.shl; rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hm)]; exact low_times ha hc
theorem low_sub {a b r s m : Nat} (hm : 4294967296 % m = 0) (h0 : 0 < m) (hl : b < 4294967296) (ha : a % m = r % m) (hb : b % m = s % m) :
    V.sub a b % m = (r + (m - 1) * s) % m := by
  unfold V.sub
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hm), ← low_plus ha (low_times (Eq.refl ((m - 1) % m)) hb), ← Nat.add_mul_mod_self_right _ b m,
    show 4294967296 + a - b + b * m = 4294967296 + (a + (m - 1) * b) by rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm b m]; have := Nat.le_mul_of_pos_left b h0; omega,
    Nat.add_mod, hm, Nat.zero_add, Nat.mod_mod]
theorem low_cat {a b c d r m : Nat} (hm : 256 % m = 0) (ha : a % m = r % m) : V.cat a b c d % m = r % m := by
  have h : V.cat a b c d % 256 = a % 256 := by unfold V.cat; omega
  rw [← Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hm), h, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hm), ha]

theorem shr_high {x k m q c : Nat} (hx : x < q) (hq : 2 ^ (k % 32) = q) (hc : c * q = m) (hm : m + q ≤ 4294967296) :
    V.shr (V.add x m) k = c := by
  unfold V.shr V.add
  subst hc
  rw [Nat.mod_eq_of_lt (by omega), hq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]
theorem mod_high {x m q : Nat} (hq : 4294967296 % q = 0) (hm : m % q = 0) : V.add x m % q = x % q := by
  unfold V.add
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hq), Nat.add_mod, hm, Nat.add_zero, Nat.mod_mod]

/-! Addresses -/
theorem at_data {b : Obj} {n j a : Nat} (hb : b.base = n) (h : n + j = a) : a = b.base + j := by rw [hb, h]
theorem nonnull {ps : List Nat} {p : Nat} (h : 0 ∉ ps) (k : Nat) (e : ps[k]? = some p) : 0 < p :=
  Nat.pos_of_ne_zero fun z => h (z ▸ List.mem_of_getElem? e)
theorem at_region {p c n len m : Nat} (room : len = 0 ∨ p + len ≤ m) (size : m ≤ 4294967296)
    (hn : Nat.ble 1 n = true) (hb : c + n ≤ len) : V.add p c = p + c := by
  have := Nat.le_of_ble_eq_true hn
  unfold V.add; omega
theorem at_stack {sp c N j n ab m : Nat} (room : N ≤ sp) (top : sp + ab ≤ m) (size : m ≤ 4294967296)
    (h : (c + N) % 4294967296 = j) (hn : Nat.ble 1 n = true) (hN : N < 4294967296)
    (hb : j + n ≤ N + ab) : V.add sp c = sp - N + j := by
  have := Nat.le_of_ble_eq_true hn
  unfold V.add; omega
theorem at_stack0 {sp N : Nat} (room : N ≤ sp) : sp = sp - N + N := by omega
theorem ret {ra : Nat} (h : ra < 4294967296) (e : ra % 2 = 0) :
    V.and (V.add ra 0) 4294967294 = ra ∧ ra % 2 = 0 := by
  refine ⟨?_, e⟩
  rw [add_zero h]
  unfold V.and
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases z : i = 0
  · subst z
    rw [Nat.testBit_zero, e]; rfl
  · by_cases l : i < 32
    · have : ∀ i < 32, i ≠ 0 → (4294967294 : Nat).testBit i = true := by decide
      rw [this i l z, Bool.and_true]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (by
        rw [show 4294967296 = 2 ^ 32 by decide]; exact Nat.pow_le_pow_right (by decide) (by omega)))]
      rfl

/-! Bytes -/
theorem cat_one {a : Nat} (h : a < 256) : V.cat a 0 0 0 = a := by unfold V.cat; omega
theorem to_cat {a : Nat} (h : a < 256) : a = V.cat a 0 0 0 := (cat_one h).symm
theorem shl8 (a b c d : Nat) : V.shl (V.cat a b c d) 8 = V.cat 0 a b c := by
  unfold V.shl V.cat; rw [show 2 ^ (8 % 32) = 256 by decide]; omega
theorem shl16 (a b c d : Nat) : V.shl (V.cat a b c d) 16 = V.cat 0 0 a b := by
  unfold V.shl V.cat; rw [show 2 ^ (16 % 32) = 65536 by decide]; omega
theorem shl24 (a b c d : Nat) : V.shl (V.cat a b c d) 24 = V.cat 0 0 0 a := by
  unfold V.shl V.cat; rw [show 2 ^ (24 % 32) = 16777216 by decide]; omega
theorem shr8 (a b c d : Nat) : V.shr (V.cat a b c d) 8 = V.cat b c d 0 := by
  unfold V.shr V.cat; rw [show 2 ^ (8 % 32) = 256 by decide]; omega
theorem shr16 (a b c d : Nat) : V.shr (V.cat a b c d) 16 = V.cat c d 0 0 := by
  unfold V.shr V.cat; rw [show 2 ^ (16 % 32) = 65536 by decide]; omega
theorem shr24 (a b c d : Nat) : V.shr (V.cat a b c d) 24 = V.cat d 0 0 0 := by
  unfold V.shr V.cat; rw [show 2 ^ (24 % 32) = 16777216 by decide]; omega
theorem mask8 (a b c d : Nat) : V.and (V.cat a b c d) 255 = V.cat a 0 0 0 := by
  rw [and_mask (k := 8) _ rfl]; unfold V.cat; omega
theorem mask16 (a b c d : Nat) : V.and (V.cat a b c d) 65535 = V.cat a b 0 0 := by
  rw [and_mask (k := 16) _ rfl]; unfold V.cat; omega

theorem cat_or (a b c d a' b' c' d' : Nat) :
    V.or (V.cat a b c d) (V.cat a' b' c' d') = V.cat (a ||| a') (b ||| b') (c ||| c') (d ||| d') := by
  have t (n : Nat) (x y p q : Nat) (hp : p < 2 ^ n) (hq : q < 2 ^ n) :
      (p + 2 ^ n * x) ||| (q + 2 ^ n * y) = (p ||| q) + 2 ^ n * (x ||| y) := by
    rw [Nat.add_comm p, Nat.add_comm q, Nat.two_pow_add_eq_or_of_lt hp, Nat.two_pow_add_eq_or_of_lt hq,
      Nat.add_comm, Nat.two_pow_add_eq_or_of_lt (Nat.or_lt_two_pow hp hq)]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or, Nat.testBit_two_pow_mul]
    by_cases c : n ≤ i <;> simp [c, Bool.or_assoc, Bool.or_left_comm]
  have m (x y : Nat) : (x ||| y) % 256 = x % 256 ||| y % 256 := Nat.or_mod_two_pow (n := 8)
  have f (a b c d : Nat) : V.cat a b c d =
      a % 256 + 2 ^ 8 * (b % 256 + 2 ^ 8 * (c % 256 + 2 ^ 8 * (d % 256))) := by unfold V.cat; omega
  have l (x : Nat) : x % 256 < 2 ^ 8 := Nat.mod_lt _ (by decide)
  unfold V.or
  rw [f a, f a', t 8 _ _ _ _ (l _) (l _), t 8 _ _ _ _ (l _) (l _), t 8 _ _ _ _ (l _) (l _), f, m, m, m, m]
theorem or_l (x : Nat) : x ||| 0 = x := Nat.or_zero x
theorem or_r (x : Nat) : 0 ||| x = x := Nat.zero_or x
theorem or_lit {a b c : Nat} (h : a ||| b = c) : a ||| b = c := h

theorem lt_eq {x e m : Nat} (h : x = e) (k : e < m) : x < m := h ▸ k
theorem lt_byte (x k : Nat) : V.byte x k < 256 := Nat.mod_lt _ (by decide)
theorem or_shl {z k y : Nat} (hk : k < 32) (h : y < 2 ^ k) :
    V.or (V.shl z k) y = V.add (V.shl z k) y := by
  have e : V.shl z k = 2 ^ k * (z % 2 ^ (32 - k)) := by
    unfold V.shl
    have : 4294967296 = 2 ^ k * 2 ^ (32 - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hk)]
    rw [Nat.mod_eq_of_lt hk, this, Nat.mul_comm z, Nat.mul_mod_mul_left]
  have l : V.shl z k + y < 4294967296 := by
    have m : z % 2 ^ (32 - k) + 1 ≤ 2 ^ (32 - k) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have : 2 ^ k * (z % 2 ^ (32 - k) + 1) ≤ 2 ^ k * 2 ^ (32 - k) := Nat.mul_le_mul_left _ m
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hk), Nat.mul_add, ← e] at this
    omega
  unfold V.or V.add
  rw [Nat.mod_eq_of_lt l, e, Nat.two_pow_add_eq_or_of_lt h]
/-- Setting high bits above a small number adds them. -/
theorem or_high {x k m : Nat} (hx : x < 2 ^ k) (hk : k + 1 ≤ 32) (hm : V.shl (m / 2 ^ k) k = m) : V.or x m = V.add x m := by
  rw [or_swap, add_swap]
  have := or_shl (z := m / 2 ^ k) (y := x) hk hx
  rwa [hm] at this
theorem and_high {x k m : Nat} (hx : x < 4294967296) (hk : k < 32) (h : 4294967296 - 2 ^ k = m) :
    V.and x m = V.shl (V.shr x k) k := by
  have e : V.shl (V.shr x k) k = 2 ^ k * (x / 2 ^ k) := by
    have := Nat.div_mul_le_self x (2 ^ k)
    unfold V.shl V.shr
    rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  rw [e, ← h]
  have p : 4294967296 - 2 ^ k = 2 ^ k * (2 ^ (32 - k) - 1) := by
    rw [Nat.mul_sub, ← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hk), Nat.mul_one]
  rw [p]
  unfold V.and
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases c : k ≤ i
  · rw [show i - k + k = i by omega]
    by_cases l : i < 32
    · simp [c, show i - k < 32 - k by omega]
    · have : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (by
        rw [show 4294967296 = 2 ^ 32 by decide]; exact Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [c]
/-- Division by a constant as compilers do it: multiply, keep the high word, shift. -/
theorem magic {x M k d : Nat} (hx : x < 4294967296) (hk : k < 32) (l : 2 ^ (32 + k) ≤ d * M)
    (u : d * M ≤ 2 ^ (32 + k) + 2 ^ k) (hd : 0 < d) : V.shr (V.mulhu x M) k = x / d := by
  unfold V.shr V.mulhu
  rw [Nat.mod_eq_of_lt hk, Nat.div_div_eq_div_mul, show 4294967296 * 2 ^ k = 2 ^ (32 + k) by rw [Nat.pow_add]]
  have p : 0 < 2 ^ (32 + k) := Nat.two_pow_pos _
  have dm := Nat.div_add_mod x d
  have ml := Nat.mod_lt x hd
  generalize x / d = q at dm ⊢
  generalize x % d = r at dm ml
  apply Nat.div_eq_of_lt_le
  · -- q * 2^(32+k) ≤ x * M
    calc q * 2 ^ (32 + k) ≤ q * (d * M) := Nat.mul_le_mul_left _ l
      _ = (d * q) * M := by rw [← Nat.mul_assoc, Nat.mul_comm q d]
      _ ≤ x * M := Nat.mul_le_mul_right _ (by omega)
  · -- x * M < (q + 1) * 2^(32+k), after multiplying by d
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    have e1 : d * (x * M) = x * (d * M) := Nat.mul_left_comm _ _ _
    have e2 : x * (d * M) ≤ x * (2 ^ (32 + k) + 2 ^ k) := Nat.mul_le_mul_left _ u
    have e3 : x * 2 ^ k < 2 ^ (32 + k) := by
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos k)
    have e4 : (x + 1) * 2 ^ (32 + k) ≤ (d * q + d) * 2 ^ (32 + k) := Nat.mul_le_mul_right _ (by omega)
    have e5 : d * ((q + 1) * 2 ^ (32 + k)) = (d * q + d) * 2 ^ (32 + k) := by
      rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
    rw [e1, e5]
    rw [Nat.mul_add] at e2
    rw [Nat.add_mul, Nat.one_mul] at e4
    omega
theorem magic0 {x M d : Nat} (hx : x < 4294967296) (l : 4294967296 ≤ d * M)
    (u : d * M ≤ 4294967297) (hd : 0 < d) : V.mulhu x M = x / d := by
  have := magic (k := 0) hx (by decide) (by simpa using l) (by simpa using u) hd
  rwa [shr_zero] at this
theorem mm {a b : Nat} (N c : Nat) (h : a % N = b % N) : a * c % N = b * c % N := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod]
theorem am {a b : Nat} (N c : Nat) (h : a % N = b % N) : (a + c) % N = (b + c) % N := by
  rw [Nat.add_mod, h, ← Nat.add_mod]
/-- Divisibility by a constant as compilers do it: multiply by an inverse, rotate, compare. -/
theorem rot {x M C k d0 t d l : Nat} (hM : M * d0 % 4294967296 = 1)
    (hC : (t * 2 ^ k) % 4294967296 = C) (hk : 0 < k) (hk' : k < 32) (hd : 2 ^ k * d0 = d)
    (hl : 4294967295 / d = l) (hd0 : 0 < d0) :
    ((x + t * d) % 4294967296 % d = 0 ∧ V.add (V.shl (V.add (V.mul x M) C) (32 - k)) (V.shr (V.add (V.mul x M) C) k) = (x + t * d) % 4294967296 / d) ∨
    (¬ (x + t * d) % 4294967296 % d = 0 ∧ l < V.add (V.shl (V.add (V.mul x M) C) (32 - k)) (V.shr (V.add (V.mul x M) C) k)) := by
  have hA : 0 < 2 ^ k := Nat.two_pow_pos k
  have hB : 0 < 2 ^ (32 - k) := Nat.two_pow_pos _
  have hAB : 2 ^ k * 2 ^ (32 - k) = 4294967296 := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hk')]
  have hy : V.add (V.mul x M) C = (x * M + t * 2 ^ k) % 4294967296 := by
    unfold V.add V.mul; rw [← hC, ← Nat.add_mod]
  have yl : V.add (V.mul x M) C < 4294967296 := by rw [hy]; exact Nat.mod_lt _ (by decide)
  generalize V.add (V.mul x M) C = y at hy yl ⊢
  unfold V.add V.shl V.shr
  rw [Nat.mod_eq_of_lt (show 32 - k < 32 by omega), Nat.mod_eq_of_lt hk']
  -- the product with the odd part of the divisor gives the number back
  have back : y * d0 % 4294967296 = (x + t * d) % 4294967296 := by
    rw [hy, Nat.mod_mul_mod, Nat.add_mul]
    have e1 : x * M * d0 % 4294967296 = x % 4294967296 := by
      rw [Nat.mul_assoc, Nat.mul_mod, hM, Nat.mul_one, Nat.mod_mod]
    have e2 : t * 2 ^ k * d0 = t * d := by rw [← hd, Nat.mul_assoc]
    rw [e2]; exact am _ _ e1
  have forth : y = ((x + t * d) % 4294967296 * M) % 4294967296 := by
    rw [← back, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm d0 M, Nat.mul_mod, hM, Nat.mul_one, Nat.mod_mod,
      Nat.mod_eq_of_lt yl]
  rw [← Nat.mod_mod (x + t * d)] at back
  generalize hX : (x + t * d) % 4294967296 = X at back forth ⊢
  have Xl : X < 4294967296 := by rw [← hX]; exact Nat.mod_lt _ (by decide)
  have dA : 2 ^ k ≤ d := by rw [← hd]; exact Nat.le_mul_of_pos_right _ hd0
  have dpos : 0 < d := Nat.lt_of_lt_of_le hA dA
  have ld : l * d ≤ 4294967295 := by rw [← hl]; exact Nat.div_mul_le_self _ _
  -- the rotation in parts
  have high : y * 2 ^ (32 - k) % 4294967296 = y % 2 ^ k * 2 ^ (32 - k) := by
    rw [← hAB, Nat.mul_mod_mul_right]
  have low : y / 2 ^ k < 2 ^ (32 - k) := Nat.div_lt_of_lt_mul (by rw [hAB]; exact yl)
  have dm := Nat.div_add_mod y (2 ^ k)
  have small : y % 2 ^ k * 2 ^ (32 - k) + y / 2 ^ k < 4294967296 := by
    have := Nat.mul_le_mul_right (2 ^ (32 - k)) (show y % 2 ^ k + 1 ≤ 2 ^ k from Nat.mod_lt _ hA)
    rw [hAB, Nat.add_mul, Nat.one_mul] at this; omega
  rw [high, Nat.mod_eq_of_lt small]
  by_cases c : X % d = 0
  · left
    refine ⟨c, ?_⟩
    have Xd : X = d * (X / d) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero c)).symm
    generalize X / d = q at Xd ⊢
    have ye : y = 2 ^ k * q := by
      have : 2 ^ k * q ≤ d * q := Nat.mul_le_mul_right _ dA
      rw [forth, Xd, ← hd, show 2 ^ k * d0 * q * M = 2 ^ k * q * (M * d0) by ac_rfl, Nat.mul_mod, hM, Nat.mul_one, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [ye, Nat.mul_mod_right, Nat.zero_mul, Nat.zero_add, Nat.mul_div_cancel_left _ hA]
  · right
    refine ⟨c, ?_⟩
    apply Nat.lt_of_not_le
    intro le
    apply c
    have lB : l < 2 ^ (32 - k) := by
      apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ k)
      rw [hAB]
      have : 2 ^ k * l ≤ d * l := Nat.mul_le_mul_right _ dA
      rw [Nat.mul_comm d l] at this; omega
    have r0 : y % 2 ^ k = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro pos
      have a := Nat.le_mul_of_pos_left (2 ^ (32 - k)) pos
      have b := Nat.le_trans (Nat.le_add_right _ (y / 2 ^ k)) le
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans a b) lB)
    rw [r0, Nat.zero_mul, Nat.zero_add] at le
    rw [r0, Nat.add_zero] at dm
    generalize y / 2 ^ k = q at dm le
    have : X = q * d := by
      have := Nat.mul_le_mul_right d le
      rw [Nat.mod_eq_of_lt Xl, ← dm, show 2 ^ k * q * d0 = q * (2 ^ k * d0) by ac_rfl, hd,
        Nat.mod_eq_of_lt (by omega)] at back
      exact back.symm
    rw [this, Nat.mul_mod_left]
theorem rot0 {x M k d0 d l : Nat} (hM : M * d0 % 4294967296 = 1)
    (hk : 0 < k) (hk' : k < 32) (hd : 2 ^ k * d0 = d)
    (hl : 4294967295 / d = l) (hd0 : 0 < d0) :
    (x % 4294967296 % d = 0 ∧ V.add (V.shl (V.mul x M) (32 - k)) (V.shr (V.mul x M) k) = x % 4294967296 / d) ∨
    (¬ x % 4294967296 % d = 0 ∧ l < V.add (V.shl (V.mul x M) (32 - k)) (V.shr (V.mul x M) k)) := by
  have := rot (x := x) (C := 0) (t := 0) hM (by simp) hk hk' hd hl hd0
  rw [show V.add (V.mul x M) 0 = V.mul x M from add_zero (V.mod_lt _), Nat.zero_mul, Nat.add_zero] at this
  exact this
theorem all_and {x : Nat} (hx : x < 4294967296) : x &&& 4294967295 = x := by
  have := Nat.and_two_pow_sub_one_eq_mod x 32
  rw [show 4294967295 = 2 ^ 32 - 1 by decide, this]; exact Nat.mod_eq_of_lt hx
theorem all_or {x : Nat} (hx : x < 4294967296) : x ||| 4294967295 = 4294967295 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, show 4294967295 = 2 ^ 32 - 1 by decide, Nat.testBit_two_pow_sub_one]
  by_cases l : i < 32
  · simp [l]
  · have : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (by
      rw [show 4294967296 = 2 ^ 32 by decide]; exact Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this, l]
theorem all_xor {x : Nat} (hx : x < 4294967296) : x ^^^ 4294967295 = 4294967295 - x := by
  have := Nat.testBit_two_pow_sub_succ (n := 32) (x := x) hx
  apply Nat.eq_of_testBit_eq; intro i
  rw [show 4294967295 - x = 2 ^ 32 - (x + 1) by omega, this i, Nat.testBit_xor,
    show 4294967295 = 2 ^ 32 - 1 by decide, Nat.testBit_two_pow_sub_one]
  by_cases l : i < 32
  · simp [l]
  · have : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (by
      rw [show 4294967296 = 2 ^ 32 by decide]; exact Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this, l]
theorem or_le_add (x : Nat) : ∀ y, x ||| y ≤ x + y := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro y
    by_cases h : x = 0
    · subst h; simp
    have a := ih (x / 2) (by omega) (y / 2)
    have d : (x ||| y) / 2 = x / 2 ||| y / 2 := Nat.or_div_two
    have m : (x ||| y) % 2 = x % 2 ||| y % 2 := Nat.or_mod_two_pow (n := 1)
    rcases Nat.mod_two_eq_zero_or_one x with p | p <;> rcases Nat.mod_two_eq_zero_or_one y with q | q <;>
      rw [p, q] at m <;> simp at m <;> omega
/-- What a mask of all zeros or all ones does. -/
theorem and_or {x y : Nat} (hx : x < 4294967296) (hy : y < 4294967296) :
    V.and x y ≤ x ∧ V.and x y ≤ y ∧ (y = 4294967295 ∧ V.and x y = x ∨ x = 4294967295 ∧ V.and x y = y ∨ ¬ y = 4294967295 ∧ ¬ x = 4294967295) := by
  refine ⟨Nat.and_le_left, Nat.and_le_right, ?_⟩
  by_cases a : y = 4294967295
  · subst a; exact .inl ⟨rfl, all_and hx⟩
  by_cases b : x = 4294967295
  · subst b; exact .inr (.inl ⟨rfl, by unfold V.and; rw [Nat.and_comm]; exact all_and hy⟩)
  exact .inr (.inr ⟨a, b⟩)
theorem or_or {x y : Nat} (hx : x < 4294967296) (hy : y < 4294967296) :
    x ≤ V.or x y ∧ y ≤ V.or x y ∧ V.or x y ≤ x + y ∧
    (y = 4294967295 ∧ V.or x y = 4294967295 ∨ x = 4294967295 ∧ V.or x y = 4294967295 ∨ ¬ y = 4294967295 ∧ ¬ x = 4294967295) := by
  refine ⟨Nat.left_le_or, Nat.right_le_or, ?_, ?_⟩
  · exact or_le_add x y
  by_cases a : y = 4294967295
  · subst a; exact .inl ⟨rfl, all_or hx⟩
  by_cases b : x = 4294967295
  · subst b; exact .inr (.inl ⟨rfl, by unfold V.or; rw [Nat.or_comm]; exact all_or hy⟩)
  exact .inr (.inr ⟨a, b⟩)
theorem xor_or {x y : Nat} (hx : x < 4294967296) (hy : y < 4294967296) :
    y = 4294967295 ∧ V.xor x y = 4294967295 - x ∨ x = 4294967295 ∧ V.xor x y = 4294967295 - y ∨
    y = 0 ∧ V.xor x y = x ∨ x = 0 ∧ V.xor x y = y ∨ x = 1 ∧ y = 1 ∧ V.xor x y = 0 ∨
    ¬ y = 4294967295 ∧ ¬ x = 4294967295 ∧ ¬ y = 0 ∧ ¬ x = 0 ∧ ¬ (x = 1 ∧ y = 1) := by
  by_cases a : y = 4294967295
  · subst a; exact .inl ⟨rfl, all_xor hx⟩
  by_cases b : x = 4294967295
  · subst b; exact .inr (.inl ⟨rfl, by unfold V.xor; rw [Nat.xor_comm]; exact all_xor hy⟩)
  by_cases c : y = 0
  · subst c; exact .inr (.inr (.inl ⟨rfl, Nat.xor_zero x⟩))
  by_cases d : x = 0
  · subst d; exact .inr (.inr (.inr (.inl ⟨rfl, Nat.zero_xor y⟩)))
  by_cases e : x = 1 ∧ y = 1
  · obtain ⟨rfl, rfl⟩ := e; exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))
  exact .inr (.inr (.inr (.inr (.inr ⟨a, b, c, d, e⟩))))
theorem byte_cat0 {a : Nat} (b c d : Nat) (h : a < 256) : V.byte (V.cat a b c d) 0 = a := by
  unfold V.byte V.cat; rw [Nat.pow_zero, Nat.div_one]; omega
theorem byte_cat1 {b : Nat} (a c d : Nat) (h : b < 256) : V.byte (V.cat a b c d) 1 = b := by
  unfold V.byte V.cat; omega
theorem byte_cat2 {c : Nat} (a b d : Nat) (h : c < 256) : V.byte (V.cat a b c d) 2 = c := by
  unfold V.byte V.cat; omega
theorem byte_cat3 {d : Nat} (a b c : Nat) (h : d < 256) : V.byte (V.cat a b c d) 3 = d := by
  unfold V.byte V.cat; omega
theorem byte_small {x : Nat} (h : x < 256) : V.byte x 0 = x := by
  unfold V.byte; rw [Nat.pow_zero, Nat.div_one]; omega
theorem byte_high {x k m : Nat} (h : x < m) (hk : m ≤ 256 ^ k) : V.byte x k = 0 := by
  unfold V.byte; rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h hk)]
theorem byte_shr {x a k j : Nat} (h : a % 32 = 8 * j) : V.byte (V.shr x a) k = V.byte x (j + k) := by
  unfold V.byte V.shr
  rw [h, show (2:Nat) ^ (8 * j) = 256 ^ j by rw [Nat.pow_mul], Nat.div_div_eq_div_mul, ← Nat.pow_add]
theorem cat_bytes {x : Nat} (h : x < 4294967296) :
    V.cat (V.byte x 0) (V.byte x 1) (V.byte x 2) (V.byte x 3) = x := by
  unfold V.cat V.byte; rw [Nat.pow_zero, Nat.div_one]; omega
theorem cat_bytes2 {x : Nat} (h : x < 65536) : V.cat (V.byte x 0) (V.byte x 1) 0 0 = x := by
  unfold V.cat V.byte; rw [Nat.pow_zero, Nat.div_one]; omega
theorem splits (n : Nat) {x a b c d : Nat} (h0 : V.byte x 0 = a) (h1 : V.byte x 1 = b)
    (h2 : V.byte x 2 = c) (h3 : V.byte x 3 = d) (hn : n ≤ 4) : Splits n x a b c d := by
  subst h0 h1 h2 h3
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · change V.byte x 0 = V.byte _ 0; rw [byte_cat0 _ _ _ (lt_byte _ _)]
  · change V.byte x 1 = V.byte _ 1; rw [byte_cat1 _ _ _ (lt_byte _ _)]
  · change V.byte x 2 = V.byte _ 2; rw [byte_cat2 _ _ _ (lt_byte _ _)]
  · change V.byte x 3 = V.byte _ 3; rw [byte_cat3 _ _ _ (lt_byte _ _)]
theorem splits1 {x a b c d : Nat} (h0 : V.byte x 0 = a) : Splits 1 x a b c d := by
  subst h0; intro k hk
  rw [show k = 0 by omega]
  change V.byte x 0 = V.byte _ 0; rw [byte_cat0 _ _ _ (lt_byte _ _)]
theorem splits2 {x a b c d : Nat} (h0 : V.byte x 0 = a) (h1 : V.byte x 1 = b) : Splits 2 x a b c d := by
  subst h0 h1; intro k hk
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · change V.byte x 0 = V.byte _ 0; rw [byte_cat0 _ _ _ (lt_byte _ _)]
  · change V.byte x 1 = V.byte _ 1; rw [byte_cat1 _ _ _ (lt_byte _ _)]
theorem sx8_small {x : Nat} (h : x < 128) : V.sx8 x = x := by unfold V.sx8; rw [ite_eq_left h]
theorem sx16_small {x : Nat} (h : x < 32768) : V.sx16 x = x := by unfold V.sx16; rw [ite_eq_left h]

/-! Bounds -/
theorem lt_lit {x m : Nat} (h : Nat.blt x m = true) : x < m := Nat.le_of_ble_eq_true h
theorem lt_trans {x m n : Nat} (h : x < m) (k : Nat.ble m n = true) : x < n :=
  Nat.lt_of_lt_of_le h (Nat.le_of_ble_eq_true k)
theorem lt_bv8 (b : BitVec 8) : b.toNat < 256 := b.isLt
theorem lt_bv64 (b : BitVec 64) : b.toNat < 18446744073709551616 := b.isLt
theorem lt_sltu (a b : Nat) : V.sltu a b < 2 := by unfold V.sltu; split <;> decide
theorem lt_slt (a b : Nat) : V.slt a b < 2 := by unfold V.slt; split <;> decide
theorem lt_slti (a : Nat) (b : Int) : V.slti a b < 2 := by unfold V.slti; split <;> decide
theorem lt_add (a b : Nat) : V.add a b < 4294967296 := V.mod_lt _
theorem lt_add' {a c m n : Nat} (h : a < m) (k : m + c = n) : V.add a c < n := by
  unfold V.add; have := Nat.mod_le (a + c) 4294967296; omega
theorem lt_add2 {a b m n q : Nat} (h : a < m) (k : b < n) (e : m + n - 1 = q) : V.add a b < q := by
  unfold V.add; have := Nat.mod_le (a + b) 4294967296; omega
theorem lt_mul2 {a b m n q : Nat} (h : a < m) (k : b < n) (e : (m - 1) * (n - 1) + 1 = q) : V.mul a b < q := by
  unfold V.mul
  have := Nat.mod_le (a * b) 4294967296
  have := Nat.mul_le_mul (Nat.le_sub_one_of_lt h) (Nat.le_sub_one_of_lt k); omega
theorem lt_sub (a b : Nat) : V.sub a b < 4294967296 := V.mod_lt _
theorem lt_mul (a b : Nat) : V.mul a b < 4294967296 := V.mod_lt _
theorem lt_shl (a b : Nat) : V.shl a b < 4294967296 := V.mod_lt _
theorem lt_shl' {a b m n : Nat} (h : a < m) (k : (m - 1) * 2 ^ (b % 32) + 1 = n) : V.shl a b < n := by
  unfold V.shl
  refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
  rw [← k]; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt h))
theorem lt_mod {m : Nat} (x : Nat) (h : Nat.blt 0 m = true) : x % m < m := Nat.mod_lt _ (Nat.le_of_ble_eq_true h)
theorem lt_mod' {x n : Nat} (m : Nat) (h : x < n) : x % m < n := Nat.lt_of_le_of_lt (Nat.mod_le _ _) h
theorem lt_prod {a b m n q : Nat} (h : a < m) (k : b < n) (e : (m - 1) * (n - 1) + 1 = q) : a * b < q := by
  have := Nat.mul_le_mul (Nat.le_sub_one_of_lt h) (Nat.le_sub_one_of_lt k); omega
theorem lt_sum {a b m n q : Nat} (h : a < m) (k : b < n) (e : m + n - 1 = q) : a + b < q := by omega
theorem lt_div {x n m k : Nat} (h : x < n) (e : (n - 1) / m + 1 = k) : x / m < k := by
  have := Nat.div_le_div_right (c := m) (Nat.le_sub_one_of_lt h); omega
theorem lt_and {b m : Nat} (a : Nat) (h : b < m) : V.and a b < m := Nat.lt_of_le_of_lt Nat.and_le_right h
theorem lt_and' {a m : Nat} (b : Nat) (h : a < m) : V.and a b < m := Nat.lt_of_le_of_lt Nat.and_le_left h
theorem lt_or {a b m k : Nat} (h : a < m) (j : b < m) (e : m = 2 ^ k) : V.or a b < m := by
  subst e; exact Nat.or_lt_two_pow h j
theorem lt_xor {a b m k : Nat} (h : a < m) (j : b < m) (e : m = 2 ^ k) : V.xor a b < m := by
  subst e; exact Nat.xor_lt_two_pow h j
theorem lt_shr {a b m n : Nat} (h : a < m) (e : (m - 1) / 2 ^ (b % 32) + 1 = n) : V.shr a b < n := lt_div h e
theorem lt_sra (a b : Nat) (h : a < 4294967296) : V.sra a b < 4294967296 := V.sra_lt b h
theorem lt_cat (a b c d : Nat) : V.cat a b c d < 4294967296 := V.cat_lt a b c d
theorem lt_cat1 (a : Nat) : V.cat a 0 0 0 < 256 := by unfold V.cat; omega
theorem lt_cat2 (a b : Nat) : V.cat a b 0 0 < 65536 := by unfold V.cat; omega
theorem lt_cat3 (a b c : Nat) : V.cat a b c 0 < 16777216 := by unfold V.cat; omega
theorem lt_mulhu {a b : Nat} (h : a < 4294967296) (k : b < 4294967296) : V.mulhu a b < 4294967296 := V.mulhu_lt h k
theorem lt_mulh (a b : Nat) : V.mulh a b < 4294967296 := V.nat_lt _
theorem lt_mulhsu (a b : Nat) : V.mulhsu a b < 4294967296 := V.nat_lt _
theorem lt_divu {a : Nat} (b : Nat) (h : a < 4294967296) : V.divu a b < 4294967296 := by
  unfold V.divu; split; decide; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h
theorem lt_remu {a : Nat} (b : Nat) (h : a < 4294967296) : V.remu a b < 4294967296 := by
  unfold V.remu; split; exact h; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h
theorem lt_div32 (a b : Nat) : V.div a b < 4294967296 := by unfold V.div; split; decide; exact V.nat_lt _
theorem lt_rem {a : Nat} (b : Nat) (h : a < 4294967296) : V.rem a b < 4294967296 := by
  unfold V.rem; split; exact h; exact V.nat_lt _
theorem lt_sx8 {x : Nat} (h : x < 256) : V.sx8 x < 4294967296 := by unfold V.sx8; split <;> omega
theorem lt_sx16 {x : Nat} (h : x < 65536) : V.sx16 x < 4294967296 := by unfold V.sx16; split <;> omega
theorem lt_byteAt (m : List Byte) (a : Nat) : byteAt m a < 256 := byteAt_lt m a
theorem lt_look (s : Machine.RiscV.State) (r : Machine.RiscV.Reg) : look s r < 4294967296 := read_lt s r

/-! Conditions -/
theorem flag_eq (a b : Nat) (h : V.sltu a b = 0) : ¬ a < b := by unfold V.sltu V.ltu at h; split at h <;> simp_all
theorem flag_ne (a b : Nat) (h : ¬ V.sltu a b = 0) : a < b := by unfold V.sltu V.ltu at h; split at h <;> simp_all
theorem sltu_or (a b : Nat) : (a < b ∧ V.sltu a b = 1) ∨ (¬ a < b ∧ V.sltu a b = 0) := by
  unfold V.sltu V.ltu; by_cases h : a < b <;> simp [h]
theorem slt_or (a b : Nat) : ((a + 2147483648) % 4294967296 < (b + 2147483648) % 4294967296 ∧ V.slt a b = 1) ∨
    (¬ (a + 2147483648) % 4294967296 < (b + 2147483648) % 4294967296 ∧ V.slt a b = 0) := by
  unfold V.slt V.lts; split <;> simp_all
theorem slti_or (a : Nat) (x : Int) : ((a < 2147483648 ∧ ((a : Int) < x)) ∨ (¬ a < 2147483648 ∧ ((a : Int) - 4294967296 < x))) ∧ V.slti a x = 1 ∨
    ((a < 2147483648 ∧ ¬ ((a : Int) < x)) ∨ (¬ a < 2147483648 ∧ ¬ ((a : Int) - 4294967296 < x))) ∧ V.slti a x = 0 := by
  unfold V.slti V.int; by_cases h : a < 2147483648 <;> simp only [h, ite_true, ite_false] <;> split <;> simp_all
/-- `slti` compares with a sign-extended immediate. That is the signed comparison with the word of the immediate. -/
theorem slti_slt (a : Nat) (x : Int) (u : Nat) (ha : a < 4294967296)
    (h : (decide (-2147483648 ≤ x) && decide (x < 2147483648) && decide ((x % 4294967296).toNat = u)) = true) :
    V.slti a x = V.slt a u := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨lo, hi⟩, rfl⟩ := h
  unfold V.slti V.slt V.lts V.int
  by_cases q : a < 2147483648 <;> simp only [q, ite_true, ite_false] <;> split <;> split <;> omega
theorem sx8_or (x : Nat) : (x < 128 ∧ V.sx8 x = x) ∨ (¬ x < 128 ∧ V.sx8 x = x + 4294967040) := by
  unfold V.sx8; split <;> simp_all
theorem sx16_or (x : Nat) : (x < 32768 ∧ V.sx16 x = x) ∨ (¬ x < 32768 ∧ V.sx16 x = x + 4294901760) := by
  unfold V.sx16; split <;> simp_all

theorem even_lit {u t : Nat} (h : u = t) (e : Nat.beq (t % 2) 0 = true) : u = t ∧ t % 2 = 0 :=
  ⟨h, Nat.eq_of_beq_eq_true e⟩

/-! Decided conditions -/
theorem eq_f {a b : Nat} (h : Nat.beq a b = false) : ¬ a = b := Nat.ne_of_beq_eq_false h
theorem add_ne {x a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) (h : Nat.beq a b = false) :
    ¬ V.add x a = V.add x b := by
  have := Nat.ne_of_beq_eq_false h
  unfold V.add; omega
theorem nn {a b : Nat} (h : a = b) : ¬ a ≠ b := fun k => k h
theorem ltu_t {a b : Nat} (h : Nat.blt a b = true) : V.ltu a b := Nat.le_of_ble_eq_true h
theorem ltu_f {a b : Nat} (h : Nat.blt a b = false) : ¬ V.ltu a b := fun k => by
  have := Nat.ble_eq_true_of_le (show a + 1 ≤ b from k)
  unfold Nat.blt at h; rw [this] at h; cases h
theorem lts_t {a b : Nat} (h : Nat.blt ((a + 2147483648) % 4294967296) ((b + 2147483648) % 4294967296) = true) :
    V.lts a b := Nat.le_of_ble_eq_true h
theorem lts_f {a b : Nat} (h : Nat.blt ((a + 2147483648) % 4294967296) ((b + 2147483648) % 4294967296) = false) :
    ¬ V.lts a b := ltu_f h
theorem nnn {c : Prop} (h : c) : ¬ ¬ c := fun k => k h

/-! Leaves -/
theorem pin {w n : Nat} {v : BitVec w} (h : v.toNat = n) : v = BitVec.ofNat w n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem cons_congr {α : Type} {a b : α} {l m : List α} (h : a = b) (k : l = m) : a :: l = b :: m := by rw [h, k]
theorem slice_all {l : List (BitVec 8)} {i n : Nat} (h : i + n ≤ l.length) :
    (l.drop i).take n = (List.range n).map fun k => l[i + k]?.getD 0#8 := by
  apply List.ext_getElem
  · simp; omega
  · intro k h1 h2
    simp only [List.length_map, List.length_range] at h2
    rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range,
      List.getElem?_eq_getElem (by omega)]
    rfl
theorem all_at {l : List (BitVec 8)} {q : BitVec 8 → Prop} (h : ∀ x, x ∈ l → q x) {i : Nat} (hi : i < l.length) :
    q (l[i]?.getD 0#8) := by
  rw [List.getElem?_eq_getElem hi]; exact h _ (List.getElem_mem hi)
theorem first_all (r : List (BitVec 8)) (m : Nat) (h : r.length = m) :
    r = (List.range m).map fun j => r.getD j 0 := by
  have := first_cons r m (Nat.le_of_eq h.symm)
  rwa [List.drop_of_length_le (Nat.le_of_eq h), List.append_nil] at this
theorem last_all {M : List Tr} {k m : Nat} {r : List (BitVec 8)} {rs xs : List (List (BitVec 8))}
    {l : List (BitVec 8)} (hm : r.length = m)
    (hl : ((List.range m).map fun j => BitVec.ofNat 8 (cell (nth M k) (fun j => (r.getD j 0).toNat) j)) = l)
    (h : last M (k + 1) rs = xs) : last M k (r :: rs) = l :: xs := by
  unfold last; rw [h, ← hl, hm]
theorem kept {R : Tr} {s : Machine.RiscV.State} (h : reg R 2 = look s 2 ∧ reg R 3 = look s 3 ∧ reg R 4 = look s 4 ∧
    reg R 8 = look s 8 ∧ reg R 9 = look s 9 ∧ reg R 18 = look s 18 ∧ reg R 19 = look s 19 ∧ reg R 20 = look s 20 ∧
    reg R 21 = look s 21 ∧ reg R 22 = look s 22 ∧ reg R 23 = look s 23 ∧ reg R 24 = look s 24 ∧ reg R 25 = look s 25 ∧
    reg R 26 = look s 26 ∧ reg R 27 = look s 27) : ∀ r ∈ saved, reg R r.val = look s r := by
  intro r hr
  simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hr
  obtain ⟨h2, h3, h4, h8, h9, a, b, c, d, e, f, g, i, j, k⟩ := h
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-! ### The highest set bit

Without an instruction for it, compilers count leading zeros from `x | x >> 1`, `y | y >> 2`, `z | z >> 4` and so on: the word
with all bits set below the highest set bit of `x`. That word has as few values as `x` has bit lengths. -/
theorem lt_len_self (x : Nat) : x < 2 ^ V.len x := by
  unfold V.len; split
  · omega
  · exact Nat.lt_log2_self
theorem len_top {x : Nat} (h : x ≠ 0) : 2 ^ (V.len x - 1) ≤ x := by
  unfold V.len; rw [ite_eq_right h]; exact Nat.log2_self_le h
theorem len_le {x h m : Nat} (hx : x < m) (e : 2 ^ h = m) : V.len x < h + 1 := by
  by_cases z : x = 0
  · subst z; unfold V.len; simp
  · have a := len_top z
    have b : 2 ^ (V.len x - 1) < 2 ^ h := by omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 b
    omega
theorem len_gt {x h m : Nat} (hx : m ≤ x) (e : 2 ^ h = m) : h < V.len x := by
  have a := lt_len_self x
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (by omega)
theorem lt_ones {k h m : Nat} (hk : k < h + 1) (e : 2 ^ h = m) : V.ones k < m := by
  unfold V.ones
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ hk)
  have b := Nat.two_pow_pos k
  omega
/-- `y` has the bits of `x` and of `x` shifted by up to `k - 1`. -/
def Smear (k x y : Nat) : Prop := ∀ i, y.testBit i = true ↔ ∃ j, j < k ∧ x.testBit (i + j) = true
theorem smear_one (x : Nat) : Smear 1 x x := by
  intro i
  constructor
  · intro h; exact ⟨0, by decide, h⟩
  · rintro ⟨j, hj, h⟩
    obtain rfl : j = 0 := by omega
    exact h
theorem smear_or {k x y n : Nat} (h : Smear k x y) (hk : Nat.blt k 32 = true) (e : k + k = n) : Smear n x (V.or y (V.shr y k)) := by
  have hk := Nat.le_of_ble_eq_true hk
  intro i
  unfold V.or V.shr
  rw [Nat.mod_eq_of_lt hk, ← Nat.shiftRight_eq_div_pow, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true, h i, h (k + i)]
  constructor
  · rintro (⟨j, hj, t⟩ | ⟨j, hj, t⟩)
    · exact ⟨j, by omega, t⟩
    · exact ⟨k + j, by omega, by rw [show i + (k + j) = k + i + j by omega]; exact t⟩
  · rintro ⟨j, hj, t⟩
    by_cases c : j < k
    · exact .inl ⟨j, c, t⟩
    · exact .inr ⟨j - k, by omega, by rw [show k + i + (j - k) = i + j by omega]; exact t⟩
theorem smear_or' {k x y n : Nat} (h : Smear k x y) (hk : Nat.blt k 32 = true) (e : k + k = n) : Smear n x (V.or (V.shr y k) y) := by
  rw [show V.or (V.shr y k) y = V.or y (V.shr y k) from Nat.or_comm _ _]; exact smear_or h hk e
theorem smear_ones {k x y m : Nat} (h : Smear k x y) (hx : x < m) (e : 2 ^ k = m) : y = V.ones (V.len x) := by
  apply Nat.eq_of_testBit_eq; intro i
  have l := len_le hx e
  apply Bool.eq_iff_iff.2
  unfold V.ones
  rw [h i, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  constructor
  · rintro ⟨j, _, t⟩
    refine Nat.lt_of_not_le fun c => ?_
    have : x < 2 ^ (i + j) := Nat.lt_of_lt_of_le (lt_len_self x) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow this] at t
    exact absurd t (by decide)
  · intro c
    refine ⟨V.len x - 1 - i, by omega, ?_⟩
    have z : x ≠ 0 := fun z => by subst z; simp [V.len] at c
    rw [show i + (V.len x - 1 - i) = V.len x - 1 by omega, Nat.testBit_eq_decide_div_mod_eq]
    have a := len_top z
    have b := lt_len_self x
    rw [show V.len x = V.len x - 1 + 1 by omega, Nat.pow_succ] at b
    have q : x / 2 ^ (V.len x - 1) = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    rw [q]; decide

/-! ## Bit operations byte by byte

A word below `2 ^ 32` is four bytes, and XOR, AND and OR act on each byte alone. A fact about a whole word then says
what each of its bytes is, modulo 256. `BitVec` terms of a contract of at most 32 bits are read in the same words. -/

theorem cat_parts (n : Nat) (h : n < 4294967296) :
    n = V.cat (n % 256) (n / 256 % 256) (n / 65536 % 256) (n / 16777216 % 256) := by unfold V.cat; omega

theorem bytes_of_cat (a b c d : Nat) : V.cat a b c d % 256 = a % 256 ∧ V.cat a b c d / 256 % 256 = b % 256 ∧
    V.cat a b c d / 65536 % 256 = c % 256 ∧ V.cat a b c d / 16777216 % 256 = d % 256 := by unfold V.cat; omega

theorem cat_fix {a b c d a' b' c' d' : Nat} (ha : a % 256 = a' % 256) (hb : b % 256 = b' % 256) (hc : c % 256 = c' % 256)
    (hd : d % 256 = d' % 256) : V.cat a b c d = V.cat a' b' c' d' := by unfold V.cat; omega

/-- A bit operation that goes through shifts and cuts goes through the four bytes of a word. -/
theorem bits_cat (f : Nat → Nat → Nat) (lt : ∀ x y, x < 4294967296 → y < 4294967296 → f x y < 4294967296)
    (sh : ∀ x y k, f x y >>> k = f (x >>> k) (y >>> k)) (md : ∀ x y, f x y % 256 = f (x % 256) (y % 256))
    (a b c d e f' g h : Nat) :
    f (V.cat a b c d) (V.cat e f' g h) = V.cat (f a e) (f b f') (f c g) (f d h) := by
  have p := bytes_of_cat a b c d
  have q := bytes_of_cat e f' g h
  have k (n : Nat) : f (V.cat a b c d) (V.cat e f' g h) / 2 ^ n % 256 =
      f (V.cat a b c d / 2 ^ n % 256) (V.cat e f' g h / 2 ^ n % 256) := by
    rw [← Nat.shiftRight_eq_div_pow, sh, md, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have k0 := k 0
  have k1 := k 8
  have k2 := k 16
  have k3 := k 24
  simp only [Nat.pow_zero, Nat.div_one, Nat.reducePow] at k0 k1 k2 k3
  rw [p.1, q.1, ← md] at k0
  rw [p.2.1, q.2.1, ← md] at k1
  rw [p.2.2.1, q.2.2.1, ← md] at k2
  rw [p.2.2.2, q.2.2.2, ← md] at k3
  rw [cat_parts _ (lt _ _ (V.cat_lt ..) (V.cat_lt ..)), k0, k1, k2, k3]
  unfold V.cat; omega

theorem xor_cat (a b c d e f g h : Nat) :
    V.xor (V.cat a b c d) (V.cat e f g h) = V.cat (V.xor a e) (V.xor b f) (V.xor c g) (V.xor d h) :=
  bits_cat V.xor (fun _ _ => V.xor_lt) (fun _ _ _ => Nat.shiftRight_xor_distrib) (fun _ _ => Nat.xor_mod_two_pow (n := 8)) ..
theorem and_cat (a b c d e f g h : Nat) :
    V.and (V.cat a b c d) (V.cat e f g h) = V.cat (V.and a e) (V.and b f) (V.and c g) (V.and d h) :=
  bits_cat V.and (fun _ y hx _ => V.and_lt y hx) (fun _ _ _ => Nat.shiftRight_and_distrib) (fun _ _ => Nat.and_mod_two_pow (n := 8)) ..
theorem or_cat (a b c d e f g h : Nat) :
    V.or (V.cat a b c d) (V.cat e f g h) = V.cat (V.or a e) (V.or b f) (V.or c g) (V.or d h) :=
  bits_cat V.or (fun _ _ => V.or_lt) (fun _ _ _ => Nat.shiftRight_or_distrib) (fun _ _ => Nat.or_mod_two_pow (n := 8)) ..

theorem cat_mod8 (a b c d : Nat) : V.cat a b c d % 256 = V.cat a 0 0 0 := by unfold V.cat; omega
theorem cat_mod16 (a b c d : Nat) : V.cat a b c d % 65536 = V.cat a b 0 0 := by unfold V.cat; omega
theorem cat_mod24 (a b c d : Nat) : V.cat a b c d % 16777216 = V.cat a b c 0 := by unfold V.cat; omega
theorem cat_mod32 (a b c d : Nat) : V.cat a b c d % 4294967296 = V.cat a b c d := by unfold V.cat; omega
theorem mod_congr {a b : Nat} (m : Nat) (h : a = b) : a % m = b % m := by rw [h]

/-- One byte taken out of a word is that byte of the four, as a word of its own. -/
theorem byte_of_cat0 (a b c d : Nat) : V.byte (V.cat a b c d) 0 = V.cat a 0 0 0 := by
  unfold V.byte V.cat; rw [Nat.pow_zero, Nat.div_one]; omega
theorem byte_of_cat1 (a b c d : Nat) : V.byte (V.cat a b c d) 1 = V.cat b 0 0 0 := by
  unfold V.byte V.cat; omega
theorem byte_of_cat2 (a b c d : Nat) : V.byte (V.cat a b c d) 2 = V.cat c 0 0 0 := by
  unfold V.byte V.cat; omega
theorem byte_of_cat3 (a b c d : Nat) : V.byte (V.cat a b c d) 3 = V.cat d 0 0 0 := by
  unfold V.byte V.cat; omega

/-- What a fact about a whole word says about each of its bytes. -/
theorem fact_byte0 {a b c d k v : Nat} (h : V.cat a b c d = k) (hv : k % 256 = v) : a % 256 = v % 256 := by
  have := bytes_of_cat a b c d; rw [h] at this; omega
theorem fact_byte1 {a b c d k v : Nat} (h : V.cat a b c d = k) (hv : k / 256 % 256 = v) : b % 256 = v % 256 := by
  have := bytes_of_cat a b c d; rw [h] at this; omega
theorem fact_byte2 {a b c d k v : Nat} (h : V.cat a b c d = k) (hv : k / 65536 % 256 = v) : c % 256 = v % 256 := by
  have := bytes_of_cat a b c d; rw [h] at this; omega
theorem fact_byte3 {a b c d k v : Nat} (h : V.cat a b c d = k) (hv : k / 16777216 % 256 = v) : d % 256 = v % 256 := by
  have := bytes_of_cat a b c d; rw [h] at this; omega

/-! `BitVec` terms of at most 32 bits in the words of the run. -/
theorem bv_xor {w : Nat} (a b : BitVec w) (x y : Nat) (ha : a.toNat = x) (hb : b.toNat = y) : (a ^^^ b).toNat = V.xor x y := by
  subst ha hb; exact BitVec.toNat_xor a b
theorem bv_and {w : Nat} (a b : BitVec w) (x y : Nat) (ha : a.toNat = x) (hb : b.toNat = y) : (a &&& b).toNat = V.and x y := by
  subst ha hb; exact BitVec.toNat_and a b
theorem bv_or {w : Nat} (a b : BitVec w) (x y : Nat) (ha : a.toNat = x) (hb : b.toNat = y) : (a ||| b).toNat = V.or x y := by
  subst ha hb; exact BitVec.toNat_or a b
theorem bv_shl {w : Nat} (a : BitVec w) (n x m : Nat) (ha : a.toNat = x)
    (h : (decide (n < 32) && decide (w ≤ 32) && decide (2 ^ w = m)) = true) : (a <<< n).toNat = V.shl x n % m := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn, hw⟩, rfl⟩ := h
  subst ha
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  unfold V.shl
  rw [Nat.mod_eq_of_lt hn, show (4294967296 : Nat) = 2 ^ 32 from rfl, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)]
theorem bv_shr {w : Nat} (a : BitVec w) (n x : Nat) (ha : a.toNat = x) (h : decide (n < 32) = true) : (a >>> n).toNat = V.shr x n := by
  subst ha
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold V.shr
  rw [Nat.mod_eq_of_lt (of_decide_eq_true h)]
theorem bv_width {w : Nat} (v : Nat) (a : BitVec w) (x m : Nat) (ha : a.toNat = x) (h : 2 ^ v = m) : (a.setWidth v).toNat = x % m := by
  subst ha h; exact BitVec.toNat_setWidth ..
theorem bv_lit (w n m : Nat) (h : n % 2 ^ w = m) : (BitVec.ofNat w n).toNat = m := by
  subst h; exact BitVec.toNat_ofNat ..
theorem bv_named {w : Nat} (a : BitVec w) (y : Nat) (h : a.toNat = y) : a = BitVec.ofNat w y := by
  subst h; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

end RV2Lean.Contract.N

namespace RV2Lean.Contract
/-- `f` holds for each number below `n`. -/
def Below : Nat → (Nat → Prop) → Prop
  | 0, _ => True
  | n + 1, f => Below n f ∧ f n

theorem Below.get {f : Nat → Prop} : ∀ {n k : Nat}, Below n f → k < n → f k
  | n + 1, k, h, lt => by
    by_cases q : k = n
    · subst q; exact h.2
    · exact Below.get h.1 (by omega)

/-- One path for each value of a small number. -/
theorem Goal.pick {E : Env} {P : Prop} {σ : Sym} (e n : Nat) (h : P → e < n)
    (k : Below n fun j => Goal E (P ∧ e = j) σ) : Goal E P σ :=
  fun p => (k.get (h p)) ⟨p, rfl⟩
/-- The same for a small interval that does not start at 0. -/
theorem Goal.pickFrom {E : Env} {P : Prop} {σ : Sym} (e lo n : Nat) (l : P → lo ≤ e) (h : P → e < lo + n)
    (k : Below n fun j => Goal E (P ∧ e = lo + j) σ) : Goal E P σ :=
  fun p => (k.get (k := e - lo) (by have := l p; have := h p; omega)) ⟨p, by have := l p; omega⟩
end RV2Lean.Contract
