import RV2Lean.ContractLoop

/-! Rounds: a loop that repeats a computation on its own results until a test on the data lets it go.

The run can't summarise such a loop, and unrolled it has two problems. A branch that only chooses how a value is
computed doubles the paths in every round, and the terms of a round contain those of the round before. So the second
way of running, which starts only when a path meets such a branch again, does two things. It goes both ways of the
branch up to the place where they meet and continues once, with a value that covers both (`N.carry_same`, `N.carry_other`
for a carry, a conditional otherwise). And at the head of a loop it gives each computed register a name: a number below
`2 ^ 32` that is equal to the term (`Goal.fresh`). The leaf then knows each round by equations over the names of the
round before. -/
open Machine.RiscV
namespace RV2Lean.Contract

/-- The mark of a leaf of the run by rounds, so that the leaf tactic takes the route for it. It says nothing. -/
def ByRounds : Prop := True

/-- Give the value of a register a name. What follows holds for every number that is equal to it, and such a number
is below `2 ^ 32` because it is in a register. -/
theorem Goal.fresh {E : Env} {P : Prop} {pc : Nat} {R : Tr} {M : List Tr} (r v : Nat) (hr : r < 32)
    (h : P → reg R r = v) (k : ∀ x, x < 4294967296 → x = v → Goal E P ⟨pc, setReg R r x, M⟩) : Goal E P ⟨pc, R, M⟩ := by
  intro p s q
  have lt : v < 4294967296 := by
    rw [← h p, ← q.regs ⟨r, hr⟩]
    exact read_lt s ⟨r, hr⟩
  exact Goal.name r v hr h (k v lt rfl) p s q

/-- The carry out of `X + s + c`, as compilers compute it with a branch: if the sum word is equal to `s`, the carry is
the carry `c` that came in. -/
theorem N.carry_same {X s c T : Nat} (hX : X < 4294967296) (hs : s < 4294967296) (hc : c < 2)
    (hT : T = V.add (V.add X s) c) (h : T = s) : c = (X + s + c) / 4294967296 := by
  subst hT
  unfold V.add at h
  omega

/-- And otherwise it is the comparison of the sum word with `s`. -/
theorem N.carry_other {X s c T : Nat} (hX : X < 4294967296) (hs : s < 4294967296) (hc : c < 2)
    (hT : T = V.add (V.add X s) c) (h : ¬ T = s) : V.sltu T s = (X + s + c) / 4294967296 := by
  subst hT
  unfold V.sltu V.ltu
  unfold V.add at h ⊢
  split <;> omega

theorem N.xor_mod (x y m k : Nat) (h : m = 2 ^ k) : V.xor x y % m = V.xor (x % m) (y % m) := by
  subst h; exact Nat.xor_mod_two_pow

theorem N.sel_pos {q : Prop} [Decidable q] (a b : Nat) (h : q) : a = if q then a else b := by simp [h]
theorem N.sel_neg {q : Prop} [Decidable q] (a b : Nat) (h : ¬ q) : b = if q then a else b := by simp [h]
theorem N.lt_ite {q : Prop} [Decidable q] {a b m : Nat} (ha : a < m) (hb : b < m) : (if q then a else b) < m := by
  split <;> assumption

end RV2Lean.Contract
