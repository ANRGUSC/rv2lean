import RV2Lean.Contracts

/-! Public-input domains for composed functions. Abstract execution may only
    inspect register arguments, the stack pointer and a lower bound on RAM.
    No actual memory contents or successful evaluation premise are needed. -/

open Machine.RiscV
namespace RV2Lean.Flow.Layout

def inputs (r : Reg → Nat) (size : Nat) : Layout :=
  ⟨size, mask (r 2), [mask (r 10), mask (r 11), mask (r 12), mask (r 13),
    mask (r 14), mask (r 15), mask (r 16), mask (r 17)], []⟩

theorem entry_inputs (v : Values) (link : v.get 1 = 0) :
    (inputs v.regs v.ram.length).Entry v := by
  refine ⟨Nat.le_refl _,?_,fun _ _ => rfl,fun _ _ => True.intro,by simp [initial]⟩
  intro i
  simp only [initial]
  split
  next h =>
    rcases h with rfl | rfl
    · rfl
    · exact link
  split
  next h =>
    subst i
    rfl
  split
  next h =>
    have cases : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by
      revert h
      revert i
      decide
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl

def Cert.domain {f : Fn} (c : Cert f) : Domain f where
  needs r n := (sketch r).get 1 = 0 ∧ c.accepts (inputs r n) = true
  safe v h := c.returns h.2 v (entry_inputs v h.1)

/-- A checked witness for the *domain*. It is independent of payload data. -/
theorem inhabited {f : Fn} (c : Cert f) (regs : Reg → Nat) (n : Nat)
    (h : c.domain.needs regs n) :
    ∃ v : Values, c.domain.needs v.regs v.ram.length := by
  refine ⟨⟨regs, List.replicate n 0, []⟩,?_⟩
  simpa only [List.length_replicate] using h

/-- Relate the two result projections before specializing the control-flow graph.
This avoids kernel reduction through the concrete structured program. -/
theorem Cert.domain_frame {f : Fn} (c : Cert f) (v : Values)
    (h : c.domain.needs v.regs v.ram.length)
    (i : Nat) (sep : Outside (c.writes (inputs v.regs v.ram.length)) i) :
    (c.domain.result v h).ram[i]? = v.ram[i]? :=
  c.result_frame h.2 v (entry_inputs v h.1) i sep

end RV2Lean.Flow.Layout
