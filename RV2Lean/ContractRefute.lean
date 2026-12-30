import RV2Lean.ContractLeaf
import RV2Lean.ContractWitness

/-! # A contract that the bytes do not meet

`¬ Meets T c` is the exact negation of the claim of a proof. One intended input, one entry state with all of
`Entry`, and the run from it are the proof: the run arrives at the caller, and `post` is false there. A run
ends at its first arrival, so there is only one, and `Meets` would need `post` to hold in the same state.

The run is the symbolic run of a proof, with the values of the input as its conditions. Each instruction is
one step lemma, so nothing is evaluated outside the kernel and nothing new is trusted. -/
open Machine.RiscV
namespace RV2Lean.Contract

/-- The machine has one next state, and a run stops at its first arrival, so its end is unique. -/
theorem Run.unique {tick : State → Option State} {stop : Nat} {s t u : State}
    (a : Run tick stop s t) (b : Run tick stop s u) : t = u := by
  induction a with
  | here s _ hp => cases b with
    | here => rfl
    | step _ hn _ _ => exact absurd hp hn
  | step _ hn ht _ ih => cases b with
    | here _ _ hp => exact absurd hp hn
    | step _ _ ht' r' => rw [ht] at ht'; cases ht'; exact ih r'

/-- The contract with the opposite check of the result. Only the proof of a refutation uses it: a run that
ends well for it ends with `post` false. The claim `¬ Meets T c` doesn't mention it. -/
def opposite (c : CC2Lean.Contract) : CC2Lean.Contract := ⟨c.pre, fun i o => !c.post i o⟩

/-- From one intended input and one entry state whose run returns with `post` false. `P` holds the values of
the input, in the words of the run. -/
theorem Meets.not_of_run {T : Target} {c : CC2Lean.Contract} {i : CC2Lean.In} {ps : List Nat} {s : State}
    {P : Prop} (hpre : c.pre i = true) (e : Entry T i ps s) (p : P)
    (h : Goal (env T (opposite c) i ps s) P (start T i ps s)) : ¬ Meets T c := by
  intro m
  obtain ⟨t, r, x⟩ := h p s (start_rep e)
  obtain ⟨u, r', x'⟩ := m i ps s hpre e
  have q : t = u := Run.unique r r'
  subst q
  have bad : (!c.post i ⟨result T.face.returns (look t 10) (look t 11), after t.memory ps i.regions⟩) = true := x.post
  rw [x'.post] at bad
  exact Bool.noConfusion bad

namespace Auto

/-- The end of the run of one input: every value is a number by now, and the kernel evaluates the contract. -/
syntax "contract_refute_leaf" "[" ident,* "]" : tactic
macro_rules
  | `(tactic| contract_refute_leaf [$xs,*]) => `(tactic| (
      intros
      contract_pin
      subst_vars
      first
        | decide +kernel
        | (simp [opposite, $[$xs:ident],*]; done)))

end Auto
end RV2Lean.Contract
