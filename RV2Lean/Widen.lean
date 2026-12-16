import RV2Lean.Explore

/-! Acceptance by either of two verified observation policies on one program.
Keep the old layout whenever possible. Changing the set of observations alone
does not justify claiming a larger input domain. Require a strict witness. -/
open Machine.RiscV
namespace RV2Lean.Flow.Layout

def allows {f : Fn} (c : Cert f) (fields : Descriptors) (v : Values) :=
  v.get 1 = 0 ∧ c.accepts (observed fields v) = true

def choose {f : Fn} (c : Cert f) (a b : Descriptors) (v : Values) : Layout :=
  if c.accepts (observed a v) then observed a v else observed b v

def acceptsEither {f : Fn} (c : Cert f) (a b : Descriptors) (v : Values) :=
  v.get 1 = 0 ∧ c.accepts (choose c a b v) = true

theorem preserve {f : Fn} (c : Cert f) (a b : Descriptors) (v : Values)
    (h : allows c a v) : acceptsEither c a b v := by
  exact ⟨h.1,by simp [choose,h.2]⟩

theorem choose_entry {f : Fn} (c : Cert f) (a b : Descriptors) (v : Values)
    (h : acceptsEither c a b v) : (choose c a b v).Entry v := by
  unfold choose
  split <;> exact entry_observed _ v h.1

theorem strict {f : Fn} (c : Cert f) (a b : Descriptors) (m : Pattern)
    (r : Reg → Nat) (n : Nat) (link : (sketch r).get 1 = 0)
    (old : c.accepts (m.layout a r n) = false)
    (fresh : c.accepts (m.layout b r n) = true) :
    ∃ v, acceptsEither c a b v ∧ ¬allows c a v := by
  let v : Values := ⟨r,m.ram n,[]⟩
  have eq (fields : Descriptors) : observed fields v = m.layout fields r n := by
    simp only [v,observed,observe,Pattern.layout,Pattern.fetch,
               show (m.ram n).length = n from List.length_ofFn]
  refine ⟨v,⟨link,?_⟩,?_⟩
  · simp [choose,eq,old,fresh]
  · intro h
    have bad := h.2
    rw [eq,old] at bad
    contradiction

end RV2Lean.Flow.Layout
