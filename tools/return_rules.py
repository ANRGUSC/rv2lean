"""Render the additional induction principles for a contiguous lift."""

def append_rules(code,name):
    machine = ("C.machine" if "def image : C.Image" in code else
               "C.Reached.machine" if "def image : C.Reached.Code" in code else "machine")
    rule = f"""
/-- Supply a cutpoint predicate, a decreasing rank and proofs about the
    generated transformer. The conclusion is about the original image. -/
theorem prove_return_wf {{α : Type}} [order : WellFoundedRelation α]
    (s : State) (post inv : State → Prop) (rank : State → α)
    (start : inv s)
    (step : ∀ t, inv t →
      (∃ k u, lifted 0 k t = .returned u ∧ post u) ∨
      ∃ k u, (∀ n, lifted 0 (k+n) t = lifted 0 n u) ∧ inv u ∧ order.rel (rank u) (rank t)) :
    Ensures ({machine} image) s post := by
  apply byCutpointsWF inv rank start
  intro t ht
  rcases step t ht with ⟨k,u,done,h⟩ | ⟨k,u,seg,h,lt⟩
  · exact Or.inl ⟨k,u,(correspondence 0 k t).trans done,h⟩
  · right
    refine ⟨k,u,?_,h,lt⟩
    intro n
    rw [correspondence, correspondence, seg]

theorem prove_return (s : State) (post inv : State → Prop) (rank : State → Nat)
    (start : inv s)
    (step : ∀ t, inv t →
      (∃ k u, lifted 0 k t = .returned u ∧ post u) ∨
      ∃ k u, (∀ n, lifted 0 (k+n) t = lifted 0 n u) ∧ inv u ∧ rank u < rank t) :
    Ensures ({machine} image) s post := by
  exact prove_return_wf s post inv rank start step

"""
    return code.removesuffix(f"end {name}\n")+rule+f"end {name}\n"
