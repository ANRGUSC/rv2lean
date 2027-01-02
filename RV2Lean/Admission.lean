import RV2Lean.Windows

/-! Decide a generated entry predicate on one concrete state.

    RAM is a byte function here, so a sampled state costs a few lookups in
    place of a million-element list. `admitted_iff` proves that the answer is the
    generated predicate on the corresponding list. `Observable` is the domain
    already justified by `Cert.total`, with the observed words left to the
    caller. The generated predicate fixes that list in advance. -/

open Machine.RiscV
namespace RV2Lean.Flow.Layout

/-- The machine state described by registers, a RAM size and its bytes. -/
def dense (r : Reg → Nat) (n : Nat) (bytes : Nat → Byte) : Values :=
  ⟨r, List.ofFn fun i : Fin n => bytes i.val, []⟩

/-- Expose the words at the given addresses. Everything else stays unknown. -/
def exposed (ps : List Nat) (r : Reg → Nat) (n : Nat) (bytes : Nat → Byte) : Layout :=
  {inputs r n with words := ps.map fun p => (p, sample bytes n p)}

theorem exposed_eq (ps : List Nat) (r : Reg → Nat) (n : Nat) (bytes : Nat → Byte) :
    observe ps (dense r n bytes) = exposed ps r n bytes := by
  simp only [observe, dense, exposed, List.length_ofFn, sample_fetch]

def admitted (accepts : Layout → Bool) (fields : Descriptors) (r : Reg → Nat) (n : Nat)
    (bytes : Nat → Byte) : Bool :=
  decide ((sketch r).get 1 = 0) && accepts (exposed (fields r (sample bytes n)) r n bytes)

theorem admitted_iff (accepts : Layout → Bool) (fields : Descriptors) (r : Reg → Nat) (n : Nat)
    (bytes : Nat → Byte) :
    admitted accepts fields r n bytes = true ↔
      (dense r n bytes).get 1 = 0 ∧ accepts (observed fields (dense r n bytes)) = true := by
  have words : fields (dense r n bytes).regs
      (fun p => mask (Stride.fetch (dense r n bytes).ram p 4)) = fields r (sample bytes n) := by
    simp only [dense, sample_fetch]
  simp only [admitted, Bool.and_eq_true, decide_eq_true_eq, observed, words, exposed_eq]
  rfl

/-- The register-only predicate has no observed words. -/
theorem admitted_inputs_iff {f : Fn} (c : Cert f) (r : Reg → Nat) (n : Nat) (bytes : Nat → Byte) :
    admitted c.accepts (fun _ _ => []) r n bytes = true ↔
      c.domain.needs (dense r n bytes).regs (dense r n bytes).ram.length := by
  simp only [admitted, Bool.and_eq_true, decide_eq_true_eq, Cert.domain, dense, List.length_ofFn]
  rfl

namespace Cert
variable {f : Fn}

/-- Some finite list of initial words lets the checker accept this state. -/
def Observable (c : Cert f) (v : Values) : Prop :=
  v.get 1 = 0 ∧ ∃ ps : List Nat, c.accepts (observe ps v) = true

/-- Every generated descriptor domain is contained in the observable one. -/
theorem observable_of_observed (c : Cert f) (fields : Descriptors) (v : Values)
    (h : v.get 1 = 0 ∧ c.accepts (observed fields v) = true) : c.Observable v :=
  ⟨h.1, _, h.2⟩

theorem observable_of_needs (c : Cert f) (v : Values)
    (h : c.domain.needs v.regs v.ram.length) : c.Observable v :=
  ⟨h.1, [], h.2⟩

/-- The existing total-correctness argument applies on the whole observable
    domain. No new premise about the machine, the bytes or the RAM is needed.
    Any accepted list of observed words bounds the memory that can change. -/
theorem observable_total {tick : Action} {p : Nat} (c : Cert f) (cert : Sound tick p 0 0 f)
    (v : Values) (h : c.Observable v) :
    ∃ w, f v = some (w,false) ∧
      Total tick (v.atPC p) (w.get 10) w.ram w.log ∧
      ∀ ps, c.accepts (observe ps v) = true →
        ∀ i, Outside (c.writes (observe ps v)) i → w.ram[i]? = v.ram[i]? := by
  obtain ⟨link,ps,ok⟩ := h
  obtain ⟨w,run,fr⟩ := c.returns ok v (entry_observe ps v link)
  refine ⟨w,run,cert.total run fr,fun qs good i sep => ?_⟩
  have eq : c.result good v (entry_observe qs v link) = w := by simp [result,run]
  rw [← eq]
  exact c.result_frame good v (entry_observe qs v link) i sep

/-- An independently specified register/size domain. Checking *every* member
of a nonempty finite caller inventory covers all RAM contents for that
inventory. The empty descriptor reads no memory, so one zero-filled RAM per
shape suffices. No inference is made about register tuples outside callers. -/
def coversCallers (c : Cert f) (callers : List ((Reg → Nat) × Nat)) : Bool :=
  !callers.isEmpty && callers.all fun shape =>
    admitted c.accepts (fun _ _ => []) shape.1 shape.2 (fun _ => 0)

theorem coversCallers_iff (c : Cert f) (callers : List ((Reg → Nat) × Nat)) :
    c.coversCallers callers = true ↔
    callers ≠ [] ∧ ∀ shape ∈ callers, ∀ bytes : Nat → Byte,
      c.domain.needs (dense shape.1 shape.2 bytes).regs
        (dense shape.1 shape.2 bytes).ram.length := by
  have nonempty : (!callers.isEmpty) = true ↔ callers ≠ [] := by
    cases callers <;> simp
  rw [coversCallers, Bool.and_eq_true, nonempty, List.all_eq_true]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    intro shape member bytes
    have base := (admitted_inputs_iff c shape.1 shape.2 (fun _ => 0)).mp (h shape member)
    simpa only [dense, List.length_ofFn] using base
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    intro shape member
    exact (admitted_inputs_iff c shape.1 shape.2 (fun _ => 0)).mpr
      (h shape member (fun _ => 0))

theorem covered_total {tick : Action} {p : Nat} (c : Cert f) (cert : Sound tick p 0 0 f)
    (callers : List ((Reg → Nat) × Nat)) (ok : c.coversCallers callers = true)
    (r : Reg → Nat) (n : Nat) (mem : (r,n) ∈ callers) (bytes : Nat → Byte) :
    ∃ w, f (dense r n bytes) = some (w,false) ∧
      Total tick ((dense r n bytes).atPC p) (w.get 10) w.ram w.log := by
  have needs := ((c.coversCallers_iff callers).mp ok).2 (r,n) mem bytes
  obtain ⟨w, h, total, _⟩ := c.observable_total cert (dense r n bytes)
    (c.observable_of_needs _ needs)
  exact ⟨w, h, total⟩

end Cert
end RV2Lean.Flow.Layout
