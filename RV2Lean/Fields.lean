import RV2Lean.Inputs

/-! A public descriptor consists of a finite list of word addresses computed
    from the ABI arguments. The payload outside these fields is arbitrary. -/
open Machine.RiscV
namespace RV2Lean.Flow.Layout

def observe (fields : List Nat) (v : Values) : Layout :=
  {inputs v.regs v.ram.length with
   words := fields.map fun p => (p, mask (Stride.fetch v.ram p 4))}

theorem entry_observe (fields : List Nat) (v : Values) (link : v.get 1 = 0) :
    (observe fields v).Entry v := by
  have h := entry_inputs v link
  refine ⟨h.size,h.regs,h.outside,?_,by simp [initial]⟩
  intro p _
  simp only [initial,observe]
  split
  next x eq =>
    obtain ⟨a,b,e,_⟩ := List.lookup_eq_some_iff.mp eq
    have mem : (p,x) ∈ fields.map (fun q => (q,mask (Stride.fetch v.ram q 4))) := by rw [e]; simp
    obtain ⟨q,_,he⟩ := List.mem_map.mp mem
    cases he
    rfl
  · trivial

/-- Only the finite abstract layout is evaluated during witness checking. -/
def zeroFields (fields : List Nat) (regs : Reg → Nat) (size : Nat) : Layout :=
  {inputs regs size with words := fields.map (fun p => (p,0))}

private theorem fetch_zero (size p : Nat) : Stride.fetch (List.replicate size 0) p 4 = 0 := by
  have get (i : Nat) : ((List.replicate size (0 : Byte))[i]?).getD 0 = 0 := by
    rw [List.getElem?_replicate]
    split <;> rfl
  simp only [Stride.fetch,get]
  rfl

theorem observed_inhabited {f : Fn} (c : Cert f) (fields : (Reg → Nat) → List Nat)
    (r : Reg → Nat) (size : Nat) (link : (sketch r).get 1 = 0)
    (ok : c.accepts (zeroFields (fields r) r size) = true) :
    ∃ v : Values, v.get 1 = 0 ∧ c.accepts (observe (fields v.regs) v) = true := by
  refine ⟨⟨r,List.replicate size 0,[]⟩,link,?_⟩
  simpa only [observe,zeroFields,List.length_replicate,fetch_zero,show mask 0 = 0 from rfl] using ok

end RV2Lean.Flow.Layout
