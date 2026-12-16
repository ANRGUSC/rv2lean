import RV2Lean.Paged

/-! A dense run of public word addresses should not cost a linear search
    per lookup. This certificate gives exactly the same abstraction as
    enumerating the windows. Overlaps are harmless, even for unaligned reads. -/
open Machine.RiscV
namespace RV2Lean.Flow.Layout

abbrev Windows := List (Nat × Nat)

def Windows.starts (rs : Windows) : List Nat :=
  rs.flatMap fun r => (List.range r.2).map (r.1 + ·)

def Windows.containsStart (rs : Windows) (p : Nat) : Bool :=
  rs.any fun r => decide (r.1 ≤ p ∧ p < r.1+r.2)

theorem Windows.mem (rs : Windows) (p : Nat) :
    p ∈ rs.starts ↔ rs.containsStart p = true := by
  simp only [starts,List.mem_flatMap,List.mem_map,List.mem_range,
    containsStart,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨r,m,i,h,e⟩
    exact ⟨r,m,by omega⟩
  · rintro ⟨r,m,h⟩
    exact ⟨r,m,p-r.1,by omega,by omega⟩

private theorem lookup_map (xs : List Nat) (rd : Nat → Nat) (p : Nat) :
    (xs.map fun i => (i,rd i)).lookup p = if p ∈ xs then some (rd p) else none := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : p = x
    · subst p; simp
    · simp [List.lookup,h,show (p == x) = false by simp [h],ih]

def Windows.store (rs : Windows) (r : Reg → Nat) (n : Nat) (rd : Nat → Nat) : Store :=
  {(inputs r n).initial with
    banks := none
    cell := fun p => if rs.containsStart p then .known (rd p) else .unknown}

theorem Windows.exact_store (rs : Windows) (r : Reg → Nat) (n : Nat) (rd : Nat → Nat) :
    rs.store r n rd = ({inputs r n with words := rs.starts.map (fun p => (p,rd p))} : Layout).initial := by
  have eq : (fun p => if rs.containsStart p then Word.known (rd p) else .unknown) =
      (fun p => match (rs.starts.map fun i => (i,rd i)).lookup p with
        | some x => Word.known x
        | none => .unknown) := by
    funext p
    simp only [lookup_map,rs.mem]
    split <;> rfl
  exact congrArg (fun f => {(inputs r n).initial with cell := f, banks := none}) eq

/-- Byte-valued functions allow compact literal tables. They only supply
    the witness, never the input of the quantified transformer. -/
def sample (bytes : Nat → Byte) (n p : Nat) : Nat :=
  mask (((List.range 4).map fun j =>
    (if mask (p+j) < n then (bytes (mask (p+j))).val else 0) * 256^j).sum)

theorem sample_fetch (bytes : Nat → Byte) (n p : Nat) :
    mask (Stride.fetch (List.ofFn fun i : Fin n => bytes i.val) p 4) = sample bytes n p := by
  have get (i : Nat) : (((List.ofFn fun j : Fin n => bytes j.val)[i]?).getD 0).val =
      (if i < n then (bytes i).val else 0) := by
    rw [List.getElem?_ofFn]
    split <;> rfl
  simp only [Stride.fetch,get,sample]

def Cert.windowCheck {f : Fn} (c : Cert f) (s : Store) : Bool :=
  match c.check s with
  | some (t,false) => Cert.preserved.all fun i =>
      decide (t.reg i = s.reg i ∧ t.reg i ≠ .unknown)
  | _ => false

theorem Windows.inhabited {f : Fn} (rs : Windows) (c : Cert f) (bytes : Nat → Byte)
    (r : Reg → Nat) (n : Nat) (link : (sketch r).get 1 = 0)
    (ok : c.windowCheck (rs.store r n (sample bytes n)) = true) :
    ∃ v : Values, v.get 1 = 0 ∧ c.accepts (observe rs.starts v) = true := by
  rw [exact_store] at ok
  refine ⟨⟨r,List.ofFn fun j : Fin n => bytes j.val,[]⟩,link,?_⟩
  simp only [observe,List.length_ofFn,sample_fetch]
  exact ok

end RV2Lean.Flow.Layout
