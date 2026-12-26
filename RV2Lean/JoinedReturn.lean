import RV2Lean.LeafReturn

/-! The every-caller theorem for joined certificates. One arm has to follow the
    caller's address. The result is still the one that the joined theorem names. -/
open Machine.RiscV
namespace RV2Lean.Flow.Arm
open Layout
variable {pc : Nat}

/-- An arm with the listing of the bytes that it runs. -/
structure Traced (pc : Nat) where
  arm : Arm pc
  entries : List Return.Entry
  listed : Return.Listed arm.tick Return.im entries

/-- Some arm accepts some finite list of observed words, and from the same words
    every path ends in a jump to the address that the caller left in ra. -/
def Kept (as : List (Traced pc)) (v : Values) : Prop :=
  ∃ a ∈ as, v.get 1 = 0 ∧ ∃ ps : List Nat, a.arm.cert.accepts (Layout.observe ps v) = true ∧
    Return.keeps Return.im a.entries pc (Layout.observe ps v) = true

theorem Kept.covered {as : List (Traced pc)} {v : Values} (h : Kept as v) :
    Covered (as.map (·.arm)) v := by
  obtain ⟨a,mem,link,ps,ok,_⟩ := h
  exact ⟨a.arm,List.mem_map_of_mem mem,link,ps,ok⟩

/-- A concrete test for one state. -/
theorem kept_of_arm {as : List (Traced pc)} {a : Traced pc} (mem : a ∈ as) {v : Values}
    (fields : Descriptors) (h : v.get 1 = 0 ∧ a.arm.cert.accepts (observed fields v) = true)
    (k : Return.keeps Return.im a.entries pc (observed fields v) = true) : Kept as v :=
  ⟨a,mem,h.1,_,h.2,k⟩

theorem kept_every_caller {as : List (Traced pc)} (rom : Image)
    (loaded : ∀ b ∈ as.map (·.arm), b.Loaded rom) (v : Values) (h : Kept as v) :
    ∃ saved : Nat → Bool, Return.ToEveryCaller (machine rom) 4 (v.atPC pc)
      ((pick (as.map (·.arm)) v).get 10) (pick (as.map (·.arm)) v).ram (pick (as.map (·.arm)) v).log saved ∧
      ∃ a ∈ as, ∃ ps, saved = Return.leftover Return.im a.entries pc (Layout.observe ps v) := by
  have all := covered_total rom loaded v h.covered
  obtain ⟨a,mem,link,ps,ok,keep⟩ := h
  have low {s t : State} (e : a.arm.tick s = some t) : machine rom s = some t :=
    loaded a.arm (List.mem_map_of_mem mem) e
  obtain ⟨w,_,run,_⟩ := a.arm.cert.observable_total a.arm.sound v ⟨link,ps,ok⟩
  have every := (Return.every_caller a.listed v pc ps link keep run).loaded low
  obtain ⟨x,m,l⟩ := all.unique (Sparse.total_of_steps low run)
  rw [x,m,l]
  exact ⟨_,every,a,mem,ps,rfl⟩

end RV2Lean.Flow.Arm
