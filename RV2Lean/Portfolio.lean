import RV2Lean.Sparse
import RV2Lean.Widen

/-! A union of two independently verified selections of the same ROM.
Both branches have their own fragment soundness and observation policy.
The original branch has priority, including its memory footprint. -/
open Machine.RiscV
namespace RV2Lean

def Covers (small rom : Image) : Prop :=
  ∀ p cell, (index small.base p).bind (fun i => small.text[i]?) = some cell →
    (index rom.base p).bind (fun i => rom.text[i]?) = some cell

theorem Covers.step {small rom : Image} (h : Covers small rom) {s t : State}
    (ok : machine small s = some t) : machine rom s = some t := by
  cases hi : index small.base s.pc with
  | none => simp [machine,hi] at ok
  | some i =>
    cases hc : small.text[i]? with
    | none => simp [machine,hi,hc] at ok
    | some cell =>
      have eq := h s.pc cell (by simp [hi,hc])
      cases hj : index rom.base s.pc with
      | none => simp [hj] at eq
      | some j =>
        simp only [hj,Option.bind_some] at eq
        simpa [machine,hi,hc,hj,eq] using ok

namespace Flow
open Layout

structure Arm (pc : Nat) where
  fn : Fn
  cert : Layout.Cert fn
  fields : Descriptors
  tick : Action
  sound : Sound tick pc 0 0 fn

namespace Arm
variable {pc : Nat} (a b : Arm pc)
def accepts (v : Values) := allows a.cert a.fields v
def run (v : Values) (h : a.accepts v) :=
  a.cert.result h.2 v (entry_observed a.fields v h.1)
def writes (v : Values) := a.cert.writes (observed a.fields v)
def Loaded (rom : Image) := ∀ {s t}, a.tick s = some t → machine rom s = some t

theorem total (rom : Image) (loaded : a.Loaded rom) (v : Values) (h : a.accepts v) :
    Total (machine rom) (v.atPC pc) ((a.run v h).get 10) (a.run v h).ram (a.run v h).log :=
  Sparse.total_of_steps loaded (a.cert.total a.sound h.2 v (entry_observed a.fields v h.1))

theorem frame (v : Values) (h : a.accepts v) (i : Nat) (sep : Outside (a.writes v) i) :
    (a.run v h).ram[i]? = v.ram[i]? :=
  a.cert.result_frame h.2 v (entry_observed a.fields v h.1) i sep

def union (v : Values) := a.accepts v ∨ b.accepts v

theorem strict (m : Pattern) (r : Reg → Nat) (n : Nat) (link : (sketch r).get 1 = 0)
    (old : a.cert.accepts (m.layout a.fields r n) = false)
    (fresh : b.cert.accepts (m.layout b.fields r n) = true) :
    ∃ v, a.union b v ∧ ¬a.accepts v := by
  let v : Values := ⟨r,m.ram n,[]⟩
  have eq (f : Descriptors) : observed f v = m.layout f r n := by
    simp only [v,observed,Layout.observe,Pattern.layout,Pattern.fetch,
               show (m.ram n).length = n from List.length_ofFn]
  refine ⟨v,Or.inr ⟨link,?_⟩,?_⟩
  · rw [eq]; exact fresh
  · intro h
    have bad := h.2
    rw [eq,old] at bad
    contradiction

instance (v : Values) : Decidable (a.accepts v) := by
  unfold accepts allows
  infer_instance

def select (v : Values) (h : a.union b v) :=
  if ok : a.accepts v then a.run v ok else b.run v (h.resolve_left ok)

def footprint (v : Values) := if a.accepts v then a.writes v else b.writes v

theorem retain (v : Values) (h : a.accepts v) :
    a.select b v (Or.inl h) = a.run v h ∧ a.footprint b v = a.writes v := by
  simp [select,footprint,h]

theorem correct (rom : Image) (left : a.Loaded rom) (right : b.Loaded rom)
    (v : Values) (h : a.union b v) :
    Total (machine rom) (v.atPC pc) ((a.select b v h).get 10)
      (a.select b v h).ram (a.select b v h).log := by
  unfold select
  split
  next ok => exact a.total rom left v ok
  next no => exact b.total rom right v (h.resolve_left no)

theorem frame_union (v : Values) (h : a.union b v) (i : Nat)
    (sep : Outside (a.footprint b v) i) : (a.select b v h).ram[i]? = v.ram[i]? := by
  unfold select
  split
  next ok => exact a.frame v ok i (by simpa [footprint,ok] using sep)
  next no => exact b.frame v (h.resolve_left no) i (by simpa [footprint,no] using sep)

end Arm
end Flow
end RV2Lean
