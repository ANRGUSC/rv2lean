import RV2Lean.Flow

/-! Sufficient entry conditions for acyclic fragments. Check all branches
and quantify over loaded values. No instruction evaluation, RAM contents,
output equality or fuel occurs in the entry condition. -/
open Machine.RiscV
namespace RV2Lean.Flow

def sketch (r : Reg → Nat) : Values := ⟨r, [], []⟩

structure Domain (f : Fn) where
  needs : (Reg → Nat) → Nat → Prop
  safe : ∀ v : Values, needs v.regs v.ram.length →
    ∃ w, f v = some (w,false) ∧ frame (w.atPC 0) = frame (v.atPC 0)

namespace Domain

variable {g f : Fn}

def leave : Domain Flow.leave := ⟨fun _ _ => True, fun v _ => ⟨v, rfl, rfl⟩⟩

def fork {p : Values → Prop} [∀ v, Decidable (p v)] (yes : Domain f) (no : Domain g) :
    Domain (Flow.fork p f g) where
  needs r n := yes.needs r n ∧ no.needs r n
  safe v h := by
    unfold Flow.fork
    split
    · exact yes.safe v h.1
    · exact no.safe v h.2

def target {a : Values → Nat} {q : Nat} (pureAddr : ∀ v, a (sketch v.regs) = a v)
    (rest : Domain g) : Domain (seq (guardTarget a q) g) where
  needs r n := a (sketch r) = q ∧ rest.needs r n
  safe v h := by
    have eq := h.1
    rw [pureAddr] at eq
    unfold seq guardTarget
    rw [ite_eq_left eq]
    exact rest.safe v h.2

def assign {d : Reg} {a : Values → Nat} (pureRhs : ∀ v, a (sketch v.regs) = a v)
    (pres : ∀ (v : Values) x, frame ((v.set d x).atPC 0) = frame (v.atPC 0))
    (rest : Domain g) : Domain (seq (Flow.assign d a) g) where
  needs r n := rest.needs ((sketch r).set d (a (sketch r))).regs n
  safe v h := by
    rw [pureRhs v] at h
    have he : ((sketch v.regs).set d (a v)).regs = (v.set d (a v)).regs := by
      unfold Values.set
      split <;> rfl
    rw [he] at h
    have hm : (v.set d (a v)).ram = v.ram := by unfold Values.set; split <;> rfl
    obtain ⟨w, ok, fr⟩ := rest.safe (v.set d (a v)) (by rw [hm]; exact h)
    exact ⟨w,ok,fr.trans (pres v _)⟩

def load {d : Reg} {width : Nat} {a : Values → Nat} {ext : Nat → Nat}
    (pureAddr : ∀ v, a (sketch v.regs) = a v)
    (pres : ∀ (v : Values) x, frame ((v.set d x).atPC 0) = frame (v.atPC 0))
    (rest : Domain g) : Domain (seq (Flow.load d width a ext) g) where
  needs r n := Stride.Fits n width (a (sketch r)) ∧
    ∀ x, rest.needs ((sketch r).set d x).regs n
  safe v h := by
    obtain ⟨ok,more⟩ := h
    rw [pureAddr v] at ok
    let x := ext (Stride.fetch v.ram (a v) width)
    let u := {v.set d x with log := v.log ++ [Event.load (a v) width]}
    have he : ((sketch v.regs).set d x).regs = u.regs := by
      unfold u Values.set
      split <;> rfl
    have hm : u.ram = v.ram := by unfold u Values.set; split <;> rfl
    obtain ⟨w,run,fr⟩ := rest.safe u (by rw [hm, ← he]; exact more x)
    refine ⟨w,?_,fr.trans (pres v x)⟩
    unfold seq Flow.load
    dsimp only
    unfold Stride.Fits at ok
    rw [ite_eq_left ok]
    exact run

def store {width : Nat} {a x : Values → Nat} (pureAddr : ∀ v, a (sketch v.regs) = a v)
    (rest : Domain g) : Domain (seq (Flow.store width a x) g) where
  needs r n := Stride.Fits n width (a (sketch r)) ∧ rest.needs r n
  safe v h := by
    obtain ⟨ok,more⟩ := h
    rw [pureAddr v] at ok
    let u := {v with ram := Stride.put v.ram (a v) width (x v),
                     log := v.log ++ [Event.store (a v) width (x v)]}
    obtain ⟨w,run,fr⟩ := rest.safe u (by simpa only [u,Stride.length_put] using more)
    refine ⟨w,?_,fr⟩
    unfold seq Flow.store
    dsimp only
    unfold Stride.Fits at ok
    rw [ite_eq_left ok]
    exact run

/-- A total function on its proved domain. There is no value on failure. -/
def result (dom : Domain f) (v : Values) (h : dom.needs v.regs v.ram.length) : Values :=
  ((f v).get (by obtain ⟨_,run,_⟩ := dom.safe v h; rw [run]; rfl)).1

theorem total {tick : Action} {p : Nat} (dom : Domain f) (cert : Sound tick p 0 0 f)
    (v : Values) (h : dom.needs v.regs v.ram.length) :
    Total tick (v.atPC p) ((dom.result v h).get 10) (dom.result v h).ram (dom.result v h).log := by
  obtain ⟨w,run,fr⟩ := dom.safe v h
  have eq : dom.result v h = w := by simp [result,run]
  rw [eq]
  exact cert.total run fr

end Domain
end RV2Lean.Flow
