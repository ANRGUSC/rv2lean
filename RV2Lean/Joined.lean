import RV2Lean.Admission
import RV2Lean.Portfolio
import RV2Lean.Repeat

/-! Join any number of certificates for one entry on their observable domains.

    `Arm.union` keeps the published descriptor lists. Here an arm covers every
    state for which *some* finite list of initial words is accepted, which
    `Cert.observable_total` already justifies. The arms run the same bytes from
    the same state, so their results agree and the choice of arm is irrelevant. -/

open Machine.RiscV
namespace RV2Lean

theorem drive_more {tick : Action} {stop n k : Nat} {s t : State}
    (h : drive tick stop n s = .returned t) : drive tick stop (n+k) s = .returned t := by
  induction n generalizing s with
  | zero =>
    cases k with
    | zero => exact h
    | succ k =>
      rw [Nat.zero_add]
      simp only [drive] at h ⊢
      split at h
      · contradiction
      next ha =>
        split at h
        next he => simp [ha,he]; simpa using h
        · contradiction
  | succ n ih =>
    rw [Nat.add_right_comm]
    simp only [drive] at h ⊢
    split at h
    · contradiction
    next ha =>
      split at h
      next he => simp [ha,he]; simpa using h
      next he =>
        split at h
        · contradiction
        next ht => simp [ha,he]; exact ih h

/-- One machine has at most one observable result. -/
theorem Total.unique {tick : Action} {s : State} {a b : Nat} {m k : List Byte} {e f : List Event}
    (x : Total tick s a m e) (y : Total tick s b k f) : a = b ∧ m = k ∧ e = f := by
  obtain ⟨i,hi⟩ := x
  obtain ⟨j,hj⟩ := y
  cases ei : drive tick 0 i s with
  | returned t =>
    cases ej : drive tick 0 j s with
    | returned u =>
      have p := drive_more (k := j) ei
      have q := drive_more (k := i) ej
      rw [Nat.add_comm j i,p] at q
      cases q
      rw [ei] at hi
      rw [ej,hi] at hj
      simp only [Option.some.injEq,Prod.mk.injEq] at hj
      exact ⟨hj.1,hj.2.2.1,hj.2.2.2⟩
    | _ => simp [ej,observe] at hj
  | _ => simp [ei,observe] at hi

namespace Flow.Arm
open Layout
variable {pc : Nat}

/-- Run the arm's own whole-state function and keep a framed return. -/
def ends (a : Arm pc) (v : Values) : Option Values :=
  match a.fn v with
  | some (w,false) => if RV2Lean.frame (w.atPC 0) = RV2Lean.frame (v.atPC 0) then some w else none
  | _ => none

theorem ends_total {a : Arm pc} {v w : Values} (h : a.ends v = some w) :
    Total a.tick (v.atPC pc) (w.get 10) w.ram w.log := by
  unfold ends at h
  split at h
  next u run =>
    split at h
    next fr => cases h; exact a.sound.total run fr
    · contradiction
  · contradiction

theorem ends_observable (a : Arm pc) (v : Values) (h : a.cert.Observable v) :
    ∃ w, a.ends v = some w := by
  obtain ⟨link,ps,ok⟩ := h
  obtain ⟨w,run,fr⟩ := a.cert.returns ok v (entry_observe ps v link)
  exact ⟨w,by simp [ends,run,fr]⟩

theorem ends_accepts (a : Arm pc) (v : Values) (h : a.accepts v) : a.ends v = some (a.run v h) := by
  obtain ⟨w,run,fr⟩ := a.cert.returns h.2 v (entry_observed a.fields v h.1)
  simp [ends,Arm.run,Cert.result,run,fr]

/-- Some arm accepts some finite list of observed words. -/
def Covered (as : List (Arm pc)) (v : Values) : Prop := ∃ a ∈ as, a.cert.Observable v

/-- The first arm that returns. No domain proof is needed to compute it. -/
def pick (as : List (Arm pc)) (v : Values) : Values := (as.findSome? (ends · v)).getD v

theorem covered_of_accepts {as : List (Arm pc)} {a : Arm pc} (mem : a ∈ as) {v : Values}
    (h : a.accepts v) : Covered as v :=
  ⟨a,mem,a.cert.observable_of_observed a.fields v h⟩

/-- A test with the fixed descriptor lists. It needs no proposed words. -/
def test (as : List (Arm pc)) (v : Values) : Bool := as.any fun a => decide (a.accepts v)

theorem covered_of_test {as : List (Arm pc)} {v : Values} (h : test as v = true) : Covered as v := by
  obtain ⟨a,mem,ok⟩ := List.any_eq_true.mp h
  exact covered_of_accepts mem (of_decide_eq_true ok)

/-- On the first arm's published domain nothing changes, including registers. -/
theorem pick_first (a : Arm pc) (as : List (Arm pc)) (v : Values) (h : a.accepts v) :
    pick (a :: as) v = a.run v h := by
  simp [pick,a.ends_accepts v h]

theorem covered_total {as : List (Arm pc)} (rom : Image) (loaded : ∀ a ∈ as, a.Loaded rom)
    (v : Values) (h : Covered as v) :
    Total (machine rom) (v.atPC pc) ((pick as v).get 10) (pick as v).ram (pick as v).log := by
  obtain ⟨a,mem,obs⟩ := h
  obtain ⟨w,ok⟩ := a.ends_observable v obs
  unfold pick
  cases found : as.findSome? (ends · v) with
  | none => rw [List.findSome?_eq_none_iff.mp found a mem] at ok; contradiction
  | some u =>
    obtain ⟨b,hb,run⟩ := List.exists_of_findSome?_eq_some found
    exact Sparse.total_of_steps (loaded b hb) (ends_total run)

/-- Every accepted observation of every arm bounds the memory that can change. -/
theorem covered_frame {as : List (Arm pc)} (rom : Image) (loaded : ∀ a ∈ as, a.Loaded rom)
    (v : Values) (link : v.get 1 = 0) {a : Arm pc} (mem : a ∈ as) (ps : List Nat)
    (ok : a.cert.accepts (Layout.observe ps v) = true) (i : Nat)
    (sep : Outside (a.cert.writes (Layout.observe ps v)) i) :
    (pick as v).ram[i]? = v.ram[i]? := by
  obtain ⟨w,_,run,keep⟩ := a.cert.observable_total a.sound v ⟨link,ps,ok⟩
  have all := covered_total rom loaded v ⟨a,mem,link,ps,ok⟩
  rw [(all.unique (Sparse.total_of_steps (loaded a mem) run)).2.1]
  exact keep ps ok i sep

theorem loaded_nil (rom : Image) : ∀ a ∈ ([] : List (Arm pc)), a.Loaded rom := by simp

theorem loaded_cons {rom : Image} {a : Arm pc} {as : List (Arm pc)} (h : a.Loaded rom)
    (t : ∀ b ∈ as, b.Loaded rom) : ∀ b ∈ a :: as, b.Loaded rom := by
  intro b mem
  cases mem with
  | head => exact h
  | tail _ m => exact t b m

/-- Decide membership on a concrete state from proposed observations. A `false`
    only means that none of these lists was accepted. -/
def member (as : List (Arm pc)) (lists : List (List Nat)) (r : Reg → Nat) (n : Nat)
    (bytes : Nat → Byte) : Bool :=
  as.any fun a => admitted a.cert.accepts a.fields r n bytes ||
    lists.any fun ps => admitted a.cert.accepts (fun _ _ => ps) r n bytes

theorem member_sound (as : List (Arm pc)) (lists : List (List Nat)) (r : Reg → Nat) (n : Nat)
    (bytes : Nat → Byte) (h : member as lists r n bytes = true) : Covered as (dense r n bytes) := by
  obtain ⟨a,mem,ok⟩ := List.any_eq_true.mp h
  refine ⟨a,mem,?_⟩
  rcases Bool.or_eq_true _ _ ▸ ok with ok | ok
  · exact a.cert.observable_of_observed a.fields _ ((admitted_iff _ _ _ _ _).mp ok)
  · obtain ⟨ps,_,ok⟩ := List.any_eq_true.mp ok
    exact a.cert.observable_of_observed (fun _ _ => ps) _ ((admitted_iff _ _ _ _ _).mp ok)

end Flow.Arm
end RV2Lean
