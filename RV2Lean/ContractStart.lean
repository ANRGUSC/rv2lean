import RV2Lean.ContractMeets

/-! The class of a theorem `Meets T c` by what it assumes about the file's writable data.

`W` lists the bases of the file's writable load segments outside the code. The tool and the judge read it from the ELF file
alone, so it is the same rule for every function. A theorem that assumes no start value of such a segment is `unconditional`.
One that assumes them all, each segment in full, is in the class `startData`: it speaks about a call in a state in which the
writable memory of the file is as the file sets it, and about no other state. Nothing shows that a caller is in such a state.
Any other choice, such as one segment of two, is `conditional`. -/
open Machine.RiscV
namespace RV2Lean.Contract

/-- The one premise of the class: every segment of `D` lies in memory and holds its start value, in full. -/
def StartData (D : List Seg) (m : List Byte) : Prop :=
  ∀ g ∈ D, g.base + g.size ≤ m.length ∧ ∀ j < g.size, byteAt m (g.base + j) = g.byte j

inductive Class where
  | unconditional
  | startData
  | conditional
  deriving DecidableEq, Repr

/-- `d` fixes start values that an earlier call may have changed. -/
def Data.held (W : List Nat) (d : Data) : Bool := d.loaded && W.contains d.seg.base

/-- Bases of the writable segments whose start values `T` assumes. -/
def assumed (W : List Nat) (T : Target) : List Nat := (T.data.filter (Data.held W)).map (·.seg.base)

def classOf (W : List Nat) (T : Target) : Class :=
  if (assumed W T).isEmpty then .unconditional
  else if W.all (assumed W T).contains then .startData
  else .conditional

/-- The target that assumes nothing about the start values of writable data. -/
def Data.free (W : List Nat) (d : Data) : Data := if d.held W then {d with loaded := false} else d
def Target.free (W : List Nat) (T : Target) : Target := {T with data := T.data.map (Data.free W)}

/-- The segments that `T` assumes. -/
def Target.held (W : List Nat) (T : Target) : List Seg := (T.data.filter (Data.held W)).map (·.seg)

/-! ### The labels -/

/-- `unconditional` is decided as before the class existed. -/
theorem classOf_unconditional {W T} :
    classOf W T = .unconditional ↔ ∀ d ∈ T.data, d.loaded = true → d.seg.base ∉ W := by
  unfold classOf assumed
  constructor
  · intro h d hd hl hw
    split at h
    · rename_i e
      rw [List.isEmpty_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at e
      exact e d hd (by simp [Data.held, hl, hw])
    · split at h <;> cases h
  · intro h
    rw [ite_eq_left]
    rw [List.isEmpty_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro d hd q
    simp only [Data.held, Bool.and_eq_true, List.contains_iff_mem] at q
    exact h d hd q.1 q.2

/-- In the class `startData`, every writable segment of the file is assumed. -/
theorem classOf_startData {W T} (h : classOf W T = .startData) :
    ∀ w ∈ W, ∃ d ∈ T.data, d.seg.base = w ∧ d.loaded = true := by
  unfold classOf at h
  split at h
  · cases h
  · split at h
    · rename_i a
      intro w hw
      have := List.all_eq_true.1 a w hw
      rw [List.contains_iff_mem, assumed, List.mem_map] at this
      obtain ⟨d, hd, e⟩ := this
      rw [List.mem_filter, Data.held, Bool.and_eq_true] at hd
      exact ⟨d, hd.1, e, hd.2.1⟩
    · cases h

/-- With one writable segment there is nothing between the two classes. -/
theorem classOf_one {w T} : classOf [w] T ≠ .conditional := by
  unfold classOf
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · rename_i e a
      exfalso
      apply a
      rw [List.all_eq_true]
      intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      rw [List.contains_iff_mem]
      cases h : assumed [x] T with
      | nil => rw [h] at e; exact absurd rfl e
      | cons y ys =>
        have hy : y ∈ assumed [x] T := by rw [h]; exact List.mem_cons_self
        have hy' := hy
        rw [assumed, List.mem_map] at hy'
        obtain ⟨d, hd, q⟩ := hy'
        rw [List.mem_filter, Data.held, Bool.and_eq_true, List.contains_iff_mem, List.mem_singleton] at hd
        rw [← h, show x = y from hd.2.2.symm.trans q]
        rw [show x = y from hd.2.2.symm.trans q] at hy
        exact hy

theorem free_unconditional (W : List Nat) (T : Target) : classOf W (T.free W) = .unconditional := by
  rw [classOf_unconditional]
  intro d hd hl hw
  rw [Target.free, List.mem_map] at hd
  obtain ⟨e, _, rfl⟩ := hd
  unfold Data.free at hl hw
  split at hl
  · cases hl
  · rename_i q
    rw [ite_eq_right q] at hw
    exact q (by simp [Data.held, hl, hw])

/-! ### The class means the premise and nothing else -/

theorem free_seg (W d) : (Data.free W d).seg = d.seg := by unfold Data.free; split <;> rfl
theorem free_written (W d) : (Data.free W d).written = d.written := by unfold Data.free; split <;> rfl

theorem loaded_free {W m} : ∀ {ds : List Data},
    Loaded m ds ↔ Loaded m (ds.map (Data.free W)) ∧ StartData ((ds.filter (Data.held W)).map (·.seg)) m
  | [] => ⟨fun _ => ⟨True.intro, fun _ h => by simp at h⟩, fun _ => True.intro⟩
  | d :: ds => by
    have ih := loaded_free (W := W) (m := m) (ds := ds)
    rw [List.map_cons]
    unfold Loaded
    rw [free_seg, ih]
    by_cases q : d.held W = true
    · have hl : d.loaded = true := by simp only [Data.held, Bool.and_eq_true] at q; exact q.1
      have hf : (Data.free W d).loaded = false := by simp [Data.free, q]
      rw [List.filter_cons_of_pos q, List.map_cons, hf]
      constructor
      · rintro ⟨a, b, c, e⟩
        refine ⟨⟨a, fun h => by simp at h, c⟩, ?_⟩
        intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ⟨a, b hl⟩
        · exact e g hg
      · rintro ⟨⟨a, _, c⟩, e⟩
        exact ⟨a, fun _ => (e d.seg List.mem_cons_self).2, c, fun g hg => e g (List.mem_cons_of_mem _ hg)⟩
    · have hf : Data.free W d = d := by simp [Data.free, q]
      rw [List.filter_cons_of_neg q, hf]
      constructor
      · rintro ⟨a, b, c, e⟩; exact ⟨⟨a, b, c⟩, e⟩
      · rintro ⟨⟨a, b, c⟩, e⟩; exact ⟨a, b, c, e⟩

/-- Blocks of the same places. What they hold at the call doesn't matter for being apart or for what may change. -/
def Obj.place (o : Obj) : Nat × Nat := (o.base, o.len)

theorem apart_place {a b a' b' : Obj} (h : a.place = a'.place) (h' : b.place = b'.place) : Apart a b ↔ Apart a' b' := by
  simp only [Obj.place, Prod.mk.injEq] at h h'
  unfold Apart
  rw [h.1, h.2, h'.1, h'.2]

theorem pairwise_place : ∀ {l l' : List Obj}, l.map Obj.place = l'.map Obj.place → l.Pairwise Apart → l'.Pairwise Apart
  | [], [], _, _ => List.Pairwise.nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, a' :: l', h, p => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    rw [List.pairwise_cons] at p ⊢
    refine ⟨fun b' hb' => ?_, pairwise_place h.2 p.2⟩
    have : b'.place ∈ l.map Obj.place := by rw [h.2]; exact List.mem_map_of_mem hb'
    obtain ⟨b, hb, e⟩ := List.mem_map.1 this
    exact (apart_place h.1 e).1 (p.1 b hb)

theorem data_places (W : List Nat) (s : State) (ds : List Data) :
    ((ds.map (Data.free W)).map (dataBlock s)).map Obj.place = (ds.map (dataBlock s)).map Obj.place := by
  rw [List.map_map, List.map_map, List.map_map]
  apply List.map_congr_left
  intro d _
  simp only [Function.comp, dataBlock, Obj.place, free_seg]

theorem blocks_places (W : List Nat) (T : Target) (i : CC2Lean.In) (ps : List Nat) (s : State) :
    (blocks (Target.free W T) i ps s).map Obj.place = (blocks T i ps s).map Obj.place := by
  unfold blocks
  rw [List.map_cons, List.map_cons, List.map_append, List.map_append]
  exact congrArg _ (congrArg _ (data_places W s T.data))

theorem entry_free {W : List Nat} {T : Target} {i : CC2Lean.In} {ps : List Nat} {s : State} :
    Entry T i ps s ↔ Entry (T.free W) i ps s ∧ StartData (T.held W) s.memory := by
  constructor
  · intro e
    have q := loaded_free (W := W).1 e.data
    exact ⟨⟨e.halted, e.trap, e.pc, e.size, e.fit, e.count, e.even, e.outside, e.align, e.room, e.top, e.args, e.nonnull, e.regions,
      q.1, pairwise_place (blocks_places W T i ps s).symm e.apart⟩, q.2⟩
  · rintro ⟨e, h⟩
    exact ⟨e.halted, e.trap, e.pc, e.size, e.fit, e.count, e.even, e.outside, e.align, e.room, e.top, e.args, e.nonnull, e.regions,
      loaded_free.2 ⟨e.data, h⟩, pairwise_place (blocks_places W T i ps s) e.apart⟩

theorem changeable_places (W : List Nat) (T : Target) (i : CC2Lean.In) (ps : List Nat) (s : State) :
    (changeable (Target.free W T) i ps s).map Obj.place = (changeable T i ps s).map Obj.place := by
  have key : ((T.data.map (Data.free W)).filter (·.written)) = (T.data.filter (·.written)).map (Data.free W) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro d _
    exact free_written W d
  unfold changeable
  rw [List.map_cons, List.map_cons, List.map_append, List.map_append]
  have := data_places W s (T.data.filter (·.written))
  rw [← key] at this
  exact congrArg _ (congrArg _ this)

theorem outside_places {l l' : List Obj} (h : l.map Obj.place = l'.map Obj.place) {a : Nat}
    (p : ∀ o ∈ l, ¬ (o.base ≤ a ∧ a < o.base + o.len)) : ∀ o ∈ l', ¬ (o.base ≤ a ∧ a < o.base + o.len) := by
  intro o ho
  have : o.place ∈ l.map Obj.place := by rw [h]; exact List.mem_map_of_mem ho
  obtain ⟨b, hb, e⟩ := List.mem_map.1 this
  simp only [Obj.place, Prod.mk.injEq] at e
  rw [← e.1, ← e.2]
  exact p b hb

theorem exit_free {W : List Nat} {T : Target} {c : CC2Lean.Contract} {i : CC2Lean.In} {ps : List Nat} {s t : State} : Exit (Target.free W T) c i ps s t ↔ Exit T c i ps s t := by
  constructor
  · intro e
    exact { post := e.post, saved := e.saved, size := e.size, frame := fun a h => e.frame a (outside_places (changeable_places W T i ps s).symm h) }
  · intro e
    exact { post := e.post, saved := e.saved, size := e.size, frame := fun a h => e.frame a (outside_places (changeable_places W T i ps s) h) }

/-- A theorem about `T` is the one that assumes nothing about writable data, with one more premise: the segments that `T`
assumes hold their start values. -/
theorem meets_free {W : List Nat} {T : Target} {c : CC2Lean.Contract} : Meets T c ↔ ∀ i ps s, c.pre i = true → Entry (T.free W) i ps s → StartData (T.held W) s.memory →
    ∃ t, Run (tick T.code) (look s 1) s t ∧ Exit (T.free W) c i ps s t := by
  constructor
  · intro h i ps s p e d
    obtain ⟨t, r, x⟩ := h i ps s p (entry_free.2 ⟨e, d⟩)
    exact ⟨t, r, exit_free.2 x⟩
  · intro h i ps s p e
    have q := entry_free (W := W).1 e
    obtain ⟨t, r, x⟩ := h i ps s p q.1 q.2
    exact ⟨t, r, exit_free.1 x⟩

/-- So a proof that needs no start values gives one in the class. -/
theorem Meets.startData {W : List Nat} {T : Target} {c : CC2Lean.Contract} (h : Meets (T.free W) c) : Meets T c :=
  meets_free.2 fun i ps s p e _ => h i ps s p e

end RV2Lean.Contract
