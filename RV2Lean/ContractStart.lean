import RV2Lean.ContractMeets

/-! The class of a theorem `Meets T c` by what it assumes about the file's writable data.

`W` lists the writable load segments outside the code and `S` the writable sections, each as `(base, size)`. The tool and the judge read
both from the ELF file alone, so it is the same rule for every function. A theorem that assumes no start value of such memory is
`unconditional`. One that assumes the start values of exactly the sections, all of them and each in full, is in the class `startData`: it
speaks about a call in a state in which the writable memory of the file is as the file sets it, and about no other state. Nothing shows that a
caller is in such a state. Any other choice, such as one section of two, or a segment with the padding between its sections, is `conditional`.
For a file whose sections don't say this well (thread-local, overlapping or not in one writable data segment) `S` is empty, and nothing is in the class.

What is writable is decided by the flags of the load segment. Data in a segment without the write flag counts as constant, whatever the flags of its
section say: `Entry` fixes it to the bytes of the file, and a theorem that uses it can be `unconditional`. -/
open Machine.RiscV
namespace RV2Lean.Contract

/-- The one premise of the class: every part of `D` lies in memory and holds its start value, in full. -/
def StartData (D : List Seg) (m : List Byte) : Prop :=
  ∀ g ∈ D, g.base + g.size ≤ m.length ∧ ∀ j < g.size, byteAt m (g.base + j) = g.byte j

inductive Class where
  | unconditional
  | startData
  | conditional
  deriving DecidableEq, Repr

/-- `d` has a byte in one of the places. -/
def Data.meetsAny (W : List (Nat × Nat)) (d : Data) : Bool :=
  W.any fun w => decide (d.seg.base < w.1 + w.2 ∧ w.1 < d.seg.base + d.seg.size)
/-- `d` fixes start values that an earlier call may have changed. -/
def Data.held (W : List (Nat × Nat)) (d : Data) : Bool := d.loaded && d.meetsAny W

/-- The places in writable memory whose start values `T` assumes. -/
def assumed (W : List (Nat × Nat)) (T : Target) : List (Nat × Nat) := (T.data.filter (Data.held W)).map fun d => (d.seg.base, d.seg.size)

def classOf (W S : List (Nat × Nat)) (T : Target) : Class :=
  if (assumed (W ++ S) T).isEmpty then .unconditional
  else if S.all (assumed (W ++ S) T).contains && (assumed (W ++ S) T).all S.contains then .startData
  else .conditional

/-- The target that assumes nothing about the start values of writable data. -/
def Data.free (W : List (Nat × Nat)) (d : Data) : Data := if d.held W then {d with loaded := false} else d
def Target.free (W : List (Nat × Nat)) (T : Target) : Target := {T with data := T.data.map (Data.free W)}

/-- The segments that `T` assumes. -/
def Target.held (W : List (Nat × Nat)) (T : Target) : List Seg := (T.data.filter (Data.held W)).map (·.seg)

/-! ### The labels -/

theorem assumed_nil {W T} : (assumed W T).isEmpty = true ↔ ∀ d ∈ T.data, d.loaded = true → d.meetsAny W = false := by
  rw [List.isEmpty_iff, assumed, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  constructor
  · intro h d hd hl
    have := h d hd
    simpa [Data.held, hl] using this
  · intro h d hd q
    simp only [Data.held, Bool.and_eq_true] at q
    rw [h d hd q.1] at q
    exact absurd q.2 (by decide)

/-- `unconditional`: no part of the file's writable memory is assumed to hold its start value. -/
theorem classOf_unconditional {W S T} :
    classOf W S T = .unconditional ↔ ∀ d ∈ T.data, d.loaded = true → d.meetsAny (W ++ S) = false := by
  rw [← assumed_nil]
  unfold classOf
  split
  · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h
    refine ⟨fun e => ?_, fun e => absurd e h⟩
    split at e <;> cases e

/-- In the class `startData`, what is assumed about writable memory is exactly the sections. -/
theorem classOf_startData {W S T} (h : classOf W S T = .startData) (x : Nat × Nat) : x ∈ S ↔ x ∈ assumed (W ++ S) T := by
  unfold classOf at h
  split at h
  · cases h
  · split at h
    · rename_i a
      rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at a
      exact ⟨fun hx => List.contains_iff_mem.1 (a.1 x hx), fun hx => List.contains_iff_mem.1 (a.2 x hx)⟩
    · cases h

theorem free_unconditional (W S : List (Nat × Nat)) (T : Target) : classOf W S (T.free (W ++ S)) = .unconditional := by
  rw [classOf_unconditional]
  intro d hd hl
  rw [Target.free, List.mem_map] at hd
  obtain ⟨e, _, rfl⟩ := hd
  unfold Data.free at hl ⊢
  split at hl
  · cases hl
  · rename_i q
    rw [ite_eq_right q]
    simpa [Data.held, hl] using q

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

theorem data_places (W : List (Nat × Nat)) (s : State) (ds : List Data) :
    ((ds.map (Data.free W)).map (dataBlock s)).map Obj.place = (ds.map (dataBlock s)).map Obj.place := by
  rw [List.map_map, List.map_map, List.map_map]
  apply List.map_congr_left
  intro d _
  simp only [Function.comp, dataBlock, Obj.place, free_seg]

theorem blocks_places (W : List (Nat × Nat)) (T : Target) (i : CC2Lean.In) (ps : List Nat) (s : State) :
    (blocks (Target.free W T) i ps s).map Obj.place = (blocks T i ps s).map Obj.place := by
  unfold blocks
  rw [List.map_cons, List.map_cons, List.map_append, List.map_append]
  exact congrArg _ (congrArg _ (data_places W s T.data))

theorem entry_free {W : List (Nat × Nat)} {T : Target} {i : CC2Lean.In} {ps : List Nat} {s : State} :
    Entry T i ps s ↔ Entry (T.free W) i ps s ∧ StartData (T.held W) s.memory := by
  constructor
  · intro e
    have q := loaded_free (W := W).1 e.data
    exact ⟨⟨e.halted, e.trap, e.pc, e.size, e.fit, e.count, e.even, e.outside, e.align, e.room, e.top, e.args, e.nonnull, e.regions,
      q.1, pairwise_place (blocks_places W T i ps s).symm e.apart⟩, q.2⟩
  · rintro ⟨e, h⟩
    exact ⟨e.halted, e.trap, e.pc, e.size, e.fit, e.count, e.even, e.outside, e.align, e.room, e.top, e.args, e.nonnull, e.regions,
      loaded_free.2 ⟨e.data, h⟩, pairwise_place (blocks_places W T i ps s) e.apart⟩

theorem changeable_places (W : List (Nat × Nat)) (T : Target) (i : CC2Lean.In) (ps : List Nat) (s : State) :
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

theorem exit_free {W : List (Nat × Nat)} {T : Target} {c : CC2Lean.Contract} {i : CC2Lean.In} {ps : List Nat} {s t : State} : Exit (Target.free W T) c i ps s t ↔ Exit T c i ps s t := by
  constructor
  · intro e
    exact { post := e.post, saved := e.saved, size := e.size, frame := fun a h => e.frame a (outside_places (changeable_places W T i ps s).symm h) }
  · intro e
    exact { post := e.post, saved := e.saved, size := e.size, frame := fun a h => e.frame a (outside_places (changeable_places W T i ps s) h) }

/-- A theorem about `T` is the one that assumes nothing about writable data, with one more premise: the segments that `T`
assumes hold their start values. -/
theorem meets_free {W : List (Nat × Nat)} {T : Target} {c : CC2Lean.Contract} : Meets T c ↔ ∀ i ps s, c.pre i = true → Entry (T.free W) i ps s → StartData (T.held W) s.memory →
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
theorem Meets.startData {W : List (Nat × Nat)} {T : Target} {c : CC2Lean.Contract} (h : Meets (T.free W) c) : Meets T c :=
  meets_free.2 fun i ps s p e _ => h i ps s p e

end RV2Lean.Contract
