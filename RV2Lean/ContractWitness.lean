import RV2Lean.ContractMeets
import RV2Lean.ContractStart

/-! # The premises of `Meets` can hold

`Room` is a finite list of comparisons over one input and one placement. `Room.entry` builds a
machine state from it that satisfies `Entry`. A generated module decides `Room` for one frozen
sample, so that its theorem isn't true only because its premises never hold. -/
namespace RV2Lean.Contract
open Machine.RiscV

instance Fit.dec : (ks : List Kind) → (vs : List (BitVec 64)) → Decidable (Fit ks vs)
  | [], [] => .isTrue trivial
  | [], _ :: _ => .isFalse id
  | k :: ks, vs => by
    cases k
    case region => exact Fit.dec ks vs
    all_goals
      cases vs with
      | nil => exact .isFalse id
      | cons v vs =>
        have := Fit.dec ks vs
        exact inferInstanceAs (Decidable (_ ∧ _))

/-- Two spans of memory, each a start and a length, share no byte. -/
def Clear (a b : Nat × Nat) : Prop := a.2 = 0 ∨ b.2 = 0 ∨ a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1

instance (a b) : Decidable (Clear a b) := inferInstanceAs (Decidable (_ ∨ _))

def spans (T : Target) (i : CC2Lean.In) (ps : List Nat) (sp : Nat) : List (Nat × Nat) :=
  (sp - T.frame, T.frame + above (place T.face.params i.scalars ps 0)) ::
    (List.zipWith (fun p r => (p, r.length)) ps i.regions ++ T.data.map fun d => (d.seg.base, d.seg.size))

def words (T : Target) (i : CC2Lean.In) (ps : List Nat) := place T.face.params i.scalars ps 0

/-- There is room for this input at these addresses in a memory of `N` bytes. -/
structure Room (T : Target) (i : CC2Lean.In) (ps : List Nat) (sp ra N : Nat) : Prop where
  size : N ≤ 4294967296
  fit : Fit T.face.params i.scalars
  count : i.regions.length = (T.face.params.filter (· = .region)).length
  places : ps.length = i.regions.length
  back : ra < 4294967296 ∧ ra % 2 = 0
  outside : ¬ (T.code.base ≤ ra ∧ ra < T.code.base + T.code.size)
  stack : sp < 4294967296 ∧ sp % 16 = 0
  room : T.frame ≤ sp
  top : sp + above (words T i ps) ≤ N
  small : ∀ w ∈ words T i ps, w.getD 0 < 4294967296
  nonnull : 0 ∉ ps
  regions : ∀ q ∈ ps.zip i.regions, q.1 + q.2.length < 4294967296 ∧ (q.2.length = 0 ∨ q.1 + q.2.length ≤ N)
  data : ∀ d ∈ T.data, d.seg.base + d.seg.size ≤ N
  clear : (spans T i ps sp).Pairwise Clear

instance (T i ps sp ra N) : Decidable (Room T i ps sp ra N) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩,
     fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩⟩

/-- The byte of the first block that covers an address. -/
def value : List Obj → Nat → Nat
  | [], _ => 0
  | o :: os, a => if o.base ≤ a ∧ a < o.base + o.len then o.start (a - o.base) else value os a

theorem value_at {os : List Obj} (h : os.Pairwise Apart) {o : Obj} (m : o ∈ os) {j : Nat}
    (hj : j < o.len) : value os (o.base + j) = o.start j := by
  induction os with
  | nil => simp at m
  | cons x os ih =>
    rw [List.pairwise_cons] at h
    unfold value
    rcases List.mem_cons.mp m with rfl | m'
    · rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · have := h.1 o m'
      unfold Apart at this
      rw [ite_eq_right (by omega)]
      exact ih h.2 m'

/-- The stack arguments as a block. -/
def argBlock (ws : List (Option Nat)) (sp : Nat) : Obj :=
  ⟨sp, above ws, fun j => match ws[8 + j / 4]? with
    | some (some w) => V.byte w (j % 4)
    | _ => 0⟩

def contents (T : Target) (i : CC2Lean.In) (ps : List Nat) (sp : Nat) : List Obj :=
  argBlock (words T i ps) sp :: (List.zipWith regionBlock ps i.regions ++
    T.data.map fun d => ⟨d.seg.base, d.seg.size, d.seg.byte⟩)

def firstRegs (ws : List (Option Nat)) (sp ra : Nat) (r : Reg) : Nat :=
  if r.val = 1 then ra else if r.val = 2 then sp else
    if 10 ≤ r.val ∧ r.val < 18 then (ws[r.val - 10]?.getD none).getD 0 else 0

/-- A state at the call. -/
def first (T : Target) (i : CC2Lean.In) (ps : List Nat) (sp ra N : Nat) : State where
  pc := T.entry
  regs := firstRegs (words T i ps) sp ra
  memory := List.ofFn (n := N) fun a => ⟨value (contents T i ps sp) a.val % 256, Nat.mod_lt _ (by decide)⟩

section
variable {T : Target} {i : CC2Lean.In} {ps : List Nat} {sp ra N : Nat}

theorem first_byte {a : Nat} (h : a < N) :
    byteAt (first T i ps sp ra N).memory a = value (contents T i ps sp) a % 256 := by
  unfold byteAt first
  simp [h]

theorem first_look {r : Reg} (h : r ≠ 0) (l : firstRegs (words T i ps) sp ra r < 4294967296) :
    look (first T i ps sp ra N) r = firstRegs (words T i ps) sp ra r := by
  unfold look Machine.RiscV.read
  rw [ite_eq_right h]
  exact Nat.mod_eq_of_lt l

theorem args_of {s : State} : ∀ (ws : List (Option Nat)) (n : Nat),
    (∀ k w, ws[k]? = some (some w) → (if n + k < 8 then look s (regOf (10 + (n + k))) = w
      else word 4 (byteAt s.memory) (look s 2 + 4 * (n + k - 8)) = w)) → Args s n ws
  | [], _, _ => trivial
  | x :: ws, n, h => by
    have t : Args s (n + 1) ws := args_of ws (n + 1) fun k w e => by
      have := h (k + 1) w (by simpa using e)
      rwa [show n + (k + 1) = n + 1 + k by omega] at this
    cases x with
    | none => exact t
    | some w => exact ⟨h 0 w rfl, t⟩

theorem word_of {w : Nat} {f : Nat → Nat} {j : Nat} (hw : w < 4294967296)
    (h : ∀ k < 4, f (j + k) = V.byte w k) : word 4 f j = w := by
  change V.cat (f j) (f (j + 1)) (f (j + 2)) (f (j + 3)) = w
  have h0 := h 0 (by decide)
  rw [Nat.add_zero] at h0
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  unfold V.cat V.byte
  omega

theorem apart_contents {o os} (h : (o :: os).Pairwise Apart) {a : Obj}
    (l : o.base ≤ a.base ∧ a.base + a.len ≤ o.base + o.len) : (a :: os).Pairwise Apart := by
  rw [List.pairwise_cons] at h ⊢
  refine ⟨fun x m => ?_, h.2⟩
  have := h.1 x m
  unfold Apart at *
  omega

theorem regions_of {m : List Byte} : ∀ (ps : List Nat) (rs : List (List (BitVec 8))), ps.length = rs.length →
    (∀ q ∈ ps.zip rs, q.1 + q.2.length < 4294967296 ∧ (q.2.length = 0 ∨ q.1 + q.2.length ≤ m.length)) →
    (∀ o ∈ List.zipWith regionBlock ps rs, ∀ j < o.len, byteAt m (o.base + j) = o.start j) → Regions m ps rs
  | [], [], _, _, _ => trivial
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | p :: ps, r :: rs, h, q, b => by
    have q0 := q (p, r) (by simp)
    refine ⟨q0.1, q0.2, b (regionBlock p r) (by simp), regions_of ps rs (by simpa using h) ?_ ?_⟩
    · intro x hx; exact q x (by simp [hx])
    · intro x hx; exact b x (by simp [hx])

theorem mem_blocks {o : Obj} : ∀ {ps : List Nat} {rs : List (List (BitVec 8))},
    o ∈ List.zipWith regionBlock ps rs → ∃ q ∈ ps.zip rs, regionBlock q.1 q.2 = o
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, r :: rs, h => by
    rw [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨(p, r), by simp, rfl⟩
    · obtain ⟨q, m, e⟩ := mem_blocks h
      exact ⟨q, by simp [m], e⟩

theorem loaded_of {m : List Byte} : ∀ (ds : List Data), (∀ d ∈ ds, d.seg.base + d.seg.size ≤ m.length ∧
    ∀ j < d.seg.size, byteAt m (d.seg.base + j) = d.seg.byte j) → Loaded m ds
  | [], _ => trivial
  | d :: ds, h => ⟨(h d (by simp)).1, fun _ => (h d (by simp)).2, loaded_of ds fun x hx => h x (by simp [hx])⟩

theorem Room.entry (h : Room T i ps sp ra N) : Entry T i ps (first T i ps sp ra N) := by
  have small : ∀ k w : Nat, (words T i ps)[k]? = some (some w) → w < 4294967296 := fun k w e =>
    h.small _ (List.mem_of_getElem? e)
  have regs : ∀ r, firstRegs (words T i ps) sp ra r < 4294967296 := by
    intro r
    unfold firstRegs
    split
    · exact h.back.1
    · split
      · exact h.stack.1
      · split
        · cases e : (words T i ps)[r.val - 10]? with
          | none => decide
          | some w => cases w with
            | none => decide
            | some w => exact small _ w e
        · decide
  have h1 : look (first T i ps sp ra N) 1 = ra := first_look (by decide) (regs _)
  have h2 : look (first T i ps sp ra N) 2 = sp := first_look (by decide) (regs _)
  have len : (first T i ps sp ra N).memory.length = N := List.length_ofFn
  have ap : (blocks T i ps (first T i ps sp ra N)).Pairwise Apart := by
    have : (blocks T i ps (first T i ps sp ra N)).map (fun o => (o.base, o.len)) = spans T i ps sp := by
      unfold blocks spans
      rw [h2]
      simp [List.map_zipWith, regionBlock, dataBlock, Function.comp_def]
    have c := h.clear
    rw [← this, List.pairwise_map] at c
    exact c
  have ap' : (contents T i ps sp).Pairwise Apart := by
    have m : (T.data.map (dataBlock (first T i ps sp ra N))).map (fun o => (o.base, o.len)) =
        (T.data.map fun d => (⟨d.seg.base, d.seg.size, d.seg.byte⟩ : Obj)).map (fun o => (o.base, o.len)) := by
      simp [dataBlock, Function.comp_def]
    have c := h.clear
    have : (Obj.mk (sp - T.frame) (T.frame + above (words T i ps)) (fun _ => 0) ::
        (List.zipWith regionBlock ps i.regions ++
          T.data.map fun d => ⟨d.seg.base, d.seg.size, d.seg.byte⟩)).map (fun o => (o.base, o.len)) =
        spans T i ps sp := by
      unfold spans words
      simp [List.map_zipWith, regionBlock, Function.comp_def]
    rw [← this, List.pairwise_map] at c
    refine apart_contents c ?_
    have := h.room
    show sp - T.frame ≤ sp ∧ sp + above _ ≤ sp - T.frame + (T.frame + above _)
    omega
  have bytes : ∀ o ∈ contents T i ps sp, o.len = 0 ∨ o.base + o.len ≤ N → (∀ j < o.len, o.start j < 256) →
      ∀ j < o.len, byteAt (first T i ps sp ra N).memory (o.base + j) = o.start j := by
    intro o m l b j hj
    rw [first_byte (by omega), value_at ap' m hj, Nat.mod_eq_of_lt (b j hj)]
  refine {
    halted := rfl, trap := rfl, pc := rfl
    size := by rw [len]; exact h.size
    fit := h.fit
    count := h.count
    even := by rw [h1]; exact h.back.2
    outside := by rw [h1]; exact h.outside
    align := by rw [h2]; exact h.stack.2
    room := by rw [h2]; exact h.room
    top := by rw [h2, len]; exact h.top
    args := ?_, nonnull := h.nonnull, regions := ?_, data := ?_, apart := ap }
  · refine args_of _ 0 fun k w e => ?_
    rw [Nat.zero_add]
    split
    · rename_i hk
      have v : (regOf (10 + k)).val = 10 + k := Nat.mod_eq_of_lt (by omega)
      rw [first_look (fun z => by rw [z] at v; simp at v; omega) (regs _)]
      unfold firstRegs
      rw [v, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
      have e : (words T i ps)[k]? = some (some w) := e
      rw [e]; rfl
    · rename_i hk
      have kl : k < (words T i ps).length := (List.getElem?_eq_some_iff.mp e).1
      rw [h2]
      refine word_of (small k w e) fun j hj => ?_
      have := bytes (argBlock (words T i ps) sp) (by simp [contents]) (Or.inr h.top) (by
        intro j _
        show (match (words T i ps)[8 + j / 4]? with
          | some (some w) => V.byte w (j % 4)
          | _ => 0) < 256
        split
        · exact Nat.mod_lt _ (by decide)
        · decide) (4 * (k - 8) + j) (by simp only [argBlock, above]; omega)
      rw [Nat.add_assoc]
      refine this.trans ?_
      have e : (words T i ps)[k]? = some (some w) := e
      simp only [argBlock]
      rw [show 8 + (4 * (k - 8) + j) / 4 = k by omega, show (4 * (k - 8) + j) % 4 = j by omega, e]
  · refine regions_of ps i.regions h.places (by rw [len]; exact h.regions) fun o m => ?_
    refine bytes o (by simp [contents, m]) ?_ ?_
    · obtain ⟨q, hq, rfl⟩ := mem_blocks m
      exact (h.regions q hq).2
    · obtain ⟨q, hq, rfl⟩ := mem_blocks m
      intro j _
      exact BitVec.isLt _
  · refine loaded_of _ fun d m => ⟨by rw [len]; exact h.data d m, ?_⟩
    exact bytes ⟨d.seg.base, d.seg.size, d.seg.byte⟩ (by
      simp only [contents, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inr (Or.inr ⟨d, m, rfl⟩)) (Or.inr (h.data d m)) fun j _ => Nat.mod_lt _ (by decide)

end

end RV2Lean.Contract
