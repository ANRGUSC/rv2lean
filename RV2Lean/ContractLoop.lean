import RV2Lean.ContractNorm

/-! Loops whose number of iterations is not known.

`count_up` is the only induction: a statement about the state after `i` iterations holds for every `i` if one iteration leads
from `i` to `i + 1` or out of the loop. That `i + 1` doesn't wrap is shown in every iteration, so a run that never ends
has no proof here.

A store at a place that is not a constant changes the start value of a block (`over`), and what a loop has stored so far is
`fill off n g f`: from `off` on, `n` bytes given by a function of the index, and `f` elsewhere. The machine and the
symbolic state are as before. -/
open Machine.RiscV
namespace RV2Lean.Contract

theorem count_up {S : Nat → Prop} (h : ∀ i, (i + 1 < 4294967296 → S (i + 1)) → S i) : S 0 := by
  have key : ∀ k i, 4294967296 - i ≤ k → S i := by
    intro k
    induction k with
    | zero => intro i hi; exact h i fun hw => by omega
    | succ k ih => intro i hi; exact h i fun hw => ih _ (by omega)
  exact key _ _ (Nat.le_refl _)

/-- `f` with the low `n` bytes of `x` from place `j` on. -/
def over (j n x : Nat) (f : Nat → Nat) (k : Nat) : Nat := if j ≤ k ∧ k < j + n then x / 256 ^ (k - j) % 256 else f k
/-- `n` bytes from `off` on are `g 0`, `g 1` and so on, the others as in `f`. -/
def fill (off n : Nat) (g f : Nat → Nat) (k : Nat) : Nat := if off ≤ k ∧ k < off + n then g (k - off) else f k
/-- The bytes of a sequence of values of `s` bytes each. -/
def gen (s : Nat) (v : Nat → Nat) (k : Nat) : Nat := v (k / s) / 256 ^ (k % s) % 256
/-- `a` for a place inside the `n` bytes from `off` on, `b` outside. -/
def V.sel (off n j a b : Nat) : Nat := if off ≤ j ∧ j < off + n then a else b

/-- The block with other start values. -/
def Obj.put (b : Obj) (f : Nat → Nat) : Obj := ⟨b.base, b.len, f⟩
def Obj.span (o : Obj) : Nat × Nat := (o.base, o.len)
/-- The same run with other blocks. -/
def Env.on (E : Env) (l : List Obj) : Env := ⟨E.code, E.back, l, E.first, E.Q⟩

theorem spans_keep (a : Obj) {as bs : List Obj} (h : as.map Obj.span = bs.map Obj.span) : (a :: as).map Obj.span = (a :: bs).map Obj.span := by
  rw [List.map_cons, List.map_cons, h]
theorem spans_put (b : Obj) (f : Nat → Nat) {as bs : List Obj} (h : as.map Obj.span = bs.map Obj.span) :
    (b.put f :: as).map Obj.span = (b :: bs).map Obj.span := by rw [List.map_cons, List.map_cons, h]; rfl

theorem spans_get {l l' : List Obj} (h : l'.map Obj.span = l.map Obj.span) {k : Nat} {o : Obj} (hk : l'[k]? = some o) :
    ∃ p, l[k]? = some p ∧ p.base = o.base ∧ p.len = o.len := by
  have e : (l'.map Obj.span)[k]? = some o.span := by rw [List.getElem?_map, hk]; rfl
  rw [h, List.getElem?_map, Option.map_eq_some_iff] at e
  obtain ⟨p, hp, q⟩ := e
  simp only [Obj.span, Prod.mk.injEq] at q
  exact ⟨p, hp, q⟩

theorem Env.Ok.on {E : Env} {l : List Obj} (ok : E.Ok) (h : l.map Obj.span = E.objs.map Obj.span) : (E.on l).Ok where
  back := ok.back
  size := ok.size
  inside o ho := by
    obtain ⟨k, hk⟩ := List.getElem?_of_mem ho
    obtain ⟨p, hp, e1, e2⟩ := spans_get h hk
    have := ok.inside p (List.mem_of_getElem? hp)
    rwa [e1, e2] at this
  apart := by
    change l.Pairwise Apart
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    obtain ⟨p, hp, e1, e2⟩ := spans_get h (List.getElem?_eq_getElem hi)
    obtain ⟨q, hq, f1, f2⟩ := spans_get h (List.getElem?_eq_getElem hj)
    obtain ⟨pi, pe⟩ := List.getElem?_eq_some_iff.mp hp
    obtain ⟨qi, qe⟩ := List.getElem?_eq_some_iff.mp hq
    have := List.pairwise_iff_getElem.mp ok.apart i j pi qi lt
    rw [pe, qe] at this
    unfold Apart at this ⊢
    rwa [e1, e2, f1, f2] at this

/-- A goal may be shown with the path condition at hand. -/
theorem Goal.under {E : Env} {P : Prop} {σ : Sym} (h : P → Goal E P σ) : Goal E P σ := fun p => h p p

/-! ### Blocks that agree -/

/-- The same places and the same bytes. -/
def Alike : List Obj → List Obj → Prop
  | [], [] => True
  | a :: as, b :: bs => (a.base = b.base ∧ a.len = b.len ∧ ∀ j, a.start j % 256 = b.start j % 256) ∧ Alike as bs
  | _, _ => False

theorem alike_put {b : Obj} {f g : Nat → Nat} (h : ∀ j, f j % 256 = g j % 256) :
    (b.put f).base = (b.put g).base ∧ (b.put f).len = (b.put g).len ∧ ∀ j, (b.put f).start j % 256 = (b.put g).start j % 256 := ⟨rfl, rfl, h⟩
theorem alike_same (b : Obj) : b.base = b.base ∧ b.len = b.len ∧ ∀ j, b.start j % 256 = b.start j % 256 := ⟨rfl, rfl, fun _ => rfl⟩

theorem alike_keep (a : Obj) {as bs : List Obj} (t : Alike as bs) : Alike (a :: as) (a :: bs) := ⟨alike_same a, t⟩
theorem alike_new {b : Obj} {f g : Nat → Nat} {as bs : List Obj} (h : ∀ j, f j % 256 = g j % 256) (t : Alike as bs) :
    Alike (b.put f :: as) (b.put g :: bs) := ⟨alike_put h, t⟩

theorem Alike.get : ∀ {l l' : List Obj}, Alike l l' → l.length = l'.length ∧ ∀ (k : Nat) (o : Obj), l'[k]? = some o →
    ∃ p, l[k]? = some p ∧ p.base = o.base ∧ p.len = o.len ∧ ∀ j, p.start j % 256 = o.start j % 256
  | [], [], _ => ⟨rfl, fun k o h => by simp at h⟩
  | a :: as, b :: bs, h => by
    obtain ⟨n, q⟩ := Alike.get h.2
    refine ⟨by simp [n], fun k o hk => ?_⟩
    cases k with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; exact ⟨a, rfl, h.1⟩
    | succ k => exact q k o (by simpa using hk)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem Alike.symm : ∀ {l l' : List Obj}, Alike l l' → Alike l' l
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨⟨h.1.1.symm, h.1.2.1.symm, fun j => (h.1.2.2 j).symm⟩, h.2.symm⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem cell_mod {t : Tr} {f g : Nat → Nat} {j : Nat} (h : f j % 256 = g j % 256) : cell t f j % 256 = cell t g j % 256 := by
  unfold cell; cases t.get j with
  | none => exact h
  | some _ => rfl

theorem Goal.rebase {E : Env} {P : Prop} {l l' : List Obj} {σ : Sym} (h : P → Alike l l') (k : Goal (E.on l') P σ) :
    Goal (E.on l) P σ := by
  intro p s r
  obtain ⟨n, q⟩ := (h p).get
  obtain ⟨_, q'⟩ := (h p).symm.get
  refine k p s ⟨r.halted, r.trap, r.pc, r.regs, r.size, r.count.trans n, ?_, ?_⟩
  · intro i o ho j hj
    obtain ⟨b, hb, e1, e2, e3⟩ := q i o ho
    rw [← e1]
    exact (r.cells i b hb j (by omega)).trans (cell_mod (e3 j))
  · intro a ha
    refine r.frame a fun o ho => ?_
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ho
    obtain ⟨b, hb, e1, e2, _⟩ := q' i o hi
    have := ha b (List.mem_of_getElem? hb)
    rwa [e1, e2] at this

/-! ### Places without a value of their own -/

/-- Every key satisfies `f`. -/
noncomputable def Tr.every (t : Tr) : (Nat → Bool) → Bool :=
  Tr.rec (fun _ => true) (fun _ v _ il ir f =>
    (Option.rec true (fun _ => f 0) v) && (il (fun k => f (2 * k + 1)) && ir (fun k => f (2 * k + 2)))) t

theorem Tr.every_get (t : Tr) : ∀ (f : Nat → Bool) (k : Nat), t.every f = true → f k = false → t.get k = none := by
  induction t with
  | nil => intro _ _ _ _; rfl
  | node l v r il ir =>
    intro f k h n
    change ((Option.rec true (fun _ => f 0) v : Bool) && (l.every (fun k => f (2 * k + 1)) && r.every (fun k => f (2 * k + 2)))) = true at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨hv, hl, hr⟩ := h
    rw [Tr.get_node]
    by_cases k0 : k = 0
    · subst k0
      rw [Nat.beq_refl, Bool.cond_true]
      cases v with
      | none => rfl
      | some x => rw [show f 0 = true from hv] at n; cases n
    · rw [show Nat.beq k 0 = false from Bool.eq_false_iff.mpr (fun c => k0 (Nat.eq_of_beq_eq_true c)), Bool.cond_false]
      cases c : Nat.beq (k % 2) 1
      · rw [Bool.cond_false]
        have : k % 2 ≠ 1 := fun e => by rw [e] at c; cases c
        exact ir _ _ hr (by rw [show 2 * (k / 2 - 1) + 2 = k by omega]; exact n)
      · rw [Bool.cond_true]
        have := Nat.eq_of_beq_eq_true c
        exact il _ _ hl (by rw [show 2 * (k / 2) + 1 = k by omega]; exact n)

/-- No value is recorded for a place from `lo` on and below `hi`. -/
noncomputable def Tr.free (t : Tr) (lo hi : Nat) : Bool := t.every fun k => Nat.ble (k + 1) lo || Nat.ble hi k

theorem Tr.free_get {t : Tr} {lo hi k : Nat} (h : t.free lo hi = true) (h1 : lo ≤ k) (h2 : k < hi) : t.get k = none := by
  refine Tr.every_get t _ k h ?_
  rw [Bool.or_eq_false_iff]
  exact ⟨Bool.eq_false_iff.mpr fun c => by have := Nat.le_of_ble_eq_true c; omega,
    Bool.eq_false_iff.mpr fun c => by have := Nat.le_of_ble_eq_true c; omega⟩

theorem cell_free {t : Tr} {f : Nat → Nat} {lo hi k v : Nat} (h : t.free lo hi = true) (h1 : lo ≤ k ∧ k + 1 ≤ hi) (hv : f k = v) : cell t f k = v := by
  unfold cell; rw [Tr.free_get h h1.1 h1.2]; exact hv

theorem word_1 {f : Nat → Nat} {j a : Nat} (h : f j = a) : word 1 f j = V.cat a 0 0 0 := by rw [word_one, h]
theorem word_2 {f : Nat → Nat} {j a b : Nat} (h : f j = a) (h1 : f (j + 1) = b) : word 2 f j = V.cat a b 0 0 := by rw [word_two, h, h1]
theorem word_4 {f : Nat → Nat} {j a b c d : Nat} (h : f j = a) (h1 : f (j + 1) = b) (h2 : f (j + 2) = c) (h3 : f (j + 3) = d) :
    word 4 f j = V.cat a b c d := by rw [word_four, h, h1, h2, h3]

/-- `Goal.load` where the value is known under the path condition. -/
theorem Goal.loadAt {E : Env} {P : Prop} {pc : Nat} {R : Tr} {M : List Tr} (ok : E.Ok)
    {w : Nat} {i : Instr} {rd a n u v : Nat} {ext : Nat → Nat} (o : Nat) {b : Obj} (j : Nat)
    (hf : fetch E.code pc = some (w, i)) (hl : load? (reg R) i = some (rd, a, n, ext))
    (ho : E.objs[o]? = some b) (ha : P → a = b.base + j) (hb : P → j + n ≤ b.len)
    (hc : P → word n (cell (nth M o) b.start) j = u) (hv : P → ext u = v)
    (k : Goal E P ⟨V.add pc w, setReg R rd v, M⟩) : Goal E P ⟨pc, R, M⟩ :=
  Goal.under fun p => Goal.load ok o j hf hl ho ha hb (hc p) hv k

/-- A store at a place `j` that need not be a constant. No value is recorded there. -/
theorem Goal.storeAt {E : Env} {l : List Obj} {P : Prop} {pc : Nat} {R : Tr} {M : List Tr} (ok : (E.on l).Ok)
    {w : Nat} {i : Instr} {a n x : Nat} (o : Nat) {b : Obj} (j lo hi : Nat)
    (hf : fetch E.code pc = some (w, i)) (hs : store? (reg R) i = some (a, n, x))
    (ho : l[o]? = some b) (ha : P → a = b.base + j) (hb : P → j + n ≤ b.len)
    (free : (nth M o).free lo hi = true) (hj : P → lo ≤ j ∧ j + n ≤ hi)
    (k : Goal (E.on (l.set o (b.put (over j n x b.start)))) P ⟨V.add pc w, R, M⟩) : Goal (E.on l) P ⟨pc, R, M⟩ := by
  intro p s r
  have hn := store_width hs
  have mem : b ∈ l := List.mem_of_getElem? ho
  have ins := ok.inside b mem
  have le := hb p
  have ap := ha p
  have gap := hj p
  have nm : (next s).memory = s.memory := rfl
  have size : s.memory.length = E.first.memory.length := r.size
  have ins : b.len = 0 ∨ b.base + b.len ≤ E.first.memory.length := ins
  have fit : a + n ≤ (next s).memory.length := by rw [nm, size]; omega
  obtain ⟨m, e, ml, mb⟩ := store_word (x := x) fit (by rw [nm, size]; exact ok.size)
  rw [nm] at ml mb
  obtain ⟨ev, x'⟩ := store_exec r.trap (fetch_width hf) r.regs hs e
  have hp : s.pc = pc := r.pc
  have oi : o < l.length := (List.getElem?_eq_some_iff.mp ho).1
  suffices rep : Rep (E.on (l.set o (b.put (over j n x b.start)))) ⟨V.add pc w, R, M⟩ {s with pc := V.add s.pc w, memory := m, events := ev} by
    obtain ⟨t, run, q⟩ := k p _ rep
    refine ⟨t, .step (by simp [r.halted, r.trap]) (by rw [hp]; exact ok.back _ _ _ hf) ?_ run, q⟩
    change tick E.code s = _
    unfold tick; rw [hp, hf]; rw [hp] at x'; exact x'
  refine ⟨r.halted, r.trap, by rw [hp], r.regs, ml.trans size, ?_, ?_, ?_⟩
  · change M.length = (l.set o _).length; rw [List.length_set]; exact r.count
  · intro i' o' h' j' hj'
    simp only
    change (l.set o _)[i']? = some o' at h'
    rw [mb]
    by_cases c : o = i'
    · subst c
      rw [List.getElem?_set_self oi] at h'; cases h'
      have hj' : j' < b.len := hj'
      change _ = cell (nth M o) (over j n x b.start) j' % 256
      change (if a ≤ b.base + j' ∧ b.base + j' < a + n then x / 256 ^ (b.base + j' - a) % 256 else byteAt s.memory (b.base + j')) = _
      by_cases q : j ≤ j' ∧ j' < j + n
      · rw [ite_eq_left (by omega), cell_free free (by omega) rfl]
        unfold over; rw [ite_eq_left q, show b.base + j' - a = j' - j by omega, Nat.mod_mod]
      · rw [ite_eq_right (by omega), r.cells o b ho j' hj']
        exact cell_mod (by unfold over; rw [ite_eq_right q])
    · rw [List.getElem?_set_ne c] at h'
      have sep : Apart b o' ∨ Apart o' b := by
        obtain ⟨oi', e'⟩ := List.getElem?_eq_some_iff.mp h'
        obtain ⟨_, e0⟩ := List.getElem?_eq_some_iff.mp ho
        have pw := List.pairwise_iff_getElem.mp ok.apart
        rcases Nat.lt_or_gt_of_ne c with lt | gt
        · left; rw [← e', ← e0]; exact pw o i' oi oi' lt
        · right; rw [← e', ← e0]; exact pw i' o oi' oi gt
      unfold Apart at sep
      rw [ite_eq_right (by omega)]
      exact r.cells i' o' h' j' hj'
  · intro q hq
    simp only
    have span : ((l.set o (b.put (over j n x b.start))).map Obj.span) = l.map Obj.span := by
      rw [List.map_set]
      apply List.ext_getElem?
      intro k
      by_cases c : o = k
      · subst c; rw [List.getElem?_set_self (by simpa using oi), List.getElem?_map, ho]; rfl
      · rw [List.getElem?_set_ne c]
    have hq' : ∀ y ∈ l, ¬ (y.base ≤ q ∧ q < y.base + y.len) := by
      intro y hy
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hy
      obtain ⟨z, hz, e1, e2⟩ := spans_get span.symm hk
      have := hq z (List.mem_of_getElem? hz)
      rwa [e1, e2] at this
    rw [mb, ite_eq_right (by have := hq' b mem; omega)]
    exact r.frame q hq'

/-- The same for a block `b.put f`, so that the new block is stated with `b`, and nothing has to compare the old bytes with the new ones. -/
theorem Goal.storeOn {E : Env} {l : List Obj} {P : Prop} {pc : Nat} {R : Tr} {M : List Tr} (ok : (E.on l).Ok)
    {w : Nat} {i : Instr} {a n x : Nat} (o : Nat) {b : Obj} {f : Nat → Nat} (j lo hi : Nat)
    (hf : fetch E.code pc = some (w, i)) (hs : store? (reg R) i = some (a, n, x))
    (ho : l[o]? = some (b.put f)) (ha : P → a = b.base + j) (hb : P → j + n ≤ b.len)
    (free : (nth M o).free lo hi = true) (hj : P → lo ≤ j ∧ j + n ≤ hi)
    (k : Goal (E.on (l.set o (b.put (over j n x f)))) P ⟨V.add pc w, R, M⟩) : Goal (E.on l) P ⟨pc, R, M⟩ :=
  Goal.storeAt ok o j lo hi hf hs ho ha hb free hj k

/-! ### Bytes of filled blocks -/

theorem over_in {j n x k q v : Nat} {f : Nat → Nat} (h : k = j + q) (hq : q < n) (hv : V.byte x q = v) : over j n x f k = v := by
  subst h; unfold over; rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]; exact hv
theorem over_out {j n x k v : Nat} {f : Nat → Nat} (h : k < j ∨ j + n ≤ k) (hv : f k = v) : over j n x f k = v := by
  unfold over; rw [ite_eq_right (by omega)]; exact hv
theorem fill_in {off n k q v : Nat} {g f : Nat → Nat} (h : off ≤ k ∧ k < off + n) (hq : k - off = q) (hv : g q = v) : fill off n g f k = v := by
  unfold fill; rw [ite_eq_left h, hq]; exact hv
theorem fill_out {off n k v : Nat} {g f : Nat → Nat} (h : k < off ∨ off + n ≤ k) (hv : f k = v) : fill off n g f k = v := by
  unfold fill; rw [ite_eq_right (by omega)]; exact hv
theorem fill_sel {off n k q a b : Nat} {g f : Nat → Nat} (hq : k - off = q) (ha : g q = a) (hb : f k = b) : fill off n g f k = V.sel off n k a b := by
  unfold fill V.sel; rw [hq, ha, hb]
theorem sel_or (off n j a b : Nat) : ((off ≤ j ∧ j < off + n) ∧ V.sel off n j a b = a) ∨ (¬ (off ≤ j ∧ j < off + n) ∧ V.sel off n j a b = b) := by
  unfold V.sel; split
  · exact .inl ⟨by assumption, rfl⟩
  · exact .inr ⟨by assumption, rfl⟩
theorem over_sel1 {j x k a b : Nat} {f : Nat → Nat} (ha : V.byte x 0 = a) (hb : f k = b) : over j 1 x f k = V.sel j 1 k a b := by
  subst ha hb; unfold over V.sel V.byte
  split
  · rw [show k - j = 0 by omega]
  · rfl
/-- The same, where the value from before the store is asked for only outside of it. -/
theorem over_sel1_else {j x k a b : Nat} {f : Nat → Nat} (ha : V.byte x 0 = a) (hb : (k < j ∨ j + 1 ≤ k) → f k = b) :
    over j 1 x f k = V.sel j 1 k a b := by
  subst ha; unfold over V.sel V.byte
  split
  · rw [show k - j = 0 by omega]
  · exact hb (by omega)
theorem over_sel2 {j x k a0 a1 b : Nat} {f : Nat → Nat} (h0 : V.byte x 0 = a0) (h1 : V.byte x 1 = a1) (hb : f k = b) :
    over j 2 x f k = V.sel j 1 k a0 (V.sel (j + 1) 1 k a1 b) := by
  subst h0 h1 hb; unfold over V.sel V.byte
  rcases (by omega : k = j ∨ k = j + 1 ∨ (k < j ∨ j + 2 ≤ k)) with c | c | c
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), show k - j = 0 by omega]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show k - j = 1 by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem over_sel4 {j x k a0 a1 a2 a3 b : Nat} {f : Nat → Nat} (h0 : V.byte x 0 = a0) (h1 : V.byte x 1 = a1) (h2 : V.byte x 2 = a2) (h3 : V.byte x 3 = a3)
    (hb : f k = b) : over j 4 x f k = V.sel j 1 k a0 (V.sel (j + 1) 1 k a1 (V.sel (j + 2) 1 k a2 (V.sel (j + 3) 1 k a3 b))) := by
  subst h0 h1 h2 h3 hb; unfold over V.sel V.byte
  rcases (by omega : k = j ∨ k = j + 1 ∨ k = j + 2 ∨ k = j + 3 ∨ (k < j ∨ j + 4 ≤ k)) with c | c | c | c | c
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), show k - j = 0 by omega]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show k - j = 1 by omega]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show k - j = 2 by omega]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show k - j = 3 by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem lt_sel {off n j a b m : Nat} (ha : a < m) (hb : b < m) : V.sel off n j a b < m := by unfold V.sel; split <;> assumption
theorem gen_at {s k q r v : Nat} {f : Nat → Nat} (h : k = s * q + r) (hr : r < s) (hv : V.byte (f q) r = v) : gen s f k = v := by
  have h1 : k / s = q := by rw [h, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
  have h2 : k % s = r := by rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  unfold gen; rw [h1, h2]; exact hv

/-- The store of iteration `i` makes the filled part longer by one value. -/
theorem fill_store {off o i x : Nat} {v f : Nat → Nat} (ho : o = off + i) (hv : x = v i) (j : Nat) :
    over o 1 x (fill off i v f) j % 256 = fill off (i + 1) v f j % 256 := by
  subst ho hv
  unfold over fill
  by_cases h1 : off + i ≤ j ∧ j < off + i + 1
  · rw [ite_eq_left h1, ite_eq_left (by omega), show j - (off + i) = 0 by omega, show j - off = i by omega]; simp
  · rw [ite_eq_right h1]
    by_cases h2 : off ≤ j ∧ j < off + i
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]
theorem fill_store_gen {off s o i x : Nat} {v f : Nat → Nat} (ho : o = off + s * i) (hv : x = v i) (j : Nat) :
    over o s x (fill off (s * i) (gen s v) f) j % 256 = fill off (s * (i + 1)) (gen s v) f j % 256 := by
  subst ho hv
  unfold over fill
  rw [Nat.mul_add, Nat.mul_one]
  by_cases h1 : off + s * i ≤ j ∧ j < off + s * i + s
  · rw [ite_eq_left h1, ite_eq_left (by omega), gen_at (q := i) (r := j - (off + s * i)) (by omega) (by omega) rfl]
    rfl
  · rw [ite_eq_right h1]
    by_cases h2 : off ≤ j ∧ j < off + s * i
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]
theorem fill_none {off n : Nat} {g f : Nat → Nat} (h : n = 0) (j : Nat) : f j % 256 = fill off n g f j % 256 := by
  subst h; unfold fill; rw [ite_eq_right (by omega)]

/-! ### First occurrences: what a byte says about where the first 0 is -/

theorem idx_ne {l : List (BitVec 8)} {j : Nat} (h : ¬ (l.getD j 0#8).toNat = 0) : l.length ≤ l.idxOf 0#8 ∨ ¬ j = l.idxOf 0#8 := by
  by_cases hl : l.idxOf 0#8 < l.length
  · refine .inr fun e => h ?_
    subst e
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, List.getElem_idxOf hl]; rfl
  · exact .inl (by omega)
theorem idx_le {l : List (BitVec 8)} {j : Nat} (h : (l.getD j 0#8).toNat = 0) : l.length ≤ j ∨ l.idxOf 0#8 ≤ j := by
  by_cases hj : j < l.length
  · refine .inr (Nat.le_of_not_lt fun hlt => ?_)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h
    have := List.not_of_lt_findIdx (p := (· == 0#8)) (xs := l) (i := j) (by simpa [List.idxOf] using hlt)
    simp only [Option.getD_some] at h
    have e : l[j] = 0#8 := BitVec.eq_of_toNat_eq h
    simp [e] at this
  · exact .inl (by omega)

theorem idx_at {l : List (BitVec 8)} {j : Nat} (h : j = l.idxOf 0#8) (hj : j < l.length) : l[j]?.getD 0#8 = 0#8 := by
  subst h; rw [List.getElem?_eq_getElem hj, List.getElem_idxOf hj]; rfl

/-! ### The end of a run over changed blocks -/

def startOf (l : List Obj) (k : Nat) : Nat → Nat := match l[k]? with
  | some o => o.start
  | none => fun _ => 0

/-- The bytes of a region of length `n` given by a function. -/
def mout (n : Nat) (f : Nat → Nat) : List (BitVec 8) := (List.range n).map fun j => BitVec.ofNat 8 (f j)
@[simp] theorem mout_length (n : Nat) (f : Nat → Nat) : (mout n f).length = n := by simp [mout]
theorem mout_get {n : Nat} {f : Nat → Nat} (j : Nat) (h : j < n) : (mout n f)[j]? = some (BitVec.ofNat 8 (f j)) := by simp [mout, h]
theorem mout_ext {n : Nat} {f : Nat → Nat} {l : List (BitVec 8)} (h : n = l.length)
    (e : ∀ j, j < n → BitVec.ofNat 8 (f j) = l[j]?.getD 0) : mout n f = l := by
  apply List.ext_getElem (by simpa using h)
  intro j h1 h2
  have := e j (by simpa using h1)
  rw [List.getElem?_eq_getElem h2] at this
  simpa [mout] using this

/-- Region `k` and those after it at the end of a run. -/
noncomputable def lastOn (l : List Obj) (M : List Tr) : Nat → List (List (BitVec 8)) → List (List (BitVec 8))
  | _, [] => []
  | k, r :: rs => mout r.length (cell (nth M k) (startOf l k)) :: lastOn l M (k + 1) rs

theorem lastOn_old {l : List Obj} {M : List Tr} {k : Nat} {r x : List (BitVec 8)} {rs xs : List (List (BitVec 8))}
    (hs : startOf l k = fun j => (r.getD j 0).toNat) (h1 : last M k [r] = [x]) (h : lastOn l M (k + 1) rs = xs) :
    lastOn l M k (r :: rs) = x :: xs := by
  unfold lastOn; rw [h, hs]
  unfold last at h1
  injection h1 with h1
  exact congrArg (· :: xs) h1
theorem lastOn_fill {l : List Obj} {M : List Tr} {k : Nat} {r : List (BitVec 8)} {f : Nat → Nat} {rs xs : List (List (BitVec 8))}
    (hs : startOf l k = f) (hn : nth M k = .nil) (h : lastOn l M (k + 1) rs = xs) :
    lastOn l M k (r :: rs) = mout r.length f :: xs := by
  unfold lastOn; rw [h, hs, hn]; rfl

/-- `f` with recorded values at some places. -/
def dress : List (Nat × Nat) → (Nat → Nat) → Nat → Nat
  | [], f, j => f j
  | (k, v) :: ks, f, j => if j = k then v else dress ks f j
def Keeps (t : Tr) : List (Nat × Nat) → Prop
  | [] => True
  | p :: ks => t.get p.1 = some p.2 ∧ Keeps t ks

theorem keeps_cons {t : Tr} {k v : Nat} {ks : List (Nat × Nat)} (h : t.get k = some v) (r : Keeps t ks) : Keeps t ((k, v) :: ks) := ⟨h, r⟩

theorem cell_dress {t : Tr} {f : Nat → Nat} {all : List (Nat × Nat)} (h : (t.every fun k => all.any fun p => Nat.beq p.1 k) = true)
    (hk : Keeps t all) : cell t f = dress all f := by
  funext j
  have key : ∀ ks : List (Nat × Nat), Keeps t ks → (∃ v, t.get j = some v ∧ dress ks f j = v) ∨ (dress ks f j = f j ∧ ks.any (fun p => Nat.beq p.1 j) = false) := by
    intro ks
    induction ks with
    | nil => intro _; exact .inr ⟨rfl, rfl⟩
    | cons p ks ih =>
      intro hk
      obtain ⟨k, v⟩ := p
      by_cases e : j = k
      · subst e; exact .inl ⟨v, hk.1, by simp [dress]⟩
      · have d : dress ((k, v) :: ks) f j = dress ks f j := by simp [dress, e]
        rcases ih hk.2 with ⟨w, h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨w, h1, by rw [d, h2]⟩
        · refine .inr ⟨by rw [d, h1], ?_⟩
          rw [List.any_cons, h2, Bool.or_false]
          exact Bool.eq_false_iff.mpr fun c => e (Nat.eq_of_beq_eq_true c).symm
  rcases key all hk with ⟨v, h1, h2⟩ | ⟨h1, h2⟩
  · unfold cell; rw [h1, h2]
  · rw [h1]; unfold cell; rw [Tr.every_get t _ j h h2]

theorem lastOn_dress {l : List Obj} {M : List Tr} {k : Nat} {r : List (BitVec 8)} {f g : Nat → Nat} {rs xs : List (List (BitVec 8))}
    {ks : List (Nat × Nat)} (hs : startOf l k = f) (h1 : ((nth M k).every fun k => ks.any fun p => Nat.beq p.1 k) = true) (h2 : Keeps (nth M k) ks)
    (hg : dress ks f = g) (h : lastOn l M (k + 1) rs = xs) : lastOn l M k (r :: rs) = mout r.length g :: xs := by
  unfold lastOn; rw [h, hs, cell_dress h1 h2, hg]

/-- Data blocks that were not declared as written are as at the call. -/
def CleanOn (l : List Obj) (M : List Tr) (s : State) : Nat → List Data → Prop
  | _, [] => True
  | k, d :: ds => (d.written = true ∨ (nth M k = .nil ∧ l[k]? = some (dataBlock s d))) ∧ CleanOn l M s (k + 1) ds

theorem clean_yes {l : List Obj} {M : List Tr} {s : State} {k : Nat} {d : Data} {ds : List Data} (h : d.written = true)
    (t : CleanOn l M s (k + 1) ds) : CleanOn l M s k (d :: ds) := ⟨.inl h, t⟩
theorem clean_no {l : List Obj} {M : List Tr} {s : State} {k : Nat} {d : Data} {ds : List Data} (h1 : nth M k = .nil)
    (h2 : l[k]? = some (dataBlock s d)) (t : CleanOn l M s (k + 1) ds) : CleanOn l M s k (d :: ds) := ⟨.inr ⟨h1, h2⟩, t⟩

theorem CleanOn.get {l : List Obj} {M : List Tr} {s : State} : ∀ (ds : List Data) (k j : Nat) (d : Data), CleanOn l M s k ds →
    ds[j]? = some d → d.written = true ∨ (nth M (k + j) = .nil ∧ l[k + j]? = some (dataBlock s d)) := by
  intro ds
  induction ds with
  | nil => intro k j d _ h; simp at h
  | cons x ds ih =>
    intro k j d c h
    cases j with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact c.1
    | succ j => have := ih (k + 1) j d c.2 (by simpa using h); rwa [show k + 1 + j = k + (j + 1) by omega] at this

theorem after_lastOn {E : Env} {l : List Obj} {σ : Sym} {t : State} (r : Rep (E.on l) σ t) :
    ∀ (ps : List Nat) (rs : List (List (BitVec 8))) (k : Nat), ps.length = rs.length →
    (∀ j o, (List.zipWith regionBlock ps rs)[j]? = some o → ∃ p, l[k + j]? = some p ∧ p.base = o.base ∧ p.len = o.len) →
    after t.memory ps rs = lastOn l σ.mem k rs := by
  intro ps
  induction ps with
  | nil => intro rs k n _; cases rs with
    | nil => rfl
    | cons => simp at n
  | cons p ps ih =>
    intro rs k n h
    cases rs with
    | nil => simp at n
    | cons q rs =>
      unfold after lastOn
      rw [List.zipWith_cons_cons]
      congr 1
      · unfold mout
        apply List.map_congr_left
        intro j hj
        obtain ⟨b, hb, e1, e2⟩ := h 0 _ rfl
        have := r.cells k b hb j (by rw [e2]; exact List.mem_range.mp hj)
        rw [e1] at this
        change byteAt t.memory (p + j) = _ at this
        rw [this, show startOf l k = b.start by unfold startOf; rw [show l[k]? = some b from hb]]
        apply BitVec.eq_of_toNat_eq
        simp
      · exact ih rs (k + 1) (by simpa using n) (fun j o hj => by
          have := h (j + 1) o (by simpa using hj)
          rwa [show k + 1 + j = k + (j + 1) by omega])

/-- `finish` for a run over blocks with other start values. -/
theorem finishOn {T c i ps s} {P : Prop} {R : Tr} {M : List Tr} {a b : Nat} {rs : List (List (BitVec 8))} {l : List Obj}
    (e : Entry T i ps s) (ha : reg R 10 = a) (hb : reg R 11 = b) (hl : P → lastOn l M 1 i.regions = rs)
    (keep : P → ∀ r ∈ saved, reg R r.val = look s r)
    (span : l.map Obj.span = (blocks T i ps s).map Obj.span)
    (clean : CleanOn l M s (1 + i.regions.length) T.data)
    (post : P → c.post i ⟨result T.face.returns a b, rs⟩ = true) :
    Goal ((env T c i ps s).on l) P ⟨look s 1, R, M⟩ := by
  refine Goal.done (E := (env T c i ps s).on l) fun p t r => ?_
  have len := regions_length e.regions
  have zl : (List.zipWith regionBlock ps i.regions).length = i.regions.length := by simp [len]
  refine ⟨?_, fun q hq => (r.regs q).trans (keep p q hq), r.size, fun x hx => ?_⟩
  · have r0 : look t 10 = a := (r.regs 10).trans ha
    have r1 : look t 11 = b := (r.regs 11).trans hb
    have af := after_lastOn r ps i.regions 1 len (fun j o hj => by
      refine spans_get span.symm ?_
      unfold blocks
      simp only
      rw [show 1 + j = j + 1 from Nat.add_comm _ _, List.getElem?_cons_succ, List.getElem?_append, ite_eq_left]
      · exact hj
      · exact (List.getElem?_eq_some_iff.mp hj).1)
    rw [r0, r1, af]
    change c.post i ⟨_, lastOn l M 1 i.regions⟩ = true
    rw [hl p]
    exact post p
  · by_cases q : ∃ o ∈ blocks T i ps s, o.base ≤ x ∧ x < o.base + o.len
    · obtain ⟨o, ho, inside⟩ := q
      unfold blocks at ho
      unfold changeable at hx
      simp only [List.mem_cons, List.mem_append] at ho hx
      rcases ho with rfl | ho | ho
      · exact absurd inside (hx _ (.inl rfl))
      · exact absurd inside (hx _ (.inr (.inl ho)))
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ho
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hd
        rcases clean.get _ _ _ _ hj with w | ⟨w, w'⟩
        · exact absurd inside (hx _ (.inr (.inr (List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, w⟩, rfl⟩))))
        · have now := r.cells _ _ w' (x - (dataBlock s d).base) (by omega)
          simp only at now
          rw [w] at now
          have old := data_cells e.data _ (List.mem_map_of_mem hd) (x - (dataBlock s d).base) (by omega)
          rw [show (dataBlock s d).base + (x - (dataBlock s d).base) = x by omega] at now old
          exact now.trans old.symm
    · refine r.frame x (fun o ho c => ?_)
      obtain ⟨k, hk⟩ := List.getElem?_of_mem ho
      obtain ⟨z, hz, e1, e2⟩ := spans_get span hk
      exact q ⟨z, List.mem_of_getElem? hz, by omega⟩

end RV2Lean.Contract
