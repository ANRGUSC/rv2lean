import RV2Lean.Return

/-! The stricter theorem for finished certificates.

    `Correct` and `Total` let the caller's address be 0. The theorems here take
    such a result about the original bytes and conclude `EveryCaller`. They add
    one premise that Lean evaluates, `keeps`. It holds when the run ends in a
    jump to the address that the caller left in ra. A leaf that never touches ra
    needs no such premise. The generated proof itself is not repeated. -/
open Machine.RiscV
namespace RV2Lean.Return
noncomputable section

/-! ### What the original bytes execute at each address -/

def dense : Nat → List Cell → List Entry
  | _, [] => []
  | pc, b::bs =>
    match decode (word b) with
    | some op => (pc,4,op) :: force (pc+4) fun q => dense q bs
    | none => force (pc+4) fun q => dense q bs

theorem dense_mem (pc q w : Nat) (op : Instr) (bs : List Cell) :
    (q,w,op) ∈ dense pc bs ↔ w = 4 ∧ ∃ i b, q = pc+4*i ∧ bs[i]? = some b ∧ decode (word b) = some op := by
  induction bs generalizing pc with
  | nil => simp [dense]
  | cons b bs ih =>
    have tail : (w = 4 ∧ ∃ i b, q = pc+4+4*i ∧ bs[i]? = some b ∧ decode (word b) = some op) →
        w = 4 ∧ ∃ i c, q = pc+4*i ∧ (b::bs)[i]? = some c ∧ decode (word c) = some op := by
      rintro ⟨hw,i,c,e,hc,hd⟩
      exact ⟨hw,i+1,c,by omega,by simpa using hc,hd⟩
    simp only [dense,force_eq]
    constructor
    · intro h
      split at h
      next x hx =>
        rcases List.mem_cons.mp h with e | h
        · cases e
          exact ⟨rfl,0,b,by omega,rfl,hx⟩
        · exact tail ((ih _).mp h)
      next => exact tail ((ih _).mp h)
    · rintro ⟨hw,i,c,e,hc,hd⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hc
        subst c
        rw [hd]
        simp only
        rw [show q = pc by omega, hw]
        exact List.mem_cons_self ..
      | succ i =>
        have m := (ih (pc+4)).mpr ⟨hw,i,c,by omega,by simpa using hc,hd⟩
        split
        · exact List.mem_cons_of_mem _ m
        · exact m

def im : Isa := ⟨false⟩
def imc : Isa := ⟨true⟩

/-- Entries that the machine can fetch. -/
def fetchable (al : Nat) (es : List Entry) : List Entry :=
  es.filter fun e => decide (e.1 < modulus ∧ e.1 % al = 0)

def listing (rom : Image) : List Entry := fetchable 4 (dense rom.base rom.text)

theorem listed (rom : Image) (base : rom.base % 4 = 0) : Listed (machine rom) im (listing rom) where
  reads := by
    intro s w op h
    obtain ⟨h,ok⟩ := List.mem_filter.mp h
    have ok := of_decide_eq_true ok
    obtain ⟨rfl,i,b,e,hb,hd⟩ := (dense_mem _ _ _ _ _).mp h
    refine ⟨Or.inl rfl,?_⟩
    simp only at ok e
    have hi : index rom.base s.pc = some i := by
      unfold index
      rw [ite_eq_left ⟨by omega,ok.1,ok.2⟩, show (s.pc-rom.base)/4 = i by omega]
    simp [machine,hi,hb,hd,Isa.step,im]
  covers := by
    intro s u h
    cases hi : index rom.base s.pc with
    | none => simp [machine,hi] at h
    | some i =>
      cases hb : rom.text[i]? with
      | none => simp [machine,hi,hb] at h
      | some b =>
        cases hd : decode (word b) with
        | none => simp [machine,hi,hb,hd] at h
        | some op =>
          unfold index at hi
          split at hi
          next g =>
            cases hi
            refine ⟨4,op,List.mem_filter.mpr ⟨(dense_mem _ _ _ _ _).mpr ⟨rfl,_,b,?_,hb,hd⟩,?_⟩⟩
            · omega
            · exact decide_eq_true ⟨g.2.1,g.2.2⟩
          · contradiction

def scattered : List Nat → List Cell → List Entry
  | pc::pcs, b::bs =>
    match decode (word b) with
    | some op => (pc,4,op) :: scattered pcs bs
    | none => scattered pcs bs
  | _, _ => []

theorem scattered_mem (pcs : List Nat) (bs : List Cell) (q w : Nat) (op : Instr) :
    (q,w,op) ∈ scattered pcs bs ↔
      w = 4 ∧ ∃ (i : Nat) (b : Cell), pcs[i]? = some q ∧ bs[i]? = some b ∧ decode (word b) = some op := by
  induction pcs generalizing bs with
  | nil => simp [scattered]
  | cons pc pcs ih =>
    cases bs with
    | nil => simp [scattered]
    | cons b bs =>
      have shift : (w = 4 ∧ ∃ (i : Nat) (b : Cell), pcs[i]? = some q ∧ bs[i]? = some b ∧ decode (word b) = some op) →
          w = 4 ∧ ∃ (i : Nat) (c : Cell), (pc::pcs)[i]? = some q ∧ (b::bs)[i]? = some c ∧ decode (word c) = some op := by
        rintro ⟨hw,i,c,e,hc,hd⟩
        exact ⟨hw,i+1,c,by simpa using e,by simpa using hc,hd⟩
      simp only [scattered]
      constructor
      · intro h
        split at h
        next x hx =>
          rcases List.mem_cons.mp h with e | h
          · cases e
            exact ⟨rfl,0,b,rfl,rfl,hx⟩
          · exact shift ((ih _).mp h)
        next => exact shift ((ih _).mp h)
      · rintro ⟨hw,i,c,e,hc,hd⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero,Option.some.injEq] at hc e
          subst c; subst q; subst w
          rw [hd]
          exact List.mem_cons_self ..
        | succ i =>
          have m := (ih bs).mpr ⟨hw,i,c,by simpa using e,by simpa using hc,hd⟩
          split
          · exact List.mem_cons_of_mem _ m
          · exact m

/-- Strictly increasing addresses. -/
def ascending : List Nat → Bool
  | [] => true
  | [_] => true
  | x::y::zs => decide (x < y) && ascending (y::zs)

theorem ascending_lt {x : Nat} {xs : List Nat} (h : ascending (x::xs) = true) : ∀ y ∈ xs, x < y := by
  induction xs generalizing x with
  | nil => intro _ m; contradiction
  | cons z zs ih =>
    simp only [ascending,Bool.and_eq_true,decide_eq_true_eq] at h
    intro y m
    rcases List.mem_cons.mp m with rfl | m
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 y m)

theorem ascending_tail {x : Nat} {xs : List Nat} (h : ascending (x::xs) = true) : ascending xs = true := by
  cases xs with
  | nil => rfl
  | cons => simp only [ascending,Bool.and_eq_true] at h; exact h.2

theorem ascending_idx {xs : List Nat} (h : ascending xs = true) {i x : Nat} (e : xs[i]? = some x) :
    xs.idxOf x = i := by
  induction xs generalizing i with
  | nil => simp at e
  | cons y ys ih =>
    cases i with
    | zero => simp at e; simp [e]
    | succ i =>
      simp only [List.getElem?_cons_succ] at e
      have lt := ascending_lt h x (List.mem_of_getElem? e)
      rw [List.idxOf_cons, show (y == x) = false by simp; omega, ih (ascending_tail h) e]; rfl

def sparseListing (code : Sparse.Code) : List Entry :=
  fetchable 4 (scattered code.locations code.text)

theorem sparseListed (code : Sparse.Code) (order : ascending code.locations = true) :
    Listed (Sparse.machine code) im (sparseListing code) where
  reads := by
    intro s w op h
    obtain ⟨h,ok⟩ := List.mem_filter.mp h
    have ok := of_decide_eq_true ok
    obtain ⟨rfl,i,b,e,hb,hd⟩ := (scattered_mem _ _ _ _ _).mp h
    refine ⟨Or.inl rfl,?_⟩
    have idx := ascending_idx order e
    have hl : Sparse.locate code.locations s.pc = some i := by
      unfold Sparse.locate
      rw [idx, ite_eq_left ⟨ok.1,ok.2,e⟩]
    simp [Sparse.machine,Sparse.fetch,hl,hb,hd,Isa.step,im]
  covers := by
    intro s u h
    cases hl : Sparse.locate code.locations s.pc with
    | none => simp [Sparse.machine,Sparse.fetch,hl] at h
    | some i =>
      cases hb : code.text[i]? with
      | none => simp [Sparse.machine,Sparse.fetch,hl,hb] at h
      | some b =>
        cases hd : decode (word b) with
        | none => simp [Sparse.machine,Sparse.fetch,hl,hb,hd] at h
        | some op =>
          unfold Sparse.locate at hl
          split at hl
          next g =>
            cases hl
            exact ⟨4,op,List.mem_filter.mpr
              ⟨(scattered_mem _ _ _ _ _).mpr ⟨rfl,_,b,g.2.2,hb,hd⟩,decide_eq_true ⟨g.1,g.2.1⟩⟩⟩
          · contradiction

def packed : Nat → List (Nat × Instr) → List Entry
  | _, [] => []
  | pc, (w,op)::ops => (pc,w,op) :: force (pc+w) fun q => packed q ops

def cListing (rom : C.Image) : List Entry :=
  match rom.text.mapM C.unpack with
  | some ops => fetchable 2 (packed rom.base ops)
  | none => []

theorem unpack_width {p : C.Packet} {w : Nat} {op : Instr} (h : C.unpack p = some (w,op)) :
    w = 2 ∨ w = 4 := by
  cases p with
  | half =>
    simp only [C.unpack,Option.map_eq_some_iff,Prod.mk.injEq] at h
    obtain ⟨_,_,a,_⟩ := h
    exact Or.inl a.symm
  | full =>
    simp only [C.unpack] at h
    split at h
    · simp only [Option.map_eq_some_iff,Prod.mk.injEq] at h
      obtain ⟨_,_,a,_⟩ := h
      exact Or.inr a.symm
    · contradiction

theorem unpack_widths {ps : List C.Packet} {ops : List (Nat × Instr)}
    (h : ps.mapM C.unpack = some ops) : ∀ e ∈ ops, e.1 = 2 ∨ e.1 = 4 := by
  induction ps generalizing ops with
  | nil => simp at h; subst h; intro _ m; contradiction
  | cons p ps ih =>
    rw [List.mapM_cons] at h
    cases a : C.unpack p with
    | none => simp [a] at h
    | some e =>
      cases b : ps.mapM C.unpack with
      | none => simp [a,b] at h
      | some es =>
        simp only [a,b,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at h
        subst h
        intro x m
        rcases List.mem_cons.mp m with rfl | m
        · exact unpack_width a
        · exact ih b x m

theorem packed_reads (ops : List (Nat × Instr)) (ws : ∀ e ∈ ops, e.1 = 2 ∨ e.1 = 4) (pc q w : Nat) (op : Instr)
    (h : (q,w,op) ∈ packed pc ops) : pc ≤ q ∧ (w = 2 ∨ w = 4) ∧
      C.lookup (ops.map fun (w,i) => (w, C.execute w i)) (q-pc) = some (C.execute w op) := by
  induction ops generalizing pc with
  | nil => contradiction
  | cons e ops ih =>
    obtain ⟨v,o⟩ := e
    simp only [packed,force_eq] at h
    rcases List.mem_cons.mp h with e | h
    · cases e
      refine ⟨Nat.le_refl _,ws _ (List.mem_cons_self ..),?_⟩
      simp [C.lookup]
    · have wv := ws _ (List.mem_cons_self ..)
      obtain ⟨le,hw,e⟩ := ih (fun e m => ws e (List.mem_cons_of_mem _ m)) _ h
      simp only at wv
      refine ⟨by omega,hw,?_⟩
      rw [List.map_cons]
      simp only [C.lookup]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.sub_sub]
      exact e

theorem packed_covers (ops : List (Nat × Instr)) (pc q : Nat) (a : Action) (le : pc ≤ q)
    (h : C.lookup (ops.map fun (w,i) => (w, C.execute w i)) (q-pc) = some a) :
    ∃ w op, (q,w,op) ∈ packed pc ops := by
  induction ops generalizing pc with
  | nil => contradiction
  | cons e ops ih =>
    obtain ⟨v,o⟩ := e
    simp only [List.map_cons,C.lookup] at h
    simp only [packed,force_eq]
    split at h
    next z => exact ⟨v,o,by rw [show q = pc by omega]; exact List.mem_cons_self ..⟩
    split at h
    · contradiction
    next nz nv =>
      rw [Nat.sub_sub] at h
      obtain ⟨w,op,m⟩ := ih (pc+v) (by omega) h
      exact ⟨w,op,List.mem_cons_of_mem _ m⟩

theorem c_plan (ps : List C.Packet) : ps.mapM C.compilePacket =
    (ps.mapM C.unpack).map (List.map fun (w,i) => (w, C.execute w i)) := by
  cases h : ps.mapM C.unpack with
  | some ops =>
    have v := C.validate (rom := ⟨0,0,ps⟩) ops h rfl
    exact v
  | none =>
    rw [Option.map_none]
    induction ps with
    | nil => simp at h
    | cons p ps ih =>
      rw [List.mapM_cons] at h ⊢
      cases a : C.unpack p with
      | none => simp [C.compilePacket,a]
      | some e =>
        cases b : ps.mapM C.unpack with
        | none => simp [ih b]
        | some es => simp [a,b] at h

theorem cListed (rom : C.Image) : Listed (C.machine rom) imc (cListing rom) where
  reads := by
    intro s w op h
    unfold cListing at h
    split at h
    next ops e =>
      obtain ⟨h,ok⟩ := List.mem_filter.mp h
      have ok := of_decide_eq_true ok
      obtain ⟨le,hw,look⟩ := packed_reads ops (unpack_widths e) _ _ _ _ h
      refine ⟨by rcases hw with a | a; exact Or.inr ⟨rfl,a⟩; exact Or.inl a,?_⟩
      unfold C.machine
      rw [c_plan, e]
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      unfold C.dispatch
      rw [ite_eq_left ⟨le,ok⟩, look]
      rfl
    · contradiction
  covers := by
    intro s u h
    unfold C.machine at h
    rw [c_plan] at h
    unfold cListing
    cases e : rom.text.mapM C.unpack with
    | none => simp [e] at h
    | some ops =>
      simp only [e,Option.map_some,Option.bind_eq_bind,Option.bind_some] at h
      unfold C.dispatch at h
      split at h
      next g =>
        cases l : C.lookup (ops.map fun (w,i) => (w, C.execute w i)) (s.pc-rom.base) with
        | none => simp [l] at h
        | some a =>
          obtain ⟨w,op,m⟩ := packed_covers ops _ _ a g.1 l
          exact ⟨w,op,List.mem_filter.mpr ⟨m,decide_eq_true g.2⟩⟩
      · contradiction

/-! ### The check -/

/-- An upper limit on the steps that the check follows. -/
def limit : Nat := 1000000000

/-- Follow the caller's address from an observed entry state to every return. -/
def trace (c : Isa) (es : List Entry) (pc : Nat) (l : Flow.Layout) : Option (List Abs) :=
  load es .nil fun table => run c.align table limit [start pc l] []

/-- Neither the result nor a preserved register may hold the caller's address. -/
def Abs.clean (a : Abs) : Bool :=
  (10 :: Flow.Layout.Cert.preserved).all fun r => match a.reg r with
    | .num _ => true
    | .same => true
    | _ => false

/-- Every path from this public layout ends in a jump to the address that the
    caller left in ra. -/
def keeps (c : Isa) (es : List Entry) (pc : Nat) (l : Flow.Layout) : Bool :=
  match trace c es pc l with
  | some ends => ends.all Abs.clean
  | none => false

/-- Bytes that can still hold a part of the caller's address after the return. -/
def leftover (c : Isa) (es : List Entry) (pc : Nat) (l : Flow.Layout) (i : Nat) : Bool :=
  match trace c es pc l with
  | some ends => ends.any fun a => match view a.mem i with
    | .taint => true
    | _ => false
  | none => false

/-- `EveryCaller`, with final states that differ between callers only where the
    caller's address itself was saved. `saved` marks those bytes. The accesses
    in the log agree in kind, address, width and order. -/
def ToEveryCaller (tick : Action) (align : Nat) (s : State) (v : Nat) (m : List Byte)
    (log : List Event) (saved : Nat → Bool) : Prop :=
  ∃ (ms : Nat → List Byte) (logs : Nat → List Event), EveryCaller tick align s v ms logs ∧
    ∀ back, Caller tick align back →
      (ms back).length = m.length ∧ (∀ i, saved i = false → (ms back)[i]? = m[i]?) ∧
      (logs back).map outline = log.map outline

theorem Pair.unlinked {back : Nat} {a : Abs} {s t : State} (h : Pair back a s t) {r : Reg}
    (n : (match a.reg r with | .num _ => true | .same => true | _ => false) = true) :
    Machine.RiscV.read s r = Machine.RiscV.read t r :=
  (h.regs r).agree (by revert n; cases a.reg r <;> simp [Val.plain])

theorem frame_called (back : Nat) (s : State) : frame (calledFrom back s) = frame s := by
  unfold frame
  apply List.map_congr_left
  intro r hr
  have ne : r ≠ 1 := by rintro rfl; revert hr; decide
  simp [calledFrom,Machine.RiscV.read,ne]

theorem Returned.unique {tick : Action} {stop i j : Nat} {s t u : State}
    (a : drive tick stop i s = .returned t) (b : drive tick stop j s = .returned u) : t = u := by
  have p := drive_more (k := j) a
  have q := drive_more (k := i) b
  rw [Nat.add_comm j i, p] at q
  cases q
  rfl

/-- **A certificate for return address 0 holds for every caller.** `run` is the
    existing certificate and `ok` the check on the same observed entry state. -/
theorem every_caller {tick : Action} {c : Isa} {es : List Entry} (listed : Listed tick c es)
    (v : Flow.Values) (pc : Nat) (ps : List Nat) (link : v.get 1 = 0)
    (ok : keeps c es pc (Flow.Layout.observe ps v) = true)
    {x : Nat} {m : List Byte} {log : List Event} (run : Total tick (v.atPC pc) x m log) :
    ToEveryCaller tick c.align (v.atPC pc) x m log (leftover c es pc (Flow.Layout.observe ps v)) := by
  unfold keeps at ok
  split at ok
  next ends tr =>
    have each : ∀ back, Caller tick c.align back → ∃ (n : List Byte) (l : List Event),
        TotalAt tick back (calledFrom back (v.atPC pc)) x n l ∧ n.length = m.length ∧
        (∀ i, leftover c es pc (Flow.Layout.observe ps v) i = false → n[i]? = m[i]?) ∧
        l.map outline = log.map outline := by
      intro back env
      have tr' := tr
      unfold trace at tr'
      rw [load_eq, run_eq] at tr'
      obtain ⟨k,s,t,a,ma,hs,ht,p⟩ := follow_sound listed env tr' _ (List.mem_cons_self ..) _ _
        (start_pair env.small v pc ps link) rfl rfl
      obtain ⟨n,r⟩ := run
      cases e : drive tick 0 n (v.atPC pc) with
      | returned s' =>
        cases Returned.unique hs e
        rw [e] at r
        simp only [observe,Option.some.injEq,Prod.mk.injEq] at r
        obtain ⟨rx,rf,rm,rl⟩ := r
        have cl := List.all_eq_true.mp (List.all_eq_true.mp ok a ma)
        have fr : frame t = frame s := by
          unfold frame
          apply List.map_congr_left
          intro r hr
          exact (p.unlinked (cl r (List.mem_cons_of_mem _ hr))).symm
        refine ⟨t.memory,t.events,⟨k,?_⟩,?_,?_,?_⟩
        · rw [ht]
          simp only [observe]
          rw [← p.unlinked (cl 10 (List.mem_cons_self ..)), rx, fr, rf, frame_called]
        · rw [p.mem.length, rm]
        · intro i hi
          unfold leftover at hi
          rw [tr] at hi
          have hi := Bool.eq_false_iff.mpr fun e => Bool.eq_false_iff.mp hi (List.any_eq_true.mpr ⟨a,ma,e⟩)
          have b := p.mem.bytes i
          rw [← rm]
          cases w : view a.mem i with
          | taint => simp [w] at hi
          | same => rw [w] at b; exact b.symm
          | known => rw [w] at b; exact b.2.symm
        · rw [p.events, rl]
      | _ => simp [e,observe] at r
    classical
    refine ⟨fun back => if h : Caller tick c.align back then (each back h).choose else [],
      fun back => if h : Caller tick c.align back then (each back h).choose_spec.choose else [],?_,?_⟩
    · intro back env
      simp only [dite_eq_left env]
      exact (each back env).choose_spec.choose_spec.1
    · intro back env
      simp only [dite_eq_left env]
      exact (each back env).choose_spec.choose_spec.2
  · contradiction

end
end RV2Lean.Return
