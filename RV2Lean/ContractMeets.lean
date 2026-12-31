import CC2Lean
import RV2Lean.ContractRun

/-! What it means for compiled bytes to meet a frozen CC2Lean contract, and the bridge
from that statement to a symbolic run. `Meets` is the whole claim. -/
open Machine.RiscV
namespace RV2Lean.Contract

/-- A register as a plain number. -/
def look (s : State) (r : Reg) : Nat := Machine.RiscV.read s r

inductive Kind where
  | u8 | u16 | u32 | u64 | i8 | i16 | i32 | i64 | region
  deriving DecidableEq, Repr

def Kind.bytes : Kind → Nat
  | .u8 | .i8 => 1
  | .u16 | .i16 => 2
  | .u64 | .i64 => 8
  | _ => 4

/-- Parameter kinds in order, and the kind of the result (`none` for `void`). -/
structure Interface where
  params : List Kind
  returns : Option Kind

/-- The ILP32 argument words. Narrow values are extended by their own sign. A pair that starts on
the stack is aligned to eight bytes, and `none` marks the gap. -/
def place : List Kind → List (BitVec 64) → List Nat → Nat → List (Option Nat)
  | .region :: ks, vs, p :: ps, n => some p :: place ks vs ps (n + 1)
  | .u64 :: ks, v :: vs, ps, n | .i64 :: ks, v :: vs, ps, n =>
    if 8 ≤ n ∧ n % 2 = 1 then
      none :: some (v.toNat % 4294967296) :: some (v.toNat / 4294967296) :: place ks vs ps (n + 3)
    else some (v.toNat % 4294967296) :: some (v.toNat / 4294967296) :: place ks vs ps (n + 2)
  | .i8 :: ks, v :: vs, ps, n => some (V.sx8 v.toNat) :: place ks vs ps (n + 1)
  | .i16 :: ks, v :: vs, ps, n => some (V.sx16 v.toNat) :: place ks vs ps (n + 1)
  | _ :: ks, v :: vs, ps, n => some v.toNat :: place ks vs ps (n + 1)
  | _, _, _, _ => []

/-- Word `k` of the arguments is in register `10 + k`, or on the stack from the ninth on. -/
def Args (s : State) : Nat → List (Option Nat) → Prop
  | _, [] => True
  | n, none :: ws => Args s (n + 1) ws
  | n, some w :: ws => (if n < 8 then look s (regOf (10 + n)) = w
      else word 4 (byteAt s.memory) (look s 2 + 4 * (n - 8)) = w) ∧ Args s (n + 1) ws

/-- Each scalar fits its declared width. -/
def Fit : List Kind → List (BitVec 64) → Prop
  | .region :: ks, vs => Fit ks vs
  | k :: ks, v :: vs => v.toNat < 256 ^ k.bytes ∧ Fit ks vs
  | [], [] => True
  | _, _ => False

theorem Fit.count : ∀ {ks : List Kind} {vs : List (BitVec 64)}, Fit ks vs →
    vs.length = (ks.filter (· ≠ .region)).length := by
  intro ks
  induction ks with
  | nil => intro vs h; cases vs with
    | nil => rfl
    | cons => exact h.elim
  | cons k ks ih =>
    intro vs h
    cases k
    case region => exact ih h
    all_goals
      cases vs with
      | nil => exact h.elim
      | cons v vs => simp [ih h.2]

/-- A part of the file outside the code. `loaded`: its bytes are in memory at the call.
`written`: the code may change it. -/
structure Data where
  seg : Seg
  loaded : Bool
  written : Bool
  deriving Inhabited

/-- What is fixed by the file and the build. `frame` is the stack room below `sp`. -/
structure Target where
  code : Seg
  entry : Nat
  data : List Data
  face : Interface
  frame : Nat

def Bytes (m : List Byte) (p : Nat) (r : List (BitVec 8)) : Prop :=
  ∀ j < r.length, byteAt m (p + j) = (r.getD j 0).toNat

/-- Each region lies in memory at its address and holds its bytes. None reaches the end of the address space: the address one past
its last byte is a number below `2 ^ 32`, so it doesn't wrap to 0. -/
def Regions (m : List Byte) : List Nat → List (List (BitVec 8)) → Prop
  | p :: ps, r :: rs => p + r.length < 4294967296 ∧ (r.length = 0 ∨ p + r.length ≤ m.length) ∧
      Bytes m p r ∧ Regions m ps rs
  | [], [] => True
  | _, _ => False

def Loaded (m : List Byte) : List Data → Prop
  | [] => True
  | d :: ds => d.seg.base + d.seg.size ≤ m.length ∧
      (d.loaded = true → ∀ j < d.seg.size, byteAt m (d.seg.base + j) = d.seg.byte j) ∧ Loaded m ds

/-- Bytes of stack arguments above `sp`. -/
def above (ws : List (Option Nat)) : Nat := 4 * (ws.length - 8)

/-- Start value of byte `j` of the stack block, in words of the arguments where there are any. -/
def stackByte (s : State) (N : Nat) (ws : List (Option Nat)) (j : Nat) : Nat :=
  if j < N then byteAt s.memory (look s 2 - N + j)
  else match ws[8 + (j - N) / 4]? with
    | some (some w) => V.byte w ((j - N) % 4)
    | _ => byteAt s.memory (look s 2 - N + j)

def regionBlock (p : Nat) (r : List (BitVec 8)) : Obj := ⟨p, r.length, fun j => (r.getD j 0).toNat⟩

def dataBlock (s : State) (d : Data) : Obj :=
  ⟨d.seg.base, d.seg.size, if d.loaded then d.seg.byte else fun j => byteAt s.memory (d.seg.base + j)⟩

/-- The stack frame with the stack arguments, then the regions, then the file's data. -/
def blocks (T : Target) (i : CC2Lean.In) (ps : List Nat) (s : State) : List Obj :=
  let ws := place T.face.params i.scalars ps 0
  ⟨look s 2 - T.frame, T.frame + above ws, stackByte s T.frame ws⟩ ::
    (List.zipWith regionBlock ps i.regions ++ T.data.map (dataBlock s))

/-- The standard entry conditions of the RV32 ILP32 calling convention. -/
structure Entry (T : Target) (i : CC2Lean.In) (ps : List Nat) (s : State) : Prop where
  halted : s.halted = false
  trap : s.trap = none
  pc : s.pc = T.entry
  size : s.memory.length ≤ 4294967296
  fit : Fit T.face.params i.scalars
  count : i.regions.length = (T.face.params.filter (· = .region)).length
  /-- The return address is any even address outside the program's own code. -/
  even : look s 1 % 2 = 0
  outside : ¬ (T.code.base ≤ look s 1 ∧ look s 1 < T.code.base + T.code.size)
  align : look s 2 % 16 = 0
  room : T.frame ≤ look s 2
  top : look s 2 + above (place T.face.params i.scalars ps 0) ≤ s.memory.length
  args : Args s 0 (place T.face.params i.scalars ps 0)
  /-- No region is at address 0, an empty one included: no pointer argument is null. -/
  nonnull : 0 ∉ ps
  regions : Regions s.memory ps i.regions
  data : Loaded s.memory T.data
  /-- The stack, the regions and the file's data share no byte. -/
  apart : (blocks T i ps s).Pairwise Apart

/-- The result as the contract sees it: the declared width of a0, or of a0 and a1. -/
def result (k : Option Kind) (a b : Nat) : BitVec 64 :=
  match k with
  | none => 0
  | some k => if k.bytes = 8 then BitVec.ofNat 64 (a + 4294967296 * b)
      else BitVec.ofNat 64 (a % 256 ^ k.bytes)

/-- The bytes of the regions in a memory. -/
def after (m : List Byte) (ps : List Nat) (rs : List (List (BitVec 8))) : List (List (BitVec 8)) :=
  List.zipWith (fun p r => (List.range r.length).map fun j => BitVec.ofNat 8 (byteAt m (p + j))) ps rs

/-- sp, gp, tp and s0 to s11. -/
def saved : List Reg := [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- Blocks that the code may change. -/
def changeable (T : Target) (i : CC2Lean.In) (ps : List Nat) (s : State) : List Obj :=
  let ws := place T.face.params i.scalars ps 0
  ⟨look s 2 - T.frame, T.frame + above ws, stackByte s T.frame ws⟩ ::
    (List.zipWith regionBlock ps i.regions ++ (T.data.filter (·.written)).map (dataBlock s))

structure Exit (T : Target) (c : CC2Lean.Contract) (i : CC2Lean.In) (ps : List Nat) (s t : State) : Prop where
  post : c.post i ⟨result T.face.returns (look t 10) (look t 11),
    after t.memory ps i.regions⟩ = true
  saved : ∀ r ∈ saved, look t r = look s r
  size : t.memory.length = s.memory.length
  frame : ∀ a, (∀ o ∈ changeable T i ps s, ¬ (o.base ≤ a ∧ a < o.base + o.len)) →
    byteAt t.memory a = byteAt s.memory a

/-- For every intended input, every placement and every return address, the run ends at the
caller, the contract's `post` holds, the saved registers are back and no other memory changed. -/
def Meets (T : Target) (c : CC2Lean.Contract) : Prop :=
  ∀ i ps s, c.pre i = true → Entry T i ps s →
    ∃ t, Run (tick T.code) (look s 1) s t ∧ Exit T c i ps s t

/-! ## From a symbolic run to `Meets` -/

def env (T : Target) (c : CC2Lean.Contract) (i : CC2Lean.In) (ps : List Nat) (s : State) : Env :=
  ⟨T.code, look s 1, blocks T i ps s, s, Exit T c i ps s⟩

theorem fetch_in {g : Seg} {pc w : Nat} {i : Instr} (h : fetch g pc = some (w, i)) :
    g.base ≤ pc ∧ pc < g.base + g.size := by
  unfold fetch at h
  split at h
  · unfold half at h
    cases c : (Nat.ble g.base pc && Nat.ble (pc + 2) (g.base + g.size))
    · rw [c] at h; simp at h
    · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at c; omega
  · cases h

theorem regions_inside {m ps rs} (h : Regions m ps rs) : ∀ o ∈ List.zipWith regionBlock ps rs,
    o.len = 0 ∨ o.base + o.len ≤ m.length := by
  induction ps generalizing rs with
  | nil => intro o ho; simp at ho
  | cons p ps ih =>
    cases rs with
    | nil => intro o ho; simp at ho
    | cons r rs =>
      intro o ho
      rw [List.zipWith_cons_cons, List.mem_cons] at ho
      rcases ho with rfl | ho
      · exact h.2.1
      · exact ih h.2.2.2 o ho

theorem data_inside {s : State} {ds : List Data} (h : Loaded s.memory ds) :
    ∀ o ∈ ds.map (dataBlock s), o.base + o.len ≤ s.memory.length := by
  induction ds with
  | nil => intro o ho; simp at ho
  | cons d ds ih =>
    intro o ho
    rw [List.map_cons, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact h.1
    · exact ih h.2.2 o ho

theorem env_ok {T c i ps s} (e : Entry T i ps s) : (env T c i ps s).Ok where
  back pc w k h := by
    have := fetch_in h
    intro q
    have q : pc = look s 1 := q
    rw [q] at this
    exact e.outside this
  inside o ho := by
    change o ∈ blocks T i ps s at ho
    change o.len = 0 ∨ o.base + o.len ≤ s.memory.length
    unfold blocks at ho
    rw [List.mem_cons, List.mem_append] at ho
    rcases ho with rfl | ho | ho
    · right
      have h1 := e.top
      have h2 := e.room
      generalize above (place T.face.params i.scalars ps 0) = q at h1 ⊢
      change look s 2 - T.frame + (T.frame + q) ≤ s.memory.length
      omega
    · exact regions_inside e.regions o ho
    · right; exact data_inside e.data o ho
  apart := e.apart
  size := e.size

/-- Register `r` at the call, with the argument words in place. -/
def startReg (s : State) (ws : List (Option Nat)) (r : Nat) : Nat :=
  if 10 ≤ r ∧ r < 18 then match ws[r - 10]? with
    | some (some w) => w
    | _ => look s (regOf r)
  else look s (regOf r)

noncomputable def startRegs (s : State) (ws : List (Option Nat)) : Nat → Tr
  | 0 => .nil
  | n + 1 => Tr.put 20 (startRegs s ws n) (n + 1) (startReg s ws (n + 1))

theorem args_reg {s : State} : ∀ (ws : List (Option Nat)) (n k w : Nat), Args s n ws →
    ws[k]? = some (some w) → (if n + k < 8 then look s (regOf (10 + (n + k))) = w
      else word 4 (byteAt s.memory) (look s 2 + 4 * (n + k - 8)) = w) := by
  intro ws
  induction ws with
  | nil => intro n k w _ h; simp at h
  | cons x ws ih =>
    intro n k w a h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact a.1
    | succ k =>
      rw [List.getElem?_cons_succ] at h
      have a' : Args s (n + 1) ws := by cases x with
        | none => exact a
        | some _ => exact a.2
      have := ih (n + 1) k w a' h
      rw [show n + (k + 1) = n + 1 + k by omega]
      exact this

theorem startReg_eq {s : State} {ws : List (Option Nat)} (h : Args s 0 ws) (r : Nat) :
    startReg s ws r = look s (regOf r) := by
  unfold startReg
  split
  · rename_i c
    split
    · rename_i w e
      have := args_reg ws 0 (r - 10) w h e
      rw [ite_eq_left (by omega), show 10 + (0 + (r - 10)) = r by omega] at this
      exact this.symm
    · rfl
  · rfl

theorem startRegs_get {s : State} {ws : List (Option Nat)} (h : Args s 0 ws) (n k : Nat) (hn : n < 32) :
    (startRegs s ws n).get k = if 1 ≤ k ∧ k ≤ n then some (look s (regOf k)) else none := by
  induction n with
  | zero => rw [ite_eq_right (by omega)]; rfl
  | succ n ih =>
    rw [startRegs, Tr.get_put 20 _ _ _ _ (by omega), startReg_eq h, ih (by omega)]
    by_cases q : k = n + 1
    · subst q; rw [ite_eq_left rfl, ite_eq_left (by omega)]
    · rw [ite_eq_right q]
      by_cases c : 1 ≤ k ∧ k ≤ n
      · rw [ite_eq_left c, ite_eq_left (by omega)]
      · rw [ite_eq_right c, ite_eq_right (by omega)]

theorem byte_of_word {f : Nat → Nat} (j k : Nat) (hk : k < 4) (h : ∀ j, f j < 256) :
    V.byte (word 4 f j) k = f (j + k) := by
  have h0 := h j
  have h1 := h (j + 1)
  have h2 := h (j + 2)
  have h3 := h (j + 3)
  rw [word_four]
  unfold V.byte V.cat
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · rw [Nat.pow_zero, Nat.div_one]
    change _ = f j
    omega
  · omega
  · omega
  · omega

theorem stackByte_eq {s : State} {N : Nat} {ws : List (Option Nat)} (h : Args s 0 ws)
    (room : N ≤ look s 2) (j : Nat) :
    stackByte s N ws j = byteAt s.memory (look s 2 - N + j) := by
  unfold stackByte
  split
  · rfl
  · split
    · rename_i c w e
      have := args_reg ws 0 _ w h e
      rw [ite_eq_right (by omega)] at this
      rw [← this, byte_of_word _ _ (Nat.mod_lt _ (by decide)) (byteAt_lt _)]
      congr 1; omega
    · rfl

theorem regions_cells {m ps rs} (h : Regions m ps rs) : ∀ (k : Nat) (o : Obj),
    (List.zipWith regionBlock ps rs)[k]? = some o → ∀ j < o.len, byteAt m (o.base + j) = o.start j % 256 := by
  induction ps generalizing rs with
  | nil => intro k o ho; simp at ho
  | cons p ps ih =>
    cases rs with
    | nil => intro k o ho; simp at ho
    | cons r rs =>
      intro k o ho
      cases k with
      | zero =>
        simp only [List.zipWith_cons_cons, List.getElem?_cons_zero, Option.some.injEq] at ho
        subst ho
        intro j hj
        have := h.2.2.1 j hj
        change byteAt m (p + j) = (r.getD j 0).toNat % 256
        rw [this, Nat.mod_eq_of_lt (BitVec.isLt _)]
      | succ k => exact ih h.2.2.2 k o (by simpa using ho)

theorem data_cells {s : State} {ds : List Data} (h : Loaded s.memory ds) : ∀ o ∈ ds.map (dataBlock s),
    ∀ j < o.len, byteAt s.memory (o.base + j) = o.start j % 256 := by
  induction ds with
  | nil => intro o ho; simp at ho
  | cons d ds ih =>
    intro o ho
    rw [List.map_cons, List.mem_cons] at ho
    rcases ho with rfl | ho
    · intro j hj
      change byteAt s.memory (d.seg.base + j) = (if d.loaded = true then d.seg.byte else _) j % 256
      by_cases c : d.loaded = true
      · rw [ite_eq_left c, h.2.1 c j hj]; unfold Seg.byte; rw [Nat.mod_mod]
      · rw [ite_eq_right c, Nat.mod_eq_of_lt (byteAt_lt _ _)]
    · exact ih h.2.2 o ho

noncomputable def start (T : Target) (i : CC2Lean.In) (ps : List Nat) (s : State) : Sym :=
  ⟨T.entry, startRegs s (place T.face.params i.scalars ps 0) 31, (blocks T i ps s).map fun _ => .nil⟩

theorem nth_nil (l : List Obj) (k : Nat) : nth (l.map fun _ => .nil) k = .nil := by
  induction l generalizing k with
  | nil => rfl
  | cons _ l ih => cases k with
    | zero => rfl
    | succ k => exact ih k

theorem start_rep {T c i ps s} (e : Entry T i ps s) : Rep (env T c i ps s) (start T i ps s) s where
  halted := e.halted
  trap := e.trap
  pc := e.pc
  size := rfl
  count := by simp [start, env]
  frame _ _ := rfl
  regs r := by
    unfold start reg
    simp only
    rw [startRegs_get e.args 31 r.val (by decide)]
    by_cases z : r.val = 0
    · rw [ite_eq_right (by omega)]
      have : r = 0 := Fin.ext z
      subst this; rfl
    · rw [ite_eq_left (by omega)]
      have : regOf r.val = r := by unfold regOf; ext; exact Nat.mod_eq_of_lt r.isLt
      rw [this]
      rfl
  cells k o ho j hj := by
    unfold start
    simp only
    rw [nth_nil]
    change _ = o.start j % 256
    change (blocks T i ps s)[k]? = some o at ho
    unfold blocks at ho
    simp only at ho
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ho
      subst ho
      simp only
      rw [stackByte_eq e.args e.room, Nat.mod_eq_of_lt (byteAt_lt _ _)]
    | succ k =>
      rw [List.getElem?_cons_succ, List.getElem?_append] at ho
      split at ho
      · exact regions_cells e.regions k o ho j hj
      · exact data_cells e.data o (List.mem_of_getElem? ho) j hj

theorem Meets.of_run {T : Target} {c : CC2Lean.Contract}
    (h : ∀ i ps s, c.pre i = true → Entry T i ps s → Goal (env T c i ps s) True (start T i ps s)) :
    Meets T c := fun i ps s p e => h i ps s p e trivial s (start_rep e)

/-- Region `k` at the end of a symbolic run. -/
noncomputable def last (M : List Tr) : Nat → List (List (BitVec 8)) → List (List (BitVec 8))
  | _, [] => []
  | k, r :: rs => ((List.range r.length).map fun j =>
      BitVec.ofNat 8 (cell (nth M k) (fun j => (r.getD j 0).toNat) j)) :: last M (k + 1) rs

/-- Every key is below `m`. -/
noncomputable def Tr.under (t : Tr) : Nat → Bool :=
  Tr.rec (fun _ => true) (fun _ v _ il ir m =>
    (Option.rec true (fun _ => Nat.ble 1 m) v) && (il (m / 2) && ir ((m - 1) / 2))) t

theorem Tr.under_get (t : Tr) : ∀ (m k : Nat), t.under m = true → m ≤ k → t.get k = none := by
  induction t with
  | nil => intro _ _ _ _; rfl
  | node l v r il ir =>
    intro m k h le
    change ((Option.rec true (fun _ => Nat.ble 1 m) v : Bool) && (l.under (m / 2) && r.under ((m - 1) / 2))) = true at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨hv, hl, hr⟩ := h
    rw [Tr.get_node]
    by_cases k0 : k = 0
    · subst k0
      rw [Nat.beq_refl, Bool.cond_true]
      cases v with
      | none => rfl
      | some x => have := Nat.le_of_ble_eq_true hv; omega
    · rw [show Nat.beq k 0 = false from Bool.eq_false_iff.mpr (fun c => k0 (Nat.eq_of_beq_eq_true c)), Bool.cond_false]
      cases c : Nat.beq (k % 2) 1
      · rw [Bool.cond_false]
        have : k % 2 ≠ 1 := fun e => by rw [e] at c; cases c
        exact ir _ _ hr (by omega)
      · rw [Bool.cond_true]
        exact il _ _ hl (by omega)

/-- A region whose first `m` bytes were read or written: those bytes, then the old rest. -/
theorem last_cons {M : List Tr} {k m : Nat} {r : List (BitVec 8)} {rs xs : List (List (BitVec 8))}
    {l : List (BitVec 8)} (hm : m ≤ r.length) (hb : (nth M k).under m = true)
    (hl : ((List.range m).map fun j => BitVec.ofNat 8 (cell (nth M k) (fun j => (r.getD j 0).toNat) j)) = l)
    (h : last M (k + 1) rs = xs) : last M k (r :: rs) = (l ++ r.drop m) :: xs := by
  unfold last
  rw [h, ← hl]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    rw [List.getElem_map, List.getElem_range, List.getElem_append]
    split
    · simp
    · rename_i c
      simp only [List.length_map, List.length_range] at c
      simp only [List.length_map, List.length_range] at h1
      unfold cell
      rw [Tr.under_get _ m j hb (by omega)]
      simp only [List.length_map, List.length_range, List.getElem_drop]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
      simp only [Option.getD_some, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      congr 1; omega

theorem last_same {M : List Tr} {k : Nat} {r : List (BitVec 8)} {rs xs : List (List (BitVec 8))}
    (hb : (nth M k).under 0 = true) (h : last M (k + 1) rs = xs) : last M k (r :: rs) = r :: xs := by
  rw [last_cons (m := 0) (Nat.zero_le _) hb rfl h]; rfl

/-- The same view of a region at the call. -/
theorem first_cons (r : List (BitVec 8)) (m : Nat) (hm : m ≤ r.length) :
    r = ((List.range m).map fun j => r.getD j 0) ++ r.drop m := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    rw [List.getElem_append]
    split
    · simp [h1]
    · rename_i c
      simp only [List.length_map, List.length_range] at c
      simp only [List.length_map, List.length_range, List.getElem_drop]
      congr 1; omega

/-- Data blocks that were not declared as written have no writes. -/
def Clean (M : List Tr) : Nat → List Data → Prop
  | _, [] => True
  | k, d :: ds => (d.written = true ∨ nth M k = .nil) ∧ Clean M (k + 1) ds

theorem after_last {E : Env} {σ : Sym} {t : State} (r : Rep E σ t) :
    ∀ (ps : List Nat) (rs : List (List (BitVec 8))) (k : Nat), ps.length = rs.length →
    (∀ j o, (List.zipWith regionBlock ps rs)[j]? = some o → E.objs[k + j]? = some o) →
    after t.memory ps rs = last σ.mem k rs := by
  intro ps
  induction ps with
  | nil => intro rs k l _; cases rs with
    | nil => rfl
    | cons => simp at l
  | cons p ps ih =>
    intro rs k l h
    cases rs with
    | nil => simp at l
    | cons q rs =>
      unfold after last
      rw [List.zipWith_cons_cons]
      congr 1
      · apply List.map_congr_left
        intro j hj
        have := r.cells k _ (h 0 _ rfl) j (List.mem_range.mp hj)
        change byteAt t.memory (p + j) = _ at this
        rw [this]
        apply BitVec.eq_of_toNat_eq
        simp [regionBlock]
      · exact ih rs (k + 1) (by simpa using l) (fun j o hj => by
          have := h (j + 1) o (by simpa using hj)
          rwa [show k + 1 + j = k + (j + 1) by omega])

theorem regions_length {m ps rs} (h : Regions m ps rs) : ps.length = rs.length := by
  induction ps generalizing rs with
  | nil => cases rs with
    | nil => rfl
    | cons => exact h.elim
  | cons p ps ih => cases rs with
    | nil => exact h.elim
    | cons r rs => simp [ih h.2.2.2]

theorem clean_cell {M : List Tr} : ∀ (ds : List Data) (k j : Nat) (d : Data), Clean M k ds →
    ds[j]? = some d → d.written = true ∨ nth M (k + j) = .nil := by
  intro ds
  induction ds with
  | nil => intro k j d _ h; simp at h
  | cons x ds ih =>
    intro k j d c h
    cases j with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact c.1
    | succ j => have := ih (k + 1) j d c.2 (by simpa using h); rwa [show k + 1 + j = k + (j + 1) by omega] at this

theorem cons_of_length {α : Type} {l : List α} {n : Nat} (h : l.length = n + 1) :
    ∃ x t, l = x :: t ∧ t.length = n := by
  cases l with
  | nil => simp at h
  | cons x t => exact ⟨x, t, rfl, by simpa using h⟩
theorem nil_of_length {α : Type} {l : List α} (h : l.length = 0) : l = [] := List.eq_nil_of_length_eq_zero h

/-- The end of a path: compare registers and regions with the contract. -/
theorem finish {T c i ps s} {P : Prop} {R : Tr} {M : List Tr} {a b : Nat} {rs : List (List (BitVec 8))}
    (e : Entry T i ps s) (ha : reg R 10 = a) (hb : reg R 11 = b) (hl : P → last M 1 i.regions = rs)
    (keep : P → ∀ r ∈ saved, reg R r.val = look s r)
    (clean : Clean M (1 + i.regions.length) T.data)
    (post : P → c.post i ⟨result T.face.returns a b, rs⟩ = true) :
    Goal (env T c i ps s) P ⟨look s 1, R, M⟩ := by
  refine Goal.done (E := env T c i ps s) fun p t r => ?_
  have len := regions_length e.regions
  have zl : (List.zipWith regionBlock ps i.regions).length = i.regions.length := by simp [len]
  refine ⟨?_, fun q hq => (r.regs q).trans (keep p q hq), r.size, fun x hx => ?_⟩
  · have r0 : look t 10 = a := (r.regs 10).trans ha
    have r1 : look t 11 = b := (r.regs 11).trans hb
    have af := after_last r ps i.regions 1 len (fun j o hj => by
      change (blocks T i ps s)[1 + j]? = _
      unfold blocks
      simp only
      rw [show 1 + j = j + 1 from Nat.add_comm _ _, List.getElem?_cons_succ, List.getElem?_append, ite_eq_left]
      · exact hj
      · exact (List.getElem?_eq_some_iff.mp hj).1)
    rw [r0, r1, af]
    change c.post i ⟨_, last M 1 i.regions⟩ = true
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
        rcases clean_cell _ _ _ _ clean hj with w | w
        · exact absurd inside (hx _ (.inr (.inr (List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, w⟩, rfl⟩))))
        · have ix : (blocks T i ps s)[1 + i.regions.length + j]? = some (dataBlock s d) := by
            unfold blocks
            simp only
            rw [show 1 + i.regions.length + j = (i.regions.length + j) + 1 by omega, List.getElem?_cons_succ,
              List.getElem?_append_right (by omega), zl, Nat.add_sub_cancel_left, List.getElem?_map, hj]
            rfl
          have now := r.cells _ _ ix (x - (dataBlock s d).base) (by omega)
          simp only at now
          rw [w] at now
          have old := data_cells e.data _ (List.mem_map_of_mem hd) (x - (dataBlock s d).base) (by omega)
          rw [show (dataBlock s d).base + (x - (dataBlock s d).base) = x by omega] at now old
          exact now.trans old.symm
    · exact r.frame x (fun o ho c => q ⟨o, ho, c⟩)

end RV2Lean.Contract
