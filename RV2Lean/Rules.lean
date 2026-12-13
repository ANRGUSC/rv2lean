import RV2Lean.Memory
import RV2Lean.Total

open Machine.RiscV
namespace RV2Lean

/-- All integer argument registers of the ILP32 calling convention. -/
def enter8 (pc a b c d e f g h : Nat) (s : State) : State :=
  enter pc a b c {s with regs := fun r =>
    if r = 13 then d else if r = 14 then e else if r = 15 then f else
    if r = 16 then g else if r = 17 then h else s.regs r}

theorem selectReg (s : State) (d : Reg) (p : Prop) [Decidable p] (a b : Nat) :
    (if p then setReg s d a else setReg s d b) =
    some (next (write s d (if p then a else b))) := by
  split <;> rfl

/-- A proved prefix at a cutpoint. No intermediate state may stop or fault. -/
def Segment (tick : Action) (count : Nat) (s t : State) :=
  ∀ n, drive tick 0 (count + n) s = drive tick 0 n t

theorem Segment.append {tick : Action} {i j : Nat} {s t u : State}
    (left : Segment tick i s t) (right : Segment tick j t u) :
    Segment tick (i+j) s u := by
  intro n
  rw [Nat.add_assoc, left, right]

theorem Segment.total {tick : Action} {k v : Nat} {s t : State} {m : List Byte} {l : List Event}
    (pre : Segment tick k s t) (frameEq : frame t = frame s)
    (post : Total tick t v m l) : Total tick s v m l := by
  obtain ⟨n, h⟩ := post
  exact ⟨k+n, by rw [pre, h, frameEq]⟩

/-- A user can pick an invariant, postcondition and well-founded variant. A
    segment may cross any number of basic blocks, including a proved call. -/
theorem byInvariant {tick : Action} {s : State} {v : Nat} {m : List Byte} {l : List Event}
    (inv : State → Prop) (rank : State → Nat)
    (start : inv s)
    (step : ∀ t, inv t → Total tick t v m l ∨
      ∃ k u, Segment tick k t u ∧ frame u = frame t ∧ inv u ∧ rank u < rank t) :
    Total tick s v m l := by
  induction s using (measure rank).wf.induction with
  | h s ih =>
    rcases step s start with done | ⟨_,u,pre,fr,hu,lt⟩
    · exact done
    · exact pre.total fr (ih u lt hu)

/-- A general cutpoint rule allows temporary changes of sp inside a loop. -/
def Ensures (tick : Action) (s : State) (post : State → Prop) :=
  ∃ k t, drive tick 0 k s = .returned t ∧ post t

theorem byCutpoints {tick : Action} {s : State} {post : State → Prop}
    (inv : State → Prop) (rank : State → Nat) (start : inv s)
    (step : ∀ t, inv t → Ensures tick t post ∨
      ∃ k u, Segment tick k t u ∧ inv u ∧ rank u < rank t) :
    Ensures tick s post := by
  induction s using (measure rank).wf.induction with
  | h s ih =>
    rcases step s start with done | ⟨k,u,pre,hu,lt⟩
    · exact done
    · obtain ⟨n,t,ret,ok⟩ := ih u lt hu
      exact ⟨k+n,t,(pre n).trans ret,ok⟩

/-- Safety and frame conditions for a subregion within one concrete RAM. -/
def Region.contains (r : Region) (a n : Nat) :=
  r.base ≤ a ∧ a+n ≤ r.base+r.size ∧ r.base+r.size ≤ modulus

def Region.preserves (r : Region) (before after : State) :=
  before.memory.length = after.memory.length ∧
    ∀ a, (r.writable = false ∨ ¬ r.contains a 1) → before.memory[a]? = after.memory[a]?

theorem Region.trans {r : Region} {a b c : State} (h : r.preserves a b)
    (g : r.preserves b c) : r.preserves a c :=
  ⟨h.1.trans g.1, fun i hi => (h.2 i hi).trans (g.2 i hi)⟩

end RV2Lean

namespace RV2Lean
/-- The spill slot is writable RAM and reads back what was stored. The post
    image is explicit so nonzero bytes in a dead stack slot need not survive. -/
structure StackSlot (s : State) (a : Nat) (m : List Byte) : Prop where
  store : storeLE s a 4 0 = some {s with memory := m}
  load : loadLE {s with memory := m} a 4 = some 0

theorem StackSlot.spillAt {s : State} {a : Nat} {m : List Byte}
    (slot : StackSlot s a m) (t : State) (mem : t.memory = s.memory) :
    storeLE (next t) a 4 0 = some {next t with memory := m} := by
  have h := slot.store
  unfold storeLE at *
  split at h
  next ok =>
    rw [show (next t).memory = s.memory from mem, ite_eq_left ok]
    have e := congrArg State.memory (Option.some.inj h)
    exact congrArg (fun b => some {next t with memory := b}) e
  next => contradiction

theorem StackSlot.loadAt {s : State} {a : Nat} {m : List Byte}
    (slot : StackSlot s a m) (t : State) (mem : t.memory = m) :
    loadLE t a 4 = some 0 := by
  have h := slot.load
  unfold loadLE at *
  rw [mem]
  exact h

theorem shiftSP (x sz : Nat) (lower : sz ≤ x) (upper : x < modulus) :
    mask (mask (addImm x (-Int.ofNat sz))) = x - sz := by
  unfold addImm unsigned signed32 sext mask modulus
  unfold modulus at upper
  simp only [Int.ofNat_eq_natCast, Int.natCast_pow, Nat.mod_mod]
  split <;> omega

theorem raiseSP (x sz : Nat) (upper : x + sz < modulus) :
    mask (mask (addImm x (Int.ofNat sz))) = x + sz := by
  unfold addImm unsigned signed32 sext mask modulus
  unfold modulus at upper
  simp only [Int.ofNat_eq_natCast, Int.natCast_pow, Nat.mod_mod]
  split <;> omega

theorem stackAddr (t : State) (p off : Nat) (sp : read t 2 = p)
    (ok : p + off < modulus) : addr t 2 (Int.ofNat off) = p + off := by
  unfold addr
  rw [sp]
  unfold signed32 unsigned sext modulus
  unfold modulus at ok
  simp only [Int.ofNat_eq_natCast, Int.natCast_pow]
  split <;> omega
end RV2Lean
