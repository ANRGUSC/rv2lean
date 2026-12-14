import RV2Lean.Memory
import RV2Lean.Total
import RV2Lean.Reduction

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

theorem byCutpointsWF {α : Type} [order : WellFoundedRelation α]
    {tick : Action} {s : State} {post : State → Prop}
    (inv : State → Prop) (rank : State → α) (start : inv s)
    (step : ∀ t, inv t → Ensures tick t post ∨
      ∃ k u, Segment tick k t u ∧ inv u ∧ order.rel (rank u) (rank t)) :
    Ensures tick s post := by
  induction s using (InvImage.wf rank order.wf).induction with
  | h s ih =>
    rcases step s start with done | ⟨k,u,pre,hu,lt⟩
    · exact done
    · obtain ⟨n,t,ret,ok⟩ := ih u lt hu
      exact ⟨k+n,t,(pre n).trans ret,ok⟩

theorem byCutpoints {tick : Action} {s : State} {post : State → Prop}
    (inv : State → Prop) (rank : State → Nat) (start : inv s)
    (step : ∀ t, inv t → Ensures tick t post ∨
      ∃ k u, Segment tick k t u ∧ inv u ∧ rank u < rank t) :
    Ensures tick s post := by
  exact byCutpointsWF inv rank start step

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

namespace RV2Lean

theorem addr_prev (s : State) (r : Reg) (p : Nat) (h : read s r = p+1) :
    addr s r (-1) = p := by
  have lt := read_lt s r
  rw [h] at lt
  change addImm (read s r) (-1) = p
  rw [h, decrement lt]

theorem store_narrow {s : State} {left tail : List Byte} {x : Byte}
    (mem : s.memory = left ++ x :: tail) (small : left.length < modulus) :
    storeLE s left.length 1 (incByte x).val =
      some {s with memory := left ++ incByte x :: tail} := by
  have h := store_head (s := s) (x := x) mem small
  unfold storeLE at *
  simp only [List.range_succ, List.range_zero,List.nil_append,List.foldl_cons,
    List.foldl_nil,Nat.pow_zero,Nat.div_one,incByte,Nat.mod_mod] at *
  exact h

/-- Keep the kernel from normalizing an entire symbolic register file each
    time it has to check a frame condition. -/
theorem volatile_write (s : State) (rd : Reg) (value : Nat)
    (ok : rd ∉ ([2,3,4,8,9,18,19,20,21,22,23,24,25,26,27] : List Reg)) :
    frame (next (write s rd value)) = frame s := by
  unfold frame
  apply List.map_congr_left
  intro r member
  have different : r ≠ rd := by rintro rfl; contradiction
  by_cases zero : rd = 0
  · simp [write,zero,next,Machine.RiscV.read]
  · simp [write,zero,next,Machine.RiscV.read,different]
end RV2Lean

namespace RV2Lean
/-- Transport a value through the epilogue without reducing the saved
    arithmetic expression in the kernel. -/
theorem read_after_other_write (s t : State) (d : Reg) (v : Nat) (r : Reg)
    (diff : r ≠ d) (eq : t.regs = (write s d v).regs) :
    read t r = read s r := by
  unfold Machine.RiscV.read
  rw [eq]
  by_cases h : d = 0 <;> simp [write,h,diff]
theorem read_same_regs (s t : State) (r : Reg) (eq : t.regs = s.regs) :
    read t r = read s r := by simp [Machine.RiscV.read, eq]

theorem frame_regs (s t : State) (eq : s.regs = t.regs) : frame s = frame t := by
  simp [frame, Machine.RiscV.read,eq]
end RV2Lean

namespace RV2Lean
theorem store_step (t : State) (a r : Reg) (off : Int) (p v : Nat) (m : List Byte)
    (addrEq : addr t a off = p) (value : read t r = v)
    (ok : storeLE (next t) p 1 v = some {next t with memory := m}) :
    storeResult t (addr t a off) 1 (read t r) =
      some {next t with memory := m, events := t.events ++ [Event.store p 1 v]} := by
  rw [addrEq,value]
  unfold storeResult
  rw [ok]
  rfl
end RV2Lean

namespace RV2Lean
open Stride

private theorem packWord (v : Nat) : v % 256 + (v / 256 % 256 * 256 + (v / 256 ^ 2 % 256 * 256^2 + v / 256 ^ 3 % 256 * 256^3)) = mask v := by
  have join (a : Nat) : v % (a*256) = v % a + (v/a%256)*a :=
    Nat.mod_mul.trans (congrArg (v % a + ·) (Nat.mul_comm a _))
  have h : v % (((256*256)*256)*256) = v%256 + (v/256%256*256 +
      (v/(256*256)%256*(256*256) + v/(256*256*256)%256*(256*256*256))) := by
    rw [join (256*256*256), join (256*256), join 256]
    simp only [Nat.add_assoc]
  simp only [mask,modulus,show 2^32 = 4294967296 from rfl,
    show 256^2 = 65536 from rfl,show 256^3 = 16777216 from rfl]
  simp only [show 256*256 = 65536 from rfl,show 65536*256 = 16777216 from rfl,
    show 16777216*256 = 4294967296 from rfl] at h
  exact h.symm

private theorem fourSum (f : Nat → Nat) :
    ((List.range 4).map f).sum = f 0 + (f 1 + (f 2 + f 3)) := by
  simp only [show List.range 4 = [0,1,2,3] from rfl,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero]

private theorem readFour (m : List Byte) (p : Nat) (ok : Fits m.length 4 p) (f : Nat → Byte) :
    Stride.fetch ((List.range 4).foldl (fun acc i => acc.set (mask (p+i)) (f i)) m) p 4 =
      (f 0).val + ((f 1).val * 256 + ((f 2).val * 256^2 + (f 3).val * 256^3)) := by
  unfold Fits at ok
  have at0 : mask p = p := Nat.mod_eq_of_lt (by omega)
  have at1 : mask (p+1) = p+1 := Nat.mod_eq_of_lt (by omega)
  have at2 : mask (p+2) = p+2 := Nat.mod_eq_of_lt (by omega)
  have at3 : mask (p+3) = p+3 := Nat.mod_eq_of_lt (by omega)
  have get (j : Nat) (hj : j ∈ List.range 4) :
      (((List.range 4).foldl (fun (acc : List Byte) i =>
        acc.set (mask (p+i)) (f i)) m)[mask (p+j)]?).getD 0 = f j := by
    rw [List.mem_range] at hj
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;>
      simp [show List.range 4 = [0,1,2,3] from rfl,at0,at1,at2,at3,
        show p < m.length by omega,show p+1 < m.length by omega,
        show p+2 < m.length by omega,show p+3 < m.length by omega]
  unfold Stride.fetch
  refine Eq.trans (b := ((List.range 4).map (fun j => (f j).val * 256^j)).sum) ?_ ?_
  · apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    rw [get j hj]
  · rw [fourSum]
    simp only [Nat.pow_zero,Nat.pow_one,Nat.mul_one]

/-- Reading a saved word reconstructs its low 32 bits, little endian. -/
theorem StackSlot.restore (m : List Byte) (p v : Nat) (ok : Fits m.length 4 p) :
    Stride.fetch (put m p 4 v) p 4 = mask v := by
  let f (i : Nat) : Byte := ⟨v / 256^i % 256, by omega⟩
  refine (readFour m p ok f).trans ?_
  simp only [f,Nat.pow_zero,Nat.pow_one,Nat.div_one]
  exact packWord v

/-- A spill preserves each byte outside its slot. -/
theorem StackSlot.outside (m : List Byte) (p v i : Nat) (ok : Fits m.length 4 p)
    (away : i < p ∨ p+4 ≤ i) :
    (put m p 4 v)[i]? = m[i]? := by
  apply get_put
  intro j hj
  unfold Fits at ok
  rw [mask,Nat.mod_eq_of_lt (by omega)]
  omega

/-- The value saved in an earlier slot survives a later, disjoint spill. -/
theorem StackSlot.disjoint (m : List Byte) (p v q : Nat)
    (ok : Fits m.length 4 p) (limit : q + 4 ≤ modulus) (away : q+4 ≤ p ∨ p+4 ≤ q) :
    Stride.fetch (put m p 4 v) q 4 = Stride.fetch m q 4 := by
  unfold Stride.fetch
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  have small : mask (q+j) = q+j := Nat.mod_eq_of_lt (by omega)
  rw [small,StackSlot.outside _ _ _ _ ok (by omega)]

/-- A checked range suffices for the private return-address slot.
The caller stores the harness's zero continuation. -/
theorem StackSlot.of_fits (s : State) (p : Nat) (ok : Fits s.memory.length 4 p) :
    StackSlot s p (put s.memory p 4 0) := by
  refine ⟨put_ok _ _ _ _ _ rfl ok, ?_⟩
  have inside : Fits (put s.memory p 4 0).length 4 p := by rw [length_put]; exact ok
  rw [fetch_ok _ _ _ _ rfl inside]
  rw [StackSlot.restore _ _ _ ok]
  rfl

/-- Memory outside the four saved bytes is unaffected, including the rest
of the allocated frame and any disjoint data regions. -/
theorem StackSlot.frame (s : State) (p i : Nat) (ok : Fits s.memory.length 4 p)
    (away : i < p ∨ p+4 ≤ i) :
    (put s.memory p 4 0)[i]? = s.memory[i]? := by
  exact StackSlot.outside _ _ _ _ ok away
end RV2Lean
