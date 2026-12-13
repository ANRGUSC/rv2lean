import RV2Lean.Compressed
import RV2Lean.Loop

open Machine.RiscV
namespace RV2Lean

/-- A finite, fault-free return with the specified value, memory and trace.
The starting state's preserved registers must retain their values. -/
def Total (tick : Action) (s : State) (v : Nat) (m : List Byte) (log : List Event) : Prop :=
  ∃ n, observe (drive tick 0 n s) = some (v, frame s, m, log)

theorem onward {tick : Action} {s : State} {v : Nat} {m : List Byte} {log : List Event}
    (t : State) (step : ∀ n, drive tick 0 (n+1) s = drive tick 0 n t)
    (pres : frame t = frame s)
    (post : Total tick t v m log) : Total tick s v m log := by
  obtain ⟨n, h⟩ := post
  exact ⟨n+1, by rw [step n, h, pres]⟩

theorem Total.correct {rom : Image} {s : State} {v : Nat}
    (h : Total (machine rom) s v s.memory s.events) : Correct rom s v := by
  obtain ⟨n, r⟩ := h
  exact spec_of_observe r

def resume (s : State) (pc : Nat) := {s with pc := pc, trap := none, halted := false}

theorem read_lt (s : State) (r : Reg) : read s r < modulus := by
  unfold Machine.RiscV.read
  split
  · decide
  · exact Nat.mod_lt _ (by decide)

theorem read_mask (s : State) (r : Reg) : mask (read s r) = read s r :=
  Nat.mod_eq_of_lt (read_lt ..)

theorem add_one (x : Nat) : addImm x 1 = mask (x+1) := by
  unfold addImm signed32 unsigned sext mask modulus
  simp only [Int.ofNat_eq_natCast, Int.natCast_pow]
  split <;> omega

theorem add_zero (x : Nat) : addImm x 0 = mask x := by
  unfold addImm signed32 unsigned sext mask modulus
  simp only [Int.ofNat_eq_natCast, Int.natCast_pow]
  split <;> omega

theorem addr_zero (s : State) (r : Reg) : addr s r 0 = read s r :=
  (add_zero _).trans (read_mask s r)

def incByte (x : Byte) : Byte := ⟨(x.val+1)%256, by omega⟩
def bumpSum (xs : List Byte) : Nat := (xs.map fun x => (incByte x).val).sum
def bumpLog (p : Nat) : List Byte → List Event
  | [] => []
  | x :: xs => .load p 1 :: .store p 1 (x.val+1) :: bumpLog (p+1) xs

theorem load_head {s : State} {left tail : List Byte} {x : Byte}
    (mem : s.memory = left ++ x :: tail) (small : left.length < modulus) :
    loadLE s left.length 1 = some x.val := by
  have ok : left.length < s.memory.length := by simp [mem]
  have byte : s.memory[left.length]? = some x := by
    rw [mem, List.getElem?_append_right (by omega)]
    simp
  have eq : mask left.length = left.length := Nat.mod_eq_of_lt small
  unfold loadLE
  rw [show List.range 1 = [0] from rfl]
  simp only [List.all_cons, List.all_nil, eq, decide_eq_true ok, Bool.and_self, ite_true,
    List.map_cons, List.map_nil, byte, Option.getD_some, Nat.pow_zero, Nat.mul_one,
    List.sum_cons, List.sum_nil, Nat.add_zero]

theorem store_head {s : State} {left tail : List Byte} {x : Byte}
    (mem : s.memory = left ++ x :: tail) (small : left.length < modulus) :
    storeLE s left.length 1 (x.val+1) =
      some {s with memory := left ++ incByte x :: tail} := by
  have ok : left.length < s.memory.length := by simp [mem]
  have eq : mask left.length = left.length := Nat.mod_eq_of_lt small
  unfold storeLE
  rw [show List.range 1 = [0] from rfl]
  simp only [List.all_cons, List.all_nil, eq, decide_eq_true ok, Bool.and_self, ite_true,
    List.foldl_cons, List.foldl_nil, Nat.pow_zero, Nat.div_one, Nat.add_zero]
  rw [mem, List.set_append_right _ _ (by omega), Nat.sub_self]
  rfl

theorem byte_inc (x : Byte) : mask (mask (addImm x.val 1)) = x.val + 1 := by
  rw [add_one, mask_mask, mask_mask]
  exact Nat.mod_eq_of_lt (by unfold modulus; omega)

theorem narrow (x : Byte) : mask (mask ((x.val+1) &&& unsigned 255)) = (incByte x).val := by
  rw [mask_mask, show unsigned 255 = 2^8-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (by unfold modulus; omega)
end RV2Lean

namespace RV2Lean
/-- The compiler keeps 1-j in a second register, including at the wrap point. -/
theorem neg_index (j : Nat) (hj : j < modulus) :
    addImm (mask (modulus + 1 - j)) (-1) = mask (modulus - j) := by
  unfold addImm signed32 unsigned sext mask modulus
  unfold modulus at hj
  simp only [Int.ofNat_eq_natCast, Int.natCast_pow]
  split <;> omega

theorem remaining (j k : Nat) (h : j + k < modulus) :
    mask (j + k + mask (modulus - j)) = k := by
  unfold mask modulus
  unfold modulus at h
  omega

theorem sub_neg_index (x j : Nat) (hj : j < modulus) :
    mask (x + modulus - mask (modulus - j)) = mask (j + x) := by
  unfold mask modulus
  unfold modulus at hj
  omega

end RV2Lean

namespace RV2Lean
theorem stackBound (tail : List Byte) :
    (List.range 4).all (fun j => decide (mask (12+j) < (List.replicate 16 (0 : Byte) ++ tail).length)) = true := by
  rw [List.all_eq_true]
  intro i hi
  simp only [List.mem_range] at hi
  simp only [decide_eq_true_eq, List.length_append, List.length_replicate]
  unfold mask modulus
  omega

theorem reload (s : State) (tail : List Byte) (h : s.memory = List.replicate 16 0 ++ tail) :
    loadLE s 12 4 = some 0 := by
  unfold loadLE
  rw [h, stackBound, ite_eq_left rfl]
  simp [show List.range 4 = [0,1,2,3] from rfl, mask, modulus]

theorem spill (s : State) (tail : List Byte) (h : s.memory = List.replicate 16 0 ++ tail) :
    storeLE (next s) 12 4 0 = some (next s) := by
  unfold storeLE
  have h' : (next s).memory = List.replicate 16 0 ++ tail := h
  rw [h', stackBound, ite_eq_left rfl]
  have eq : (List.range 4).foldl (fun (m : List Byte) i => m.set (mask (12+i))
      ⟨(0 / 256^i) % 256, by omega⟩) (List.replicate 16 0 ++ tail) = (next s).memory := by
    rw [h']
    rfl
  rw [eq]
end RV2Lean
