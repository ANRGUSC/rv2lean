import Lean
import LeanRV32D.InstsEnd
import Machine.RiscV.Model.Specification
open Sail LeanRV32D.Functions Machine.RiscV
namespace Bridge
noncomputable section
abbrev CPU := PreSail.SequentialState RegisterType trivialChoiceSource
def idx (r : Reg) : regidx := .Regidx (BitVec.ofNat 5 r.val)
def bits (s : State) (r : Reg) := BitVec.ofNat 32 (Machine.RiscV.read s r)
theorem written (s : State) (d : Reg) (hd : d ≠ 0) (v : Nat) :
    bits (next (write s d v)) d = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp [bits, Machine.RiscV.read, write, next, hd, mask, modulus]
def commit (d : Reg) (v : BitVec 32) : SailM ExecutionResult := do
  wX_bits (idx d) v
  pure RETIRE_SUCCESS

variable (s : State) (ss : CPU) (d a b : Reg) (hd : d ≠ 0)
    (ha : rX_bits (idx a) ss = .ok (bits s a) ss)
    (hb : rX_bits (idx b) ss = .ok (bits s b) ss)
include hd ha hb in
theorem add :
    ∃ t, exec (.add d a b) s = some t ∧
      execute_RTYPE (idx b) (idx a) (idx d) .ADD ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd, BitVec.ofNat_add]
  simp only [execute_RTYPE, bind, EStateM.bind, ha, hb, pure, EStateM.pure, commit]
  rfl

theorem bound (s : State) (a : Reg) : Machine.RiscV.read s a < 2^32 := by
  unfold Machine.RiscV.read
  split
  · decide
  · exact Nat.mod_lt _ (by decide)

theorem view (s : State) (r : Reg) : (bits s r).toNat = Machine.RiscV.read s r :=
  Nat.mod_eq_of_lt (bound s r)

include hd ha hb in
theorem agree_and :
    ∃ t, exec (.and d a b) s = some t ∧
      execute_RTYPE (idx b) (idx a) (idx d) .AND ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd, BitVec.ofNat_and]
  simp only [execute_RTYPE, bind, EStateM.bind, ha, hb, pure, EStateM.pure, commit]
  rfl

include hd ha hb in
theorem agree_or :
    ∃ t, exec (.or d a b) s = some t ∧
      execute_RTYPE (idx b) (idx a) (idx d) .OR ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd, BitVec.ofNat_or]
  simp only [execute_RTYPE, bind, EStateM.bind, ha, hb, pure, EStateM.pure, commit]
  rfl

include hd ha hb in
theorem agree_xor :
    ∃ t, exec (.xor d a b) s = some t ∧
      execute_RTYPE (idx b) (idx a) (idx d) .XOR ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd, BitVec.ofNat_xor]
  simp only [execute_RTYPE, bind, EStateM.bind, ha, hb, pure, EStateM.pure, commit]
  rfl

include hd ha hb in
theorem agree_sub :
    ∃ t, exec (.sub d a b) s = some t ∧
      execute_RTYPE (idx b) (idx a) (idx d) .SUB ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd]
  simp only [execute_RTYPE, bind, EStateM.bind, ha, hb, pure, EStateM.pure]
  apply congrArg (fun v => commit d v ss)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, view, view, BitVec.toNat_ofNat]
  have := bound s b
  unfold modulus
  rw [Nat.add_comm (Machine.RiscV.read s a), Nat.sub_add_comm (Nat.le_of_lt this)]

include hd ha hb in
theorem agree_sll :
    ∃ t, exec (.sll d a b) s = some t ∧
      execute_RTYPE (idx b) (idx a) (idx d) .SLL ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd]
  simp only [execute_RTYPE, bind, EStateM.bind, ha, hb, pure, EStateM.pure]
  apply congrArg (fun v => commit d v ss)
  apply BitVec.eq_of_toNat_eq
  simp [shift_bits_left, Sail.BitVec.extractLsb, LeanRV32D.Functions.log2_xlen, view, Nat.shiftLeft_eq]

include hd ha hb in
theorem agree_srl :
    ∃ t, exec (.srl d a b) s = some t ∧
      execute_RTYPE (idx b) (idx a) (idx d) .SRL ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd]
  simp only [execute_RTYPE, bind, EStateM.bind, ha, hb, pure, EStateM.pure]
  apply congrArg (fun v => commit d v ss)
  apply BitVec.eq_of_toNat_eq
  simp [shift_bits_right, Sail.BitVec.extractLsb, LeanRV32D.Functions.log2_xlen, view, Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (bound s a))).symm

include hd ha hb in
theorem agree_sltu :
    ∃ t, exec (.sltu d a b) s = some t ∧
      execute_RTYPE (idx b) (idx a) (idx d) .SLTU ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd]
  simp only [execute_RTYPE, bind, EStateM.bind, ha, hb, pure, EStateM.pure]
  apply congrArg (fun v => commit d v ss)
  apply BitVec.eq_of_toNat_eq
  simp [view, zopz0zI_u, Sail.BitVec.toNatInt, bool_to_bits, bool_bits_forwards]
  split <;> simp_all [zero_extend, Sail.BitVec.zeroExtend]
  rename_i hbnd
  rw [if_neg (Nat.not_lt_of_ge hbnd)]

include hd ha hb in
theorem agree_mul :
    ∃ t, exec (.mul d a b) s = some t ∧
      execute_MUL (idx b) (idx a) (idx d) ⟨.Low, .Signed, .Signed⟩ ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd]
  simp only [execute_MUL, bind, EStateM.bind, ha, hb, pure, EStateM.pure]
  apply congrArg (fun v => commit d v ss)
  rw [BitVec.ofNat_mul]
  change _ = bits s a * bits s b
  simp [mult_to_bits_half, to_bits_truncate, get_slice_int, Sail.BitVec.extractLsb, LeanRV32D.Functions.xlen]
  have low (i : Int) : BitVec.extractLsb 31 0 (BitVec.extractLsb' 0 64 (BitVec.ofInt 65 i)) = BitVec.ofInt 32 i := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb]
    omega
  rw [low, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

end
open Lean
run_meta do
  let roots := [``add, ``agree_and, ``agree_or, ``agree_xor, ``agree_sub,
    ``agree_sll, ``agree_srl, ``agree_sltu, ``agree_mul]
  for n in roots do
    let axioms ← collectAxioms n
    unless axioms.all (fun ax => [``propext, ``Classical.choice, ``Quot.sound].contains ax) do
      throwError "Unexpected dependency for {n} in {axioms}"
    logInfo m!"{n} uses {axioms}"
end Bridge
