import Correspondence

open Sail LeanRV32D.Functions Machine.RiscV
namespace Bridge
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable (s : State) (ss : CPU) (d a b : Reg) (hd : d ≠ 0)
    (ha : rX_bits (idx a) ss = .ok (bits s a) ss)
    (hb : rX_bits (idx b) ss = .ok (bits s b) ss)

theorem upper (i : BitVec 20) :
    sign_extend (m := 32) (i ++ 0#12) = BitVec.ofNat 32 (i.toNat * 4096) := by
  change BitVec.ofInt 32 ((i ++ 0#12) : BitVec 32).toInt = _
  rw [BitVec.ofInt_toInt]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append i (0#12)]
  simp [Nat.shiftLeft_eq]
  have := i.isLt
  omega

include hd in
theorem agree_lui (i : BitVec 20) :
    ∃ t, exec (.lui d i.toNat) s = some t ∧
      execute_UTYPE i (idx d) .LUI ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd]
  simp only [execute_UTYPE,bind,EStateM.bind,pure,EStateM.pure,upper,commit]

include hd in
theorem agree_auipc (i : BitVec 20)
    (pc : readReg Register.PC ss = .ok (BitVec.ofNat 32 s.pc) ss) :
    ∃ t, exec (.auipc d i.toNat) s = some t ∧
      execute_UTYPE i (idx d) .AUIPC ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd, BitVec.ofNat_add]
  simp only [execute_UTYPE,bind,EStateM.bind,pure,EStateM.pure,upper,commit,get_arch_pc,pc]

theorem sign_value (i : BitVec 12) : (sign_extend (m:=32) i).toInt = i.toInt := by
  change (i.signExtend 32).toInt = _
  exact BitVec.toInt_signExtend_of_le (by decide)

theorem zero_iff (s : State) (a : Reg) :
    signed32 (Machine.RiscV.read s a) = 0 ↔ Machine.RiscV.read s a = 0 := by
  constructor
  · intro h
    have e := signed_bits s a
    rw [h] at e
    rw [← view s a, ← e]
    rfl
  · intro h
    rw [h]
    rfl

theorem trunc32 (i : Int) : to_bits_truncate (l:=32) i = BitVec.ofInt 32 i := by
  apply BitVec.eq_of_toNat_eq
  simp [to_bits_truncate,get_slice_int]
  omega

theorem high32 (i : Int) :
    Sail.BitVec.extractLsb (to_bits_truncate (l:=64) i) 63 32 =
      BitVec.ofInt 32 (i / 2^32) := by
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.extractLsb,to_bits_truncate,get_slice_int, Nat.shiftRight_eq_div_pow]
  omega

theorem arithmetic (x : BitVec 32) (n : Nat) :
    shift_right_arith x n = BitVec.ofInt 32 (x.toInt / 2^n) := by
  have e := Int.shiftRight_eq_div_pow x.toInt n
  push_cast at e
  rw [← e, ← BitVec.sshiftRight_eq]
  ext j hj
  simp only [shift_right_arith, Sail.BitVec.extractLsb, Sail.BitVec.length, sign_extend,
    Sail.BitVec.signExtend, BitVec.extractLsb, BitVec.getElem_sshiftRight]
  simp
  have hi : j < (31 + (n : Int)).toNat - n + 1 := by omega
  have ht : n + j < (32 + (n : Int)).toNat := by omega
  rw [BitVec.getLsbD_signExtend]
  simp only [decide_eq_true hi,decide_eq_true ht,Bool.true_and]
  split <;> simp_all

theorem shift_count (i : BitVec 5) : ((0#1 ++ i) : BitVec 6).toNat = i.toNat := by
  rw [BitVec.toNat_append (0#1) i]
  simp

theorem count_cast (n : Nat) : ((n : Int) % 32).toNat = n % 32 := by omega

include hd ha hb in
theorem agree_slt :
    ∃ t, exec (.slt d a b) s = some t ∧
      execute_RTYPE (idx b) (idx a) (idx d) .SLT ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd]
  simp only [execute_RTYPE, bind, EStateM.bind, ha, hb, pure, EStateM.pure]
  apply congrArg (fun v => commit d v ss)
  simp [zopz0zI_s, signed_view, bool_to_bits, bool_bits_forwards]
  split <;> simp_all [zero_extend, Sail.BitVec.zeroExtend] <;> split <;> first | rfl | omega

include hd ha in
theorem agree_slti (i : BitVec 12) :
    ∃ t, exec (.slti d a i.toInt) s = some t ∧
      execute_ITYPE i (idx a) (idx d) .SLTI ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd]
  simp only [execute_ITYPE, bind, EStateM.bind, ha, pure, EStateM.pure]
  apply congrArg (fun v => commit d v ss)
  simp [zopz0zI_s, signed_view, sign_value, bool_to_bits, bool_bits_forwards]
  split <;> simp_all [zero_extend, Sail.BitVec.zeroExtend] <;> split <;> first | rfl | omega

include hd ha in
theorem agree_sltiu (i : BitVec 12) :
    ∃ t, exec (.sltiu d a i.toInt) s = some t ∧
      execute_ITYPE i (idx a) (idx d) .SLTIU ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd]
  simp only [execute_ITYPE, bind, EStateM.bind, ha, pure, EStateM.pure]
  apply congrArg (fun v => commit d v ss)
  simp [zopz0zI_u, Sail.BitVec.toNatInt, view, sign12, BitVec.toNat_ofInt, unsigned, modulus, bool_to_bits, bool_bits_forwards]
  split <;> simp_all [zero_extend, Sail.BitVec.zeroExtend] <;> split <;> first | rfl | omega

include hd ha in
theorem agree_slli (i : BitVec 5) :
    ∃ t, exec (.slli d a i.toNat) s = some t ∧
      execute_SHIFTIOP (0#1 ++ i) (idx a) (idx d) .SLLI ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd]
  simp only [execute_SHIFTIOP, bind, EStateM.bind, ha, pure, EStateM.pure]
  apply congrArg (fun v => commit d v ss)
  apply BitVec.eq_of_toNat_eq
  have small := i.isLt
  simp [shift_count, Nat.mod_eq_of_lt (show i.toNat < 32 from small), shift_bits_left, Sail.BitVec.extractLsb, LeanRV32D.Functions.log2_xlen, view, Nat.shiftLeft_eq]

include hd ha in
theorem agree_srli (i : BitVec 5) :
    ∃ t, exec (.srli d a i.toNat) s = some t ∧
      execute_SHIFTIOP (0#1 ++ i) (idx a) (idx d) .SRLI ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd]
  simp only [execute_SHIFTIOP, bind, EStateM.bind, ha, pure, EStateM.pure]
  apply congrArg (fun v => commit d v ss)
  apply BitVec.eq_of_toNat_eq
  have small := i.isLt
  simp [shift_count, Nat.mod_eq_of_lt (show i.toNat < 32 from small), shift_bits_right, Sail.BitVec.extractLsb, LeanRV32D.Functions.log2_xlen, view, Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (bound s a))).symm

include hd ha in
theorem agree_srai (i : BitVec 5) :
    ∃ t, exec (.srai d a i.toNat) s = some t ∧
      execute_SHIFTIOP (0#1 ++ i) (idx a) (idx d) .SRAI ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd]
  simp only [execute_SHIFTIOP, bind, EStateM.bind, ha, pure, EStateM.pure]
  apply congrArg (fun v => commit d v ss)
  rw [unsigned_bits]
  simp [shift_bits_right_arith, Sail.BitVec.extractLsb, LeanRV32D.Functions.log2_xlen, Sail.BitVec.toNatInt,
    arithmetic, signed_view, shift_count, Nat.mod_eq_of_lt (show i.toNat < 32 from i.isLt)]

include hd ha hb in
theorem agree_sra :
    ∃ t, exec (.sra d a b) s = some t ∧
      execute_RTYPE (idx b) (idx a) (idx d) .SRA ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd]
  simp only [execute_RTYPE, bind, EStateM.bind, ha, hb, pure, EStateM.pure]
  apply congrArg (fun v => commit d v ss)
  rw [unsigned_bits]
  simp [shift_bits_right_arith, Sail.BitVec.extractLsb, LeanRV32D.Functions.log2_xlen, Sail.BitVec.toNatInt,
    arithmetic, signed_view, view, count_cast]

include hd ha hb in
theorem agree_mulh :
    ∃ t, exec (.mulh d a b) s = some t ∧
      execute_MUL (idx b) (idx a) (idx d) ⟨.High, .Signed, .Signed⟩ ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd]
  simp only [execute_MUL, bind, EStateM.bind, ha, hb, pure, EStateM.pure]
  apply congrArg (fun v => commit d v ss)
  simp [mult_to_bits_half, LeanRV32D.Functions.xlen]
  rw [high32]
  rw [signed_view, signed_view, unsigned_bits]
  rfl

include hd ha hb in
theorem agree_mulhu :
    ∃ t, exec (.mulhu d a b) s = some t ∧
      execute_MUL (idx b) (idx a) (idx d) ⟨.High, .Unsigned, .Unsigned⟩ ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd]
  simp only [execute_MUL, bind, EStateM.bind, ha, hb, pure, EStateM.pure]
  apply congrArg (fun v => commit d v ss)
  simp [mult_to_bits_half, LeanRV32D.Functions.xlen]
  rw [high32]
  simp [Sail.BitVec.toNatInt, view, ← Int.natCast_mul]
  rfl

include hd ha hb in
theorem agree_mulhsu :
    ∃ t, exec (.mulhsu d a b) s = some t ∧
      execute_MUL (idx b) (idx a) (idx d) ⟨.High, .Signed, .Unsigned⟩ ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd]
  simp only [execute_MUL, bind, EStateM.bind, ha, hb, pure, EStateM.pure]
  apply congrArg (fun v => commit d v ss)
  simp [mult_to_bits_half, LeanRV32D.Functions.xlen]
  rw [high32]
  simp only [signed_view, unsigned_bits, Sail.BitVec.toNatInt, view]
  rfl

include hd ha hb in
theorem agree_divu :
    ∃ t, exec (.divu d a b) s = some t ∧
      execute_DIV (idx b) (idx a) (idx d) true ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd]
  simp only [execute_DIV, bind,EStateM.bind,ha,hb,pure,EStateM.pure]
  apply congrArg (fun v => commit d v ss)
  simp [trunc32,Sail.BitVec.toNatInt,view]
  split <;> rfl

include hd ha hb in
theorem agree_remu :
    ∃ t, exec (.remu d a b) s = some t ∧
      execute_REM (idx b) (idx a) (idx d) true ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd]
  simp only [execute_REM, bind,EStateM.bind,ha,hb,pure,EStateM.pure]
  apply congrArg (fun v => commit d v ss)
  simp [trunc32,Sail.BitVec.toNatInt,view]
  split <;> rfl

include hd ha hb in
theorem agree_rem :
    ∃ t, exec (.rem d a b) s = some t ∧
      execute_REM (idx b) (idx a) (idx d) false ss = commit d (bits t d) ss := by
  simp only [exec, execute_REM, bind,EStateM.bind,ha,hb,pure,EStateM.pure]
  simp [trunc32,signed_view,zero_iff]
  split <;> simp only [Option.some.injEq,exists_eq_left',written _ _ hd,unsigned_bits,signed_bits]
  all_goals rfl

include hd ha hb in
theorem agree_div :
    ∃ t, exec (.div d a b) s = some t ∧
      execute_DIV (idx b) (idx a) (idx d) false ss = commit d (bits t d) ss := by
  simp only [exec, execute_DIV, bind,EStateM.bind,ha,hb,pure,EStateM.pure]
  simp [trunc32,signed_view,zero_iff, LeanRV32D.Functions.xlen]
  split <;> simp only [Option.some.injEq,exists_eq_left',written _ _ hd,unsigned_bits]
  · rfl
  · have overflow (x : BitVec 32) (y : Int) (h : 2^31 ≤ x.toInt.tdiv y) :
        x.toInt.tdiv y = 2^31 := by
      have low := BitVec.le_toInt x
      have high := BitVec.toInt_lt (x:=x)
      have size := Int.natAbs_tdiv_le_natAbs x.toInt y
      omega
    rw [← signed_view s a]
    let q := (bits s a).toInt.tdiv (signed32 (Machine.RiscV.read s b))
    change commit d (BitVec.ofInt 32 (if LeanRV32D.Functions.not false = true ∧ 2^31 ≤ q
      then -2^31 else q)) ss = commit d (BitVec.ofInt 32 q) ss
    split
    · rename_i h
      have eq : q = 2^31 := overflow _ _ h.2
      rw [eq]
      rfl
    · rfl

/-- On a successful jump, Sail writes the preloaded link address.
On failure it forwards the jump result unchanged. -/
def linkAfter (d : Reg) (link target : Nat) : SailM ExecutionResult := do
  match ← jump_to (BitVec.ofNat 32 target) with
  | .Retire_Success () => commit d (BitVec.ofNat 32 link)
  | failure => pure failure

theorem agree_jal (i : BitVec 21)
    (pc : readReg Register.PC ss = .ok (BitVec.ofNat 32 s.pc) ss)
    (link : get_next_pc () ss = .ok (BitVec.ofNat 32 (s.pc+4)) ss)
    (aligned : unsigned (Int.ofNat s.pc + i.toInt) % 4 = 0) :
    ∃ t, exec (.jal d i.toInt) s = some t ∧
      (d ≠ 0 → bits t d = BitVec.ofNat 32 (s.pc+4)) ∧
      execute_JAL i (idx d) ss = linkAfter d (s.pc+4) t.pc ss := by
  have same : (write s d (s.pc+4)).pc = s.pc := by simp [write]; split <;> rfl
  simp only [exec,same,aligned,if_true,Option.some.injEq,exists_eq_left']
  constructor
  · intro nz
    exact written s d nz (s.pc+4)
  · simp only [execute_JAL,linkAfter,bind,EStateM.bind,pc,link,unsigned_bits,BitVec.ofInt_add]
    rfl

theorem clear_bit (x : BitVec 32) :
    Sail.BitVec.update x 0 0#1 = x &&& 0xfffffffe#32 := by
  change (0xfffffffe#32 &&& x) ||| 0#32 = _
  rw [BitVec.or_zero,BitVec.and_comm]

include ha in
theorem agree_jalr (i : BitVec 12) (cfg : Configured ss)
    (link : get_next_pc () ss = .ok (BitVec.ofNat 32 (s.pc+4)) ss)
    (aligned : (addr s a i.toInt &&& 0xfffffffe) % 4 = 0) :
    ∃ t, exec (.jalr d a i.toInt) s = some t ∧
      (d ≠ 0 → bits t d = BitVec.ofNat 32 (s.pc+4)) ∧
      execute_JALR i (idx a) (idx d) ss = linkAfter d (s.pc+4) t.pc ss := by
  simp only [exec,aligned,if_true,Option.some.injEq,exists_eq_left']
  constructor
  · intro nz
    exact written s d nz (s.pc+4)
  · simp only [execute_JALR,linkAfter,update_elp_state,landing_guard _ cfg,bind,EStateM.bind,
      pure,EStateM.pure,if_false,Bool.false_eq_true,ha,link,clear_bit,BitVec.ofNat_and,
      addr,unsigned_bits,BitVec.ofInt_add,signed_bits,sign12]
    rfl

/-- The local trap numbers are stop tags. They do not encode mcause.
Relate each to the corresponding exception request before trap handling. -/
def trapMatches (t : State) (r : ExecutionResult) : Prop :=
  match t.trap with
  | some 2 => r = .Trap (.Machine, .CTL_TRAP ⟨.E_M_EnvCall (), none, none⟩, BitVec.ofNat 32 t.pc)
  | some 3 => r = .Memory_Exception (.Virtaddr (BitVec.ofNat 32 t.pc), .E_Breakpoint .Brk_Software)
  | _ => False

theorem agree_ecall
    (pc : readReg Register.PC ss = .ok (BitVec.ofNat 32 s.pc) ss)
    (mode : readReg Register.cur_privilege ss = .ok Privilege.Machine ss) :
    ∃ t r, exec .ecall s = some t ∧ execute_ECALL () ss = .ok r ss ∧ trapMatches t r := by
  simp only [execute_ECALL,bind,EStateM.bind,pure,EStateM.pure,mode,pc]
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem agree_ebreak (pc : readReg Register.PC ss = .ok (BitVec.ofNat 32 s.pc) ss) :
    ∃ t r, exec .ebreak s = some t ∧ execute_EBREAK () ss = .ok r ss ∧ trapMatches t r := by
  simp only [execute_EBREAK,bind,EStateM.bind,pure,EStateM.pure,pc]
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- The sequential Sail barrier hook returns unit. The local trace retains
the original fence fields. No statement about concurrent ordering is made. -/
theorem agree_fence (fm pred succ : BitVec 4)
    (mode : readReg Register.cur_privilege ss = .ok Privilege.Machine ss) :
    exec (.fence fm.toNat pred.toNat succ.toNat) s =
      some {next s with events := s.events ++ [.fence fm.toNat pred.toNat succ.toNat]} ∧
    execute_FENCE fm pred succ (idx a) (idx d) ss = .ok RETIRE_SUCCESS ss := by
  refine ⟨rfl, ?_⟩
  simp only [execute_FENCE,is_fiom_active,mode,bind,EStateM.bind,pure,EStateM.pure]
  have classify : ∀ v : BitVec 2, v = 0#2 ∨ v = 1#2 ∨ v = 2#2 ∨ v = 3#2 := by decide
  rcases classify (Sail.BitVec.extractLsb (effective_fence_set pred false) 1 0) with hp|hp|hp|hp <;>
    rcases classify (Sail.BitVec.extractLsb (effective_fence_set succ false) 1 0) with hs|hs|hs|hs <;>
    rw [hp,hs] <;> rfl

end
open Lean
run_meta do
  -- Check that every mnemonic in the local model has a named effect
  -- lemma. The effect hypotheses and scope differ by instruction class.
  for op in rv32IMnemonics do
    let name := if op == "ADD" then ``add else Name.str `Bridge ("agree_" ++ op.toLower)
    let some (.thmInfo _) := (← getEnv).find? name |
      throwError "Missing instruction lemma {name}"
  let roots := [``upper,``agree_lui,``agree_auipc,``sign_value,``zero_iff,``trunc32,``high32,
    ``arithmetic,``shift_count,``count_cast,``agree_slt,``agree_slti,``agree_sltiu,``agree_slli,
    ``agree_srli,``agree_srai,``agree_sra,``agree_mulh,``agree_mulhu,``agree_mulhsu,``agree_divu,
    ``agree_remu,``agree_rem,``agree_div,``agree_jal,``clear_bit,``agree_jalr,
    ``agree_ecall,``agree_ebreak,``agree_fence]
  for name in roots do
    let ax ← collectAxioms name
    unless ax.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected dependency for {name} in {ax}"
  logInfo m!"{rv32IMnemonics.length} named effects present. Audited {roots.length} additional proofs."
end Bridge
