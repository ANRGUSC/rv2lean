import Lean
import LeanRV32D.InstsEnd
import Machine.RiscV.Decode.Decode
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

theorem unsigned_bits (i : Int) : BitVec.ofNat 32 (unsigned i) = BitVec.ofInt 32 i := by
  apply BitVec.eq_of_toNat_eq
  simp [unsigned,modulus]
  omega

theorem signed_bits (s : State) (a : Reg) :
    BitVec.ofInt 32 (signed32 (Machine.RiscV.read s a)) = bits s a := by
  have h := bound s a
  apply BitVec.eq_of_toNat_eq
  simp [bits,signed32,sext]
  split <;> omega

theorem sign12 (i : BitVec 12) : sign_extend (m:=32) i = BitVec.ofInt 32 i.toInt := by
  rfl

include hd ha in
theorem agree_addi (i : BitVec 12) :
    ∃ t, exec (.addi d a i.toInt) s = some t ∧
      execute_ITYPE i (idx a) (idx d) .ADDI ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd, unsigned_bits, BitVec.ofInt_add, signed_bits]
  simp only [execute_ITYPE, bind, EStateM.bind, ha, pure, EStateM.pure, commit,sign12]

include hd ha in
theorem agree_andi (i : BitVec 12) :
    ∃ t, exec (.andi d a i.toInt) s = some t ∧
      execute_ITYPE i (idx a) (idx d) .ANDI ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd, BitVec.ofNat_and, unsigned_bits]
  simp only [execute_ITYPE, bind, EStateM.bind, ha, pure, EStateM.pure, commit,sign12]

  rfl

include hd ha in
theorem agree_ori (i : BitVec 12) :
    ∃ t, exec (.ori d a i.toInt) s = some t ∧
      execute_ITYPE i (idx a) (idx d) .ORI ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd, BitVec.ofNat_or, unsigned_bits]
  simp only [execute_ITYPE, bind, EStateM.bind, ha, pure, EStateM.pure, commit,sign12]

  rfl

include hd ha in
theorem agree_xori (i : BitVec 12) :
    ∃ t, exec (.xori d a i.toInt) s = some t ∧
      execute_ITYPE i (idx a) (idx d) .XORI ss = commit d (bits t d) ss := by
  refine ⟨_, rfl, ?_⟩
  rw [written _ _ hd, BitVec.ofNat_xor, unsigned_bits]
  simp only [execute_ITYPE, bind, EStateM.bind, ha, pure, EStateM.pure, commit,sign12]

  rfl

theorem reg_decode (r : Reg) (cpu : CPU) :
    encdec_reg_backwards (BitVec.ofNat 5 r.val) cpu = .ok (idx r) cpu := by
  simp [encdec_reg_backwards, LeanRV32D.Functions.base_E_enabled, Sail.BitVec.extractLsb,LeanRV32D.Functions.regidx_bit_width,idx]
  rfl

theorem branch_field (cpu : CPU) :
    encdec_bop_backwards 0#3 cpu = .ok .BEQ cpu ∧
    encdec_bop_backwards 1#3 cpu = .ok .BNE cpu ∧
    encdec_bop_backwards 4#3 cpu = .ok .BLT cpu ∧
    encdec_bop_backwards 5#3 cpu = .ok .BGE cpu ∧
    encdec_bop_backwards 6#3 cpu = .ok .BLTU cpu ∧
    encdec_bop_backwards 7#3 cpu = .ok .BGEU cpu := by
  repeat' first | constructor | rfl

include ha hb in
theorem agree_beq (imm : BitVec 13)
    (pc : readReg Register.PC ss = .ok (BitVec.ofNat 32 s.pc) ss)
    (aligned : unsigned (Int.ofNat s.pc + imm.toInt) % 4 = 0) :
    ∃ t, exec (.beq a b imm.toInt) s = some t ∧
      execute_BTYPE imm (idx b) (idx a) .BEQ ss =
        if Machine.RiscV.read s a = Machine.RiscV.read s b then
          jump_to (BitVec.ofNat 32 t.pc) ss else .ok RETIRE_SUCCESS ss := by
  refine ⟨_, rfl, ?_⟩
  have eq : (bits s a == bits s b) = true ↔ Machine.RiscV.read s a = Machine.RiscV.read s b := by
    rw [beq_iff_eq, ← BitVec.toNat_inj, view, view]
  simp only [execute_BTYPE,bind,EStateM.bind,ha,hb,pure,EStateM.pure,eq]
  split
  · simp only [ EStateM.bind,pc,branchOrTrap, aligned, if_true,unsigned_bits,BitVec.ofInt_add]
    rfl
  · rfl

include hd in
theorem agree_lw (i : BitVec 12) (v : Nat) (after : CPU)
    (mem : loadLE s (addr s a i.toInt) 4 = some v)
    (bus : vmem_read (idx a) (sign_extend (m:=32) i) 4 (.Load ()) false false false ss =
      .ok (.Ok (BitVec.ofNat 32 v)) after) :
    ∃ t, exec (.lw d a i.toInt) s = some t ∧
      execute_LOAD i (idx a) (idx d) false 4 ss = commit d (bits t d) after := by
  simp only [exec,loadResult,mem,Option.some.injEq,exists_eq_left']
  have rd := written s d hd v
  change _ = commit d (bits (next (write s d v)) d) after
  rw [rd]
  simp only [execute_LOAD,Sail.assert,PreSail.assert,show (4 ≤b LeanRV32D.Functions.xlen_bytes) = true by rfl,if_true,bind,EStateM.bind,pure,EStateM.pure,bus,commit]
  have e (w : BitVec 32) : extend_value false w = w := by
    change BitVec.ofInt 32 w.toInt = _
    exact BitVec.ofInt_toInt
  rw [e]

include hb in
theorem agree_sw (i : BitVec 12) (t : State) (after : CPU) (result : Bool)
    (mem : storeLE (next s) (addr s a i.toInt) 4 (Machine.RiscV.read s b) = some t)
    (bus : vmem_write (idx a) (sign_extend (m:=32) i) 4 (bits s b) (.Store ())
      false false false ss = .ok (.Ok result) after) :
    exec (.sw a b i.toInt) s = some {t with events := t.events ++
        [.store (addr s a i.toInt) 4 (Machine.RiscV.read s b)]} ∧
      execute_STORE i (idx b) (idx a) 4 ss = .ok RETIRE_SUCCESS after := by
  constructor
  · simp [exec,storeResult,mem]
  · simp only [execute_STORE,Sail.assert,PreSail.assert,show (4 ≤b LeanRV32D.Functions.xlen_bytes) = true by rfl,if_true,bind,EStateM.bind,pure,EStateM.pure,hb]
    have e : BitVec.setWidth (8 * 4) (Sail.BitVec.extractLsb (bits s b) ((↑(4:Nat):Int) * 8 - 1).toNat 0) = bits s b := by
      change BitVec.setWidth 32 (BitVec.extractLsb 31 0 (bits s b)) = _
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.extractLsb]
    simp only [e, bus]
    rfl

theorem decode_immediate (w : BitVec 32) :
    iImm w.toNat = (BitVec.extractLsb 31 20 w).toInt := by
  simp [iImm,signedImm,sext,Machine.RiscV.bits,BitVec.toInt,BitVec.extractLsb,Nat.shiftRight_eq_div_pow]
  split <;> split <;> omega

/-- One word, including Sail's extension-sensitive decoder. Retirement is
    distinct from the platform's fetch and next-PC bookkeeping. -/
def retireWord (w : Nat) : SailM ExecutionResult := do
  let inst ← encdec_backwards (BitVec.ofNat 32 w)
  execute inst

/- Reduce only the active path of Sail's generated decoder. Each query
is replaced by a proved equality via congruence. The kernel checks the
whole term, including all reductions over the original decoder. -/
section
open Lean Meta Elab Tactic
set_option maxRecDepth 65000
set_option maxHeartbeats 4000000
private partial def queryStep (v : Expr) (hs : List Expr) (stop : List Name) : MetaM (Expr × Expr) := do
  let x ← withCanUnfoldPred (fun _ i => pure (!stop.contains i.name)) (whnf v)
  let args := x.getAppArgs
  if x.isAppOf `EStateM.bind.match_1 then
    let (new, eq) ← queryStep args[4]! hs stop
    let ty ← inferType args[4]!
    let fn := mkLambda `query .default ty (mkAppN x.getAppFn (args.set! 4 (mkBVar 0)))
    return (mkApp fn new, ← mkCongrArg fn eq)
  for h in hs do
    let some (_,l,r) := (← whnf (← inferType h)).eq? | continue
    if ← isDefEq x l then return (r,h)
  throwError "expected a proved decoder query, got {x.getAppFn} on {args[0]!}"
elab "sailQuery " "[" hs:ident+ "]" : tactic => withMainContext do
  let tgt ← whnf (← getMainTarget)
  let some (_,l,r) := tgt.eq? | throwError "expected equality {tgt}"
  let hyps ← hs.toList.mapM fun h => return mkFVar (← getFVarId h)
  -- Stop before unfolding the supplied queries, including symbolic field decoders.
  let stop ← hyps.mapM fun h => do
    let some (_,lhs,_) := (← whnf (← inferType h)).eq? | throwError "expected query equality"
    let some name := lhs.getAppFn.constName? | throwError "expected a named query"
    pure name
  let (new,p) ← queryStep l hyps stop
  let g ← mkFreshExprSyntheticOpaqueMVar (← mkEq new r)
  (← getMainGoal).assign (← mkEqTrans p g)
  replaceMainGoal [g.mvarId!]

theorem pause_guard (s : CPU) : currentlyEnabled .Ext_Zihintpause s = .ok true s := by
  rw [currentlyEnabled,hartSupports]
  rfl

structure Configured (s : CPU) : Prop where
  mode : readReg Register.cur_privilege s = .ok Privilege.Machine s
  security : ∃ v, readReg Register.mseccfg s = .ok v s

theorem landing_guard (s : CPU) (cfg : Configured s) :
    currentlyEnabled .Ext_Zicfilp s = .ok false s := by
  obtain ⟨sec,hsec⟩ := cfg.security
  rw [currentlyEnabled,currentlyEnabled]
  simp only [bind,EStateM.bind,cfg.mode,pure,EStateM.pure]
  rw [get_xLPE]
  simp only [bind,EStateM.bind,hsec,pure,EStateM.pure]
  rw [hartSupports,hartSupports]
  rfl

theorem decode_add (s : CPU) (cfg : Configured s) :
    encdec_backwards 0x00b50533#32 s = .ok (.RTYPE (idx 11, idx 10, idx 10, .ADD)) s := by
  have hp := pause_guard s
  have hl := landing_guard s cfg
  sailQuery [hp]
  sailQuery [hl]
  rfl

theorem decode_test (s : CPU) (cfg : Configured s) :
    encdec_backwards 0x00a5e463#32 s = .ok (.BTYPE (8#13, idx 10, idx 11, .BLTU)) s := by
  have hp := pause_guard s
  have hl := landing_guard s cfg
  sailQuery [hp]
  sailQuery [hl]
  rfl

theorem decode_move (s : CPU) (cfg : Configured s) :
    encdec_backwards 0x00058513#32 s = .ok (.ITYPE (0#12, idx 11, idx 10, .ADDI)) s := by
  have hp := pause_guard s
  have hl := landing_guard s cfg
  sailQuery [hp]
  sailQuery [hl]
  rfl

theorem decode_return (s : CPU) (cfg : Configured s) :
    encdec_backwards 0x00008067#32 s = .ok (.JALR (0#12, idx 1, idx 0)) s := by
  have hp := pause_guard s
  have hl := landing_guard s cfg
  sailQuery [hp]
  sailQuery [hl]
  rfl
end

theorem add_word (s : State) (cpu : CPU)
    (lhs : rX_bits (idx 10) cpu = .ok (bits s 10) cpu)
    (rhs : rX_bits (idx 11) cpu = .ok (bits s 11) cpu)
    (cfg : Configured cpu) :
    ∃ t, (decode 0x00b50533).bind (fun i => exec i s) = some t ∧
      retireWord 0x00b50533 cpu = commit 10 (bits t 10) cpu := by
  obtain ⟨t,ok,h⟩ := add s cpu 10 10 11 (by decide) lhs rhs
  refine ⟨t, ?_, ?_⟩
  · rw [show decode 0x00b50533 = some (.add 10 10 11) by decide +kernel]
    exact ok
  · simp only [retireWord,bind,EStateM.bind,decode_add cpu cfg]
    exact h

/-- A trace records only successful instructions. The platform supplies fetch,
    privilege and PC updates. The two machines must consume the same words. -/
def trace {α : Type} (step : Nat → α → Option α) : List Nat → α → Option α
  | [], s => some s
  | w::ws, s => (step w s).bind (trace step ws)

def localStep (w : Nat) (s : State) : Option State := do
  guard (!s.halted && s.trap.isNone && s.pc % 4 == 0 && w < modulus)
  let i ← decode w
  let t ← exec i s
  guard t.trap.isNone
  return t

def sailStep (finish : CPU → Option CPU) (w : Nat) (cpu : CPU) : Option CPU :=
  match retireWord w cpu with
  | .ok (.Retire_Success _) cpu' => finish cpu'
  | _ => none

/-- Conditional composition. Clients must prove the simulation relation is
    preserved at *every* reachable instruction, including all memory effects. -/
theorem trace_refines (finish : CPU → Option CPU) (R : State → CPU → Prop)
    (words : List Nat)
    (each : ∀ w ∈ words, ∀ s t c, R s c → localStep w s = some t →
       ∃ c', sailStep finish w c = some c' ∧ R t c')
    (s t : State) (c : CPU) (start : R s c) (done : trace localStep words s = some t) :
    ∃ c', trace (sailStep finish) words c = some c' ∧ R t c' := by
  induction words generalizing s c with
  | nil =>
    simp only [trace, Option.some.injEq] at done
    exact ⟨c,rfl,done ▸ start⟩
  | cons w ws ih =>
    cases h : localStep w s with
    | none => simp [trace,h] at done
    | some mid =>
      obtain ⟨d,hd,midR⟩ := each w (by simp) s mid c start h
      simp only [trace,h,Option.bind_some] at done
      simp only [trace,hd,Option.bind_some]
      exact ih (fun x hx => each x (by simp [hx])) mid d midR done

include ha hb in
theorem agree_bne (imm : BitVec 13)
    (pc : readReg Register.PC ss = .ok (BitVec.ofNat 32 s.pc) ss)
    (aligned : unsigned (Int.ofNat s.pc + imm.toInt) % 4 = 0) :
    ∃ t, exec (.bne a b imm.toInt) s = some t ∧
      execute_BTYPE imm (idx b) (idx a) .BNE ss =
        if Machine.RiscV.read s a ≠ Machine.RiscV.read s b then
          jump_to (BitVec.ofNat 32 t.pc) ss else .ok RETIRE_SUCCESS ss := by
  refine ⟨_, rfl, ?_⟩
  have eq : (bits s a == bits s b) = true ↔ Machine.RiscV.read s a = Machine.RiscV.read s b := by
    rw [beq_iff_eq, ← BitVec.toNat_inj, view, view]
  have ne : (bits s a != bits s b) = true ↔ Machine.RiscV.read s a ≠ Machine.RiscV.read s b := by
    simp [bne, ← eq]
  simp only [execute_BTYPE,bind,EStateM.bind,ha,hb,pure,EStateM.pure,ne]
  split
  · simp only [ EStateM.bind,pc,branchOrTrap, aligned, if_true,unsigned_bits,BitVec.ofInt_add]
    rfl
  · rfl


include hd in
theorem agree_lbu (i : BitVec 12) (v : BitVec 8) (after : CPU)
    (mem : loadLE s (addr s a i.toInt) 1 = some v.toNat)
    (bus : vmem_read (idx a) (sign_extend (m:=32) i) 1 (.Load ()) false false false ss =
      .ok (.Ok v) after) :
    ∃ t, exec (.lbu d a i.toInt) s = some t ∧
      execute_LOAD i (idx a) (idx d) true 1 ss = commit d (bits t d) after := by
  simp only [exec,loadResult,mem,Option.some.injEq,exists_eq_left']
  change _ = commit d (bits (next (write s d v.toNat)) d) after
  rw [written _ _ hd]
  have ext : extend_value true v = BitVec.ofNat 32 v.toNat := by
    change BitVec.setWidth 32 v = _
    apply BitVec.eq_of_toNat_eq
    simp
  simp only [execute_LOAD,Sail.assert,PreSail.assert,
    show (1 ≤b LeanRV32D.Functions.xlen_bytes) = true by rfl,if_true,bind,
    EStateM.bind,pure,EStateM.pure,bus,commit,ext]

include hd in
theorem agree_lb (i : BitVec 12) (v : BitVec 8) (after : CPU)
    (mem : loadLE s (addr s a i.toInt) 1 = some v.toNat)
    (bus : vmem_read (idx a) (sign_extend (m:=32) i) 1 (.Load ()) false false false ss =
      .ok (.Ok v) after) :
    ∃ t, exec (.lb d a i.toInt) s = some t ∧
      execute_LOAD i (idx a) (idx d) false 1 ss = commit d (bits t d) after := by
  simp only [exec,loadResult,mem,Option.some.injEq,exists_eq_left']
  change _ = commit d (bits (next (write s d (unsigned (sext 8 v.toNat)))) d) after
  rw [written _ _ hd]
  have ext : extend_value false v = BitVec.ofNat 32 (unsigned (sext 8 v.toNat)) := by
    rw [unsigned_bits]
    change BitVec.ofInt 32 v.toInt = _
    congr 1
    simp [BitVec.toInt,sext]
    have := v.isLt
    split <;> split <;> omega
  simp only [execute_LOAD,Sail.assert,PreSail.assert,
    show (1 ≤b LeanRV32D.Functions.xlen_bytes) = true by rfl,if_true,bind,
    EStateM.bind,pure,EStateM.pure,bus,commit,ext]

include hd in
theorem agree_lhu (i : BitVec 12) (v : BitVec 16) (after : CPU)
    (mem : loadLE s (addr s a i.toInt) 2 = some v.toNat)
    (bus : vmem_read (idx a) (sign_extend (m:=32) i) 2 (.Load ()) false false false ss =
      .ok (.Ok v) after) :
    ∃ t, exec (.lhu d a i.toInt) s = some t ∧
      execute_LOAD i (idx a) (idx d) true 2 ss = commit d (bits t d) after := by
  simp only [exec,loadResult,mem,Option.some.injEq,exists_eq_left']
  change _ = commit d (bits (next (write s d v.toNat)) d) after
  rw [written _ _ hd]
  have ext : extend_value true v = BitVec.ofNat 32 v.toNat := by
    change BitVec.setWidth 32 v = _
    apply BitVec.eq_of_toNat_eq
    simp
  simp only [execute_LOAD,Sail.assert,PreSail.assert,
    show (2 ≤b LeanRV32D.Functions.xlen_bytes) = true by rfl,if_true,bind,
    EStateM.bind,pure,EStateM.pure,bus,commit,ext]

include hd in
theorem agree_lh (i : BitVec 12) (v : BitVec 16) (after : CPU)
    (mem : loadLE s (addr s a i.toInt) 2 = some v.toNat)
    (bus : vmem_read (idx a) (sign_extend (m:=32) i) 2 (.Load ()) false false false ss =
      .ok (.Ok v) after) :
    ∃ t, exec (.lh d a i.toInt) s = some t ∧
      execute_LOAD i (idx a) (idx d) false 2 ss = commit d (bits t d) after := by
  simp only [exec,loadResult,mem,Option.some.injEq,exists_eq_left']
  change _ = commit d (bits (next (write s d (unsigned (sext 16 v.toNat)))) d) after
  rw [written _ _ hd]
  have ext : extend_value false v = BitVec.ofNat 32 (unsigned (sext 16 v.toNat)) := by
    rw [unsigned_bits]
    change BitVec.ofInt 32 v.toInt = _
    congr 1
    simp [BitVec.toInt,sext]
    have := v.isLt
    split <;> split <;> omega
  simp only [execute_LOAD,Sail.assert,PreSail.assert,
    show (2 ≤b LeanRV32D.Functions.xlen_bytes) = true by rfl,if_true,bind,
    EStateM.bind,pure,EStateM.pure,bus,commit,ext]


theorem signed_view (s : State) (r : Reg) :
    (bits s r).toInt = signed32 (Machine.RiscV.read s r) := by
  have h := bound s r
  simp [BitVec.toInt,view,signed32,sext,Nat.mod_eq_of_lt h] <;> try rfl
  all_goals split <;> split <;> omega

include ha hb in
theorem agree_blt (imm : BitVec 13)
    (pc : readReg Register.PC ss = .ok (BitVec.ofNat 32 s.pc) ss)
    (aligned : unsigned (Int.ofNat s.pc + imm.toInt) % 4 = 0) :
    ∃ t, exec (.blt a b imm.toInt) s = some t ∧
      execute_BTYPE imm (idx b) (idx a) .BLT ss =
        if signed32 (Machine.RiscV.read s a) < signed32 (Machine.RiscV.read s b) then
          jump_to (BitVec.ofNat 32 t.pc) ss else .ok RETIRE_SUCCESS ss := by
  refine ⟨_, rfl, ?_⟩
  have eq : zopz0zI_s (bits s a) (bits s b) = true ↔ signed32 (Machine.RiscV.read s a) < signed32 (Machine.RiscV.read s b) := by
    simp [zopz0zI_s,signed_view]
  simp only [execute_BTYPE,bind,EStateM.bind,ha,hb,pure,EStateM.pure,eq]
  split
  · simp only [EStateM.bind,pc,branchOrTrap,aligned,if_true,unsigned_bits,BitVec.ofInt_add]
    rfl
  · rfl

include ha hb in
theorem agree_bge (imm : BitVec 13)
    (pc : readReg Register.PC ss = .ok (BitVec.ofNat 32 s.pc) ss)
    (aligned : unsigned (Int.ofNat s.pc + imm.toInt) % 4 = 0) :
    ∃ t, exec (.bge a b imm.toInt) s = some t ∧
      execute_BTYPE imm (idx b) (idx a) .BGE ss =
        if signed32 (Machine.RiscV.read s a) ≥ signed32 (Machine.RiscV.read s b) then
          jump_to (BitVec.ofNat 32 t.pc) ss else .ok RETIRE_SUCCESS ss := by
  refine ⟨_, rfl, ?_⟩
  have eq : zopz0zKzJ_s (bits s a) (bits s b) = true ↔ signed32 (Machine.RiscV.read s a) ≥ signed32 (Machine.RiscV.read s b) := by
    simp [zopz0zKzJ_s,signed_view]
  simp only [execute_BTYPE,bind,EStateM.bind,ha,hb,pure,EStateM.pure,eq]
  split
  · simp only [EStateM.bind,pc,branchOrTrap,aligned,if_true,unsigned_bits,BitVec.ofInt_add]
    rfl
  · rfl

include ha hb in
theorem agree_bltu (imm : BitVec 13)
    (pc : readReg Register.PC ss = .ok (BitVec.ofNat 32 s.pc) ss)
    (aligned : unsigned (Int.ofNat s.pc + imm.toInt) % 4 = 0) :
    ∃ t, exec (.bltu a b imm.toInt) s = some t ∧
      execute_BTYPE imm (idx b) (idx a) .BLTU ss =
        if Machine.RiscV.read s a < Machine.RiscV.read s b then
          jump_to (BitVec.ofNat 32 t.pc) ss else .ok RETIRE_SUCCESS ss := by
  refine ⟨_, rfl, ?_⟩
  have eq : zopz0zI_u (bits s a) (bits s b) = true ↔ Machine.RiscV.read s a < Machine.RiscV.read s b := by
    simp [zopz0zI_u,Sail.BitVec.toNatInt,view]
  simp only [execute_BTYPE,bind,EStateM.bind,ha,hb,pure,EStateM.pure,eq]
  split
  · simp only [EStateM.bind,pc,branchOrTrap,aligned,if_true,unsigned_bits,BitVec.ofInt_add]
    rfl
  · rfl

include ha hb in
theorem agree_bgeu (imm : BitVec 13)
    (pc : readReg Register.PC ss = .ok (BitVec.ofNat 32 s.pc) ss)
    (aligned : unsigned (Int.ofNat s.pc + imm.toInt) % 4 = 0) :
    ∃ t, exec (.bgeu a b imm.toInt) s = some t ∧
      execute_BTYPE imm (idx b) (idx a) .BGEU ss =
        if Machine.RiscV.read s a ≥ Machine.RiscV.read s b then
          jump_to (BitVec.ofNat 32 t.pc) ss else .ok RETIRE_SUCCESS ss := by
  refine ⟨_, rfl, ?_⟩
  have eq : zopz0zKzJ_u (bits s a) (bits s b) = true ↔ Machine.RiscV.read s a ≥ Machine.RiscV.read s b := by
    simp [zopz0zKzJ_u,Sail.BitVec.toNatInt,view]
  simp only [execute_BTYPE,bind,EStateM.bind,ha,hb,pure,EStateM.pure,eq]
  split
  · simp only [EStateM.bind,pc,branchOrTrap,aligned,if_true,unsigned_bits,BitVec.ofInt_add]
    rfl
  · rfl

include hb in
theorem agree_sb (i : BitVec 12) (t : State) (after : CPU) (result : Bool)
    (mem : storeLE (next s) (addr s a i.toInt) 1 (Machine.RiscV.read s b) = some t)
    (bus : vmem_write (idx a) (sign_extend (m:=32) i) 1
      (BitVec.ofNat 8 (Machine.RiscV.read s b)) (.Store ())
      false false false ss = .ok (.Ok result) after) :
    exec (.sb a b i.toInt) s = some {t with events := t.events ++
        [.store (addr s a i.toInt) 1 (Machine.RiscV.read s b)]} ∧
      execute_STORE i (idx b) (idx a) 1 ss = .ok RETIRE_SUCCESS after := by
  constructor
  · simp [exec,storeResult,mem]
  · simp only [execute_STORE,Sail.assert,PreSail.assert,show (1 ≤b LeanRV32D.Functions.xlen_bytes) = true by rfl,if_true,bind,EStateM.bind,pure,EStateM.pure,hb]
    have e : BitVec.setWidth (8 * 1) (Sail.BitVec.extractLsb (bits s b) ((↑(1:Nat):Int) * 8 - 1).toNat 0) =
        BitVec.ofNat 8 (Machine.RiscV.read s b) := by
      change BitVec.setWidth 8 (BitVec.extractLsb 7 0 (bits s b)) = _
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.extractLsb,view]
    simp only [e, bus]
    rfl

include hb in
theorem agree_sh (i : BitVec 12) (t : State) (after : CPU) (result : Bool)
    (mem : storeLE (next s) (addr s a i.toInt) 2 (Machine.RiscV.read s b) = some t)
    (bus : vmem_write (idx a) (sign_extend (m:=32) i) 2
      (BitVec.ofNat 16 (Machine.RiscV.read s b)) (.Store ())
      false false false ss = .ok (.Ok result) after) :
    exec (.sh a b i.toInt) s = some {t with events := t.events ++
        [.store (addr s a i.toInt) 2 (Machine.RiscV.read s b)]} ∧
      execute_STORE i (idx b) (idx a) 2 ss = .ok RETIRE_SUCCESS after := by
  constructor
  · simp [exec,storeResult,mem]
  · simp only [execute_STORE,Sail.assert,PreSail.assert,show (2 ≤b LeanRV32D.Functions.xlen_bytes) = true by rfl,if_true,bind,EStateM.bind,pure,EStateM.pure,hb]
    have e : BitVec.setWidth (8 * 2) (Sail.BitVec.extractLsb (bits s b) ((↑(2:Nat):Int) * 8 - 1).toNat 0) =
        BitVec.ofNat 16 (Machine.RiscV.read s b) := by
      change BitVec.setWidth 16 (BitVec.extractLsb 15 0 (bits s b)) = _
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.extractLsb,view]
    simp only [e, bus]
    rfl

end
open Lean
run_meta do
  let roots := [``add, ``agree_and, ``agree_or, ``agree_xor, ``agree_sub,
    ``agree_sll, ``agree_srl, ``agree_sltu, ``agree_mul,
    ``unsigned_bits, ``signed_bits, ``sign12, ``agree_addi, ``agree_andi, ``agree_ori,
    ``agree_xori, ``reg_decode, ``branch_field, ``agree_beq, ``agree_lw, ``agree_sw,
    ``decode_immediate, ``add_word, ``trace_refines, ``agree_bne, ``agree_lbu, ``agree_lb,
    ``agree_lhu, ``agree_lh,
    ``pause_guard, ``landing_guard, ``decode_add, ``decode_test, ``decode_move, ``decode_return, ``signed_view, ``agree_blt, ``agree_bge, ``agree_bltu, ``agree_bgeu, ``agree_sb, ``agree_sh]
  -- The pinned upstream dispatcher mentions platform hooks and softfloat externs
  -- even for integer words. Freeze its exact inventory separately. No externs
  -- are permitted in the standalone ALU, decoder-field or branch lemmas.
  let dispatcher := [`cancel_reservation, `get_16_random_bits, `load_reservation, `match_reservation,
    `plat_term_write, `riscv_f16Add, `riscv_f16Div, `riscv_f16Eq, `riscv_f16Le, `riscv_f16Le_quiet,
    `riscv_f16Lt, `riscv_f16Lt_quiet, `riscv_f16Mul, `riscv_f16MulAdd, `riscv_f16Sqrt,
    `riscv_f16Sub, `riscv_f16ToF32, `riscv_f16ToF64, `riscv_f16ToI32, `riscv_f16ToUi32,
    `riscv_f16roundToInt, `riscv_f32Add, `riscv_f32Div, `riscv_f32Eq, `riscv_f32Le,
    `riscv_f32Le_quiet, `riscv_f32Lt, `riscv_f32Lt_quiet, `riscv_f32Mul, `riscv_f32MulAdd,
    `riscv_f32Sqrt, `riscv_f32Sub, `riscv_f32ToBF16, `riscv_f32ToF16, `riscv_f32ToF64,
    `riscv_f32ToI32, `riscv_f32ToI64, `riscv_f32ToUi32, `riscv_f32ToUi64, `riscv_f32roundToInt,
    `riscv_f64Add, `riscv_f64Div, `riscv_f64Eq, `riscv_f64Le, `riscv_f64Le_quiet, `riscv_f64Lt,
    `riscv_f64Lt_quiet, `riscv_f64Mul, `riscv_f64MulAdd, `riscv_f64Sqrt, `riscv_f64Sub,
    `riscv_f64ToF16, `riscv_f64ToF32, `riscv_f64ToI32, `riscv_f64ToI64, `riscv_f64ToUi32,
    `riscv_f64ToUi64, `riscv_f64roundToInt, `riscv_i32ToF16, `riscv_i32ToF32, `riscv_i32ToF64,
    `riscv_i64ToF32, `riscv_i64ToF64, `riscv_ui32ToF16, `riscv_ui32ToF32, `riscv_ui32ToF64,
    `riscv_ui64ToF32, `riscv_ui64ToF64]
  for n in roots do
    let axioms ← collectAxioms n
    let external := axioms.filter fun ax => ![``propext, ``Classical.choice, ``Quot.sound].contains ax
    let expected :=
      if [``add_word, ``trace_refines].contains n then dispatcher
      else if [``agree_lb,``agree_lh,``agree_lw,``agree_lbu,``agree_lhu].contains n then
        [`plat_term_write, `load_reservation]
      else if [``agree_sw, ``agree_sb, ``agree_sh].contains n then [`plat_term_write, `match_reservation]
      else []
    unless external.all expected.contains && expected.all external.contains do
      throwError "Unexpected dependency for {n} in {axioms}"
    logInfo m!"{n} uses {axioms}"
end Bridge
