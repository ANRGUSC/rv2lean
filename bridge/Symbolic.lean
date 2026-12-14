import Decoder

/-! Decoder correspondence for complete RV32 encoding families.
    Each proof starts at the upstream decoder. The tactic only exposes the
    next decision and requires a kernel-checked proof of its direction.
    Fields remain symbolic. No native decision procedure is used. -/

open Sail LeanRV32D.Functions Machine.RiscV
namespace Bridge.Decoder
noncomputable section
set_option maxRecDepth 65000
set_option maxHeartbeats 4500000
open Lean Meta Elab Tactic

/-- Transport the proof over the generated state monad's bind, reaching
    the next undecided guard without normalizing the fallback decoder. -/
private partial def guardStep (v : Expr) (yes : Bool) : MetaM (Expr × Expr × MVarId) := do
  let x ← withCanUnfoldPred (fun _ i => pure (i.name != ``ite)) (whnf v)
  let args := x.getAppArgs
  if x.isAppOf `EStateM.bind.match_1 then
    let (new, eq, guard) ← guardStep args[4]! yes
    let ty ← inferType args[4]!
    let fn := mkLambda `query .default ty (mkAppN x.getAppFn (args.set! 4 (mkBVar 0)))
    return (mkApp fn new, ← mkCongrArg fn eq, guard)
  unless x.isAppOf ``ite && args.size >= 5 do
    throwError "expected decoder test, got {x.getAppFn}"
  let g ← mkFreshExprSyntheticOpaqueMVar (if yes then args[1]! else mkNot args[1]!)
  let th := if yes then ``if_pos else ``if_neg
  let mut pf := mkAppN (mkConst th x.getAppFn.constLevels!) #[args[1]!,args[2]!,g,args[0]!,args[3]!,args[4]!]
  let mut new := if yes then args[3]! else args[4]!
  for arg in args.extract 5 args.size do
    pf ← mkCongrFun pf arg
    new := mkApp new arg
  return (new,pf,g.mvarId!)

elab "sailGuard " side:ident : tactic => withMainContext do
  let tgt ← whnf (← getMainTarget)
  let some (_,l,r) := tgt.eq? | throwError "expected equality"
  unless [`yes, `no].contains side.getId.eraseMacroScopes do
    throwError "expected yes or no"
  let (new,eq,guard) ← guardStep l (side.getId.eraseMacroScopes == `yes)
  let g ← mkFreshExprSyntheticOpaqueMVar (← mkEq new r)
  (← getMainGoal).assign (← mkEqTrans eq g)
  replaceMainGoal [guard,g.mvarId!]

private theorem cat_nat {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat = x.toNat * 2^n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

private theorem sext_raw (n x : Nat) :
    BitVec.ofInt n (signedImm n x) = BitVec.ofNat n x := by
  apply BitVec.eq_of_toNat_eq
  simp [signedImm, sext, BitVec.toNat_ofInt]
  split <;> simp <;> exact_mod_cast (Int.toNat_natCast (x % 2^n))

private theorem jump_imm (w : BitVec 32) :
    @Eq (BitVec 21)
    ((((Sail.BitVec.extractLsb w 31 31 ++ Sail.BitVec.extractLsb w 19 12) ++
      Sail.BitVec.extractLsb w 20 20) ++ Sail.BitVec.extractLsb w 30 21) ++ 0#1)
        (BitVec.ofInt 21 (jImm w.toNat)) := by
  rw [jImm, sext_raw]
  apply BitVec.eq_of_toNat_eq
  rw [cat_nat,cat_nat,cat_nat,cat_nat]
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb,Machine.RiscV.bits,Nat.shiftRight_eq_div_pow]
  symm
  refine (Nat.mod_eq_of_lt ?_).trans ?_ <;> omega

private theorem branch_imm (w : BitVec 32) :
    @Eq (BitVec 13)
    ((((Sail.BitVec.extractLsb w 31 31 ++ Sail.BitVec.extractLsb w 7 7) ++
      Sail.BitVec.extractLsb w 30 25) ++ Sail.BitVec.extractLsb w 11 8) ++ 0#1)
        (BitVec.ofInt 13 (bImm w.toNat)) := by
  rw [bImm, sext_raw]
  apply BitVec.eq_of_toNat_eq
  rw [cat_nat,cat_nat,cat_nat,cat_nat]
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb,Machine.RiscV.bits,Nat.shiftRight_eq_div_pow]
  symm
  refine (Nat.mod_eq_of_lt ?_).trans ?_ <;> omega

private theorem op_bits (w : BitVec 32) : Sail.BitVec.extractLsb w 6 0 =
    BitVec.ofNat 7 (Machine.RiscV.bits w.toNat 0 7) := by
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb, Machine.RiscV.bits]

private theorem f3_bits (w : BitVec 32) : Sail.BitVec.extractLsb w 14 12 =
    BitVec.ofNat 3 (Machine.RiscV.bits w.toNat 12 3) := by
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.extractLsb,BitVec.extractLsb,Machine.RiscV.bits,Nat.shiftRight_eq_div_pow]

private theorem reg_bits (w : BitVec 32) (n : Nat) :
    regidx.Regidx (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb w (n+4) n) 4 0) =
      idx (regOf (Machine.RiscV.bits w.toNat n 5)) := by
  simp [Sail.BitVec.extractLsb, idx]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb,regOf,Machine.RiscV.bits,Nat.shiftRight_eq_div_pow]

/-- These ORI encodings with rd = x0 are prefetch hints in the pinned model. -/
def PrefetchHint (w : BitVec 32) :=
  Machine.RiscV.bits w.toNat 0 15 = 0x6013 ∧
    Machine.RiscV.bits w.toNat 20 5 ∈ [0, 1, 3]

private theorem hint_field : ∀ x : BitVec 5,
    encdec_cbop_zicbop_backwards_matches x = true → x.toNat ∈ [0, 1, 3] := by
  decide +kernel

private theorem no_hint (w : BitVec 32) (h : ¬ PrefetchHint w)
    (ht : encdec_cbop_zicbop_backwards_matches (Sail.BitVec.extractLsb w 24 20) = true)
    (lo : (Sail.BitVec.extractLsb w 14 0).toNat = (24595#15).toNat) : False := by
  apply h
  constructor
  · simpa [Machine.RiscV.bits, Sail.BitVec.extractLsb, BitVec.extractLsb] using lo
  · simpa [Machine.RiscV.bits, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.shiftRight_eq_div_pow]
      using hint_field _ ht

local macro "decoderPrefix " s:ident cfg:ident op:ident : tactic =>
  `(tactic| (
    have hp := pause_guard $s
    have hl := landing_guard $s ($cfg).toConfigured
    have hop := $op
    simp [Machine.RiscV.bits] at hop
    sailGuard no
    · intro test
      have hi := congrArg BitVec.toNat (beq_iff_eq.mp (Bool.and_eq_true_iff.mp test).2)
      simp [Sail.BitVec.extractLsb, BitVec.extractLsb] at hi
      first
      | omega
      | exact no_hint _ (by assumption)
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1).1 hi
    sailGuard no
    · intro test
      have hi := congrArg BitVec.toNat (beq_iff_eq.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).2).2)
      simp [Sail.BitVec.extractLsb, BitVec.extractLsb] at hi
      omega
    sailQuery [hp]
    sailGuard no
    · simp only [Bool.true_and,beq_iff_eq]
      intro eq
      rw [eq] at hop
      revert hop
      decide
    sailQuery [hl]
    sailGuard no
    · simp))

theorem utype_sail (w : BitVec 32) (s : CPU) (cfg : Config s) (u : uop)
    (h : Machine.RiscV.bits w.toNat 0 7 = 0x37 ∨ Machine.RiscV.bits w.toNat 0 7 = 0x17)
    (hu : encdec_uop_backwards (Sail.BitVec.extractLsb w 6 0) s = .ok u s)
    (hm : encdec_uop_backwards_matches (Sail.BitVec.extractLsb w 6 0) = true) :
    encdec_backwards w s = .ok (.UTYPE (BitVec.ofNat 20 (uImm w.toNat),
      idx (regOf (Machine.RiscV.bits w.toNat 7 5)), u)) s := by
  decoderPrefix s cfg h
  sailGuard yes
  · simp only [hm]
    rfl
  sailQuery [hu]
  have hi : Sail.BitVec.extractLsb w 31 12 = BitVec.ofNat 20 (uImm w.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb, uImm, Machine.RiscV.bits, Nat.shiftRight_eq_div_pow]
  change (@EStateM.Result.ok _ CPU instruction (instruction.UTYPE (Sail.BitVec.extractLsb w 31 12,
    .Regidx (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb w 11 7) 4 0), u)) s) = _
  rw [reg_bits w 7,hi]

theorem word_utype (w : BitVec 32)
    (h : Machine.RiscV.bits w.toNat 0 7 = 0x37 ∨ Machine.RiscV.bits w.toNat 0 7 = 0x17) :
    WordOK w.toNat := by
  refine ⟨w.isLt, ?_, ?_⟩
  · rcases h with e | e <;> rw [decode,dif_pos w.isLt] <;> simp only [e] <;> rfl
  · intro s cfg
    rw [show BitVec.ofNat 32 w.toNat = w by simp,decode,dif_pos w.isLt]
    rcases h with e | e
    · simp only [e]
      exact utype_sail w s cfg .LUI (Or.inl e) (by rw [op_bits,e];rfl) (by rw [op_bits,e];rfl)
    · simp only [e]
      exact utype_sail w s cfg .AUIPC (Or.inr e) (by rw [op_bits,e];rfl) (by rw [op_bits,e];rfl)

local macro "controlPrefix " s:ident cfg:ident op:ident : tactic =>
  `(tactic| (
    decoderPrefix $s $cfg $op
    sailGuard no
    · simp only [op_bits,$op:ident]
      exact Bool.false_ne_true))

theorem word_jal (w : BitVec 32) (op : Machine.RiscV.bits w.toNat 0 7 = 0x6f) :
    WordOK w.toNat := by
  refine ⟨w.isLt, ?_, ?_⟩
  · rw [decode,dif_pos w.isLt]; simp only [op]; rfl
  intro s cfg
  rw [show BitVec.ofNat 32 w.toNat = w by simp,decode,dif_pos w.isLt]
  simp only [op]
  controlPrefix s cfg op
  sailGuard yes
  · simp only [op_bits,op]
    rfl
  change (@EStateM.Result.ok _ CPU instruction (instruction.JAL
    (((((Sail.BitVec.extractLsb w 31 31 ++ Sail.BitVec.extractLsb w 19 12) ++
      Sail.BitVec.extractLsb w 20 20) ++ Sail.BitVec.extractLsb w 30 21) ++ 0#1),
      .Regidx (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb w 11 7) 4 0))) s) = _
  rw [jump_imm,reg_bits w 7]
  rfl

theorem word_jalr (w : BitVec 32) (op : Machine.RiscV.bits w.toNat 0 7 = 0x67)
    (fn : Machine.RiscV.bits w.toNat 12 3 = 0) : WordOK w.toNat := by
  refine ⟨w.isLt, ?_, ?_⟩
  · rw [decode,dif_pos w.isLt]; simp only [op, fn]; rfl
  intro s cfg
  rw [show BitVec.ofNat 32 w.toNat = w by simp,decode,dif_pos w.isLt]
  simp only [op, fn]
  controlPrefix s cfg op
  sailGuard no
  · simp only [op_bits,op]
    exact Bool.false_ne_true
  sailGuard yes
  · simp only [op_bits,op,f3_bits,fn]
    rfl
  change (@EStateM.Result.ok _ CPU instruction (instruction.JALR
    (Sail.BitVec.extractLsb w 31 20,
      .Regidx (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb w 19 15) 4 0),
      .Regidx (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb w 11 7) 4 0))) s) = _
  have hi : Sail.BitVec.extractLsb w 31 20 = BitVec.ofInt 12 (iImm w.toNat) := by
    rw [decode_immediate,BitVec.ofInt_toInt];rfl
  rw [hi,reg_bits w 15,reg_bits w 7]
  rfl

theorem branch_sail (w : BitVec 32) (s : CPU) (cfg : Config s)
    (op : Machine.RiscV.bits w.toNat 0 7 = 0x63) (b : bop)
    (hb : encdec_bop_backwards (Sail.BitVec.extractLsb w 14 12) s = .ok b s)
    (hm : encdec_bop_backwards_matches (Sail.BitVec.extractLsb w 14 12) = true) :
    encdec_backwards w s = .ok (.BTYPE (BitVec.ofInt 13 (bImm w.toNat),
        idx (regOf (Machine.RiscV.bits w.toNat 20 5)),
        idx (regOf (Machine.RiscV.bits w.toNat 15 5)), b)) s := by
  controlPrefix s cfg op
  sailGuard no
  · simp only [op_bits,op]
    exact Bool.false_ne_true
  sailGuard no
  · simp only [op_bits,op]
    simp
  sailGuard yes
  · simp only [op_bits,op,hm]
    rfl
  sailQuery [hb]
  change (@EStateM.Result.ok _ CPU instruction (instruction.BTYPE
    (((((Sail.BitVec.extractLsb w 31 31 ++ Sail.BitVec.extractLsb w 7 7) ++
      Sail.BitVec.extractLsb w 30 25) ++ Sail.BitVec.extractLsb w 11 8) ++ 0#1),
      .Regidx (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb w 24 20) 4 0),
      .Regidx (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb w 19 15) 4 0), b)) s) = _
  rw [branch_imm,reg_bits w 20,reg_bits w 15]

theorem word_branch (w : BitVec 32) (op : Machine.RiscV.bits w.toNat 0 7 = 0x63)
    (fn : Machine.RiscV.bits w.toNat 12 3 ∈ [0,1,4,5,6,7]) : WordOK w.toNat := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at fn
  refine ⟨w.isLt, ?_, ?_⟩
  · rw [decode,dif_pos w.isLt]
    rcases fn with e|e|e|e|e|e <;> simp only [op,e] <;> rfl
  intro s cfg
  rw [show BitVec.ofNat 32 w.toNat = w by simp,decode,dif_pos w.isLt]
  rcases fn with e|e|e|e|e|e <;> simp only [op,e]
  · exact branch_sail w s cfg op .BEQ (by rw [f3_bits,e]; rfl) (by rw [f3_bits,e]; rfl)
  · exact branch_sail w s cfg op .BNE (by rw [f3_bits,e]; rfl) (by rw [f3_bits,e]; rfl)
  · exact branch_sail w s cfg op .BLT (by rw [f3_bits,e]; rfl) (by rw [f3_bits,e]; rfl)
  · exact branch_sail w s cfg op .BGE (by rw [f3_bits,e]; rfl) (by rw [f3_bits,e]; rfl)
  · exact branch_sail w s cfg op .BLTU (by rw [f3_bits,e]; rfl) (by rw [f3_bits,e]; rfl)
  · exact branch_sail w s cfg op .BGEU (by rw [f3_bits,e]; rfl) (by rw [f3_bits,e]; rfl)

theorem immediate_sail (w : BitVec 32) (s : CPU) (cfg : Config s)
    (op : Machine.RiscV.bits w.toNat 0 7 = 0x13) (normal : ¬ PrefetchHint w) (b : iop)
    (hb : encdec_iop_backwards (Sail.BitVec.extractLsb w 14 12) s = .ok b s)
    (hm : encdec_iop_backwards_matches (Sail.BitVec.extractLsb w 14 12) = true) :
    encdec_backwards w s = .ok (.ITYPE (BitVec.ofInt 12 (iImm w.toNat),
        idx (regOf (Machine.RiscV.bits w.toNat 15 5)),
        idx (regOf (Machine.RiscV.bits w.toNat 7 5)), b)) s := by
  controlPrefix s cfg op
  sailGuard no
  · simp only [op_bits,op]
    exact Bool.false_ne_true
  sailGuard no
  · simp only [op_bits,op]
    simp
  sailGuard no
  · simp only [op_bits,op]
    simp
  sailGuard yes
  · simp only [op_bits,op,hm]
    rfl
  sailQuery [hb]
  change (@EStateM.Result.ok _ CPU instruction (instruction.ITYPE
    (Sail.BitVec.extractLsb w 31 20,
      .Regidx (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb w 19 15) 4 0),
      .Regidx (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb w 11 7) 4 0), b)) s) = _
  have hi : Sail.BitVec.extractLsb w 31 20 = BitVec.ofInt 12 (iImm w.toNat) := by
    rw [decode_immediate,BitVec.ofInt_toInt]; rfl
  rw [hi,reg_bits w 15,reg_bits w 7]

theorem word_immediate (w : BitVec 32) (op : Machine.RiscV.bits w.toNat 0 7 = 0x13) (normal : ¬ PrefetchHint w)
    (fn : Machine.RiscV.bits w.toNat 12 3 ∈ [0,2,3,4,6,7]) : WordOK w.toNat := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at fn
  refine ⟨w.isLt, ?_, ?_⟩
  · rw [decode,dif_pos w.isLt]
    rcases fn with e|e|e|e|e|e <;> simp only [op,e] <;> rfl
  intro s cfg
  rw [show BitVec.ofNat 32 w.toNat = w by simp,decode,dif_pos w.isLt]
  rcases fn with e|e|e|e|e|e <;> simp only [op,e]
  · exact immediate_sail w s cfg op normal .ADDI (by rw [f3_bits,e]; rfl) (by rw [f3_bits,e]; rfl)
  · exact immediate_sail w s cfg op normal .SLTI (by rw [f3_bits,e]; rfl) (by rw [f3_bits,e]; rfl)
  · exact immediate_sail w s cfg op normal .SLTIU (by rw [f3_bits,e]; rfl) (by rw [f3_bits,e]; rfl)
  · exact immediate_sail w s cfg op normal .XORI (by rw [f3_bits,e]; rfl) (by rw [f3_bits,e]; rfl)
  · exact immediate_sail w s cfg op normal .ORI (by rw [f3_bits,e]; rfl) (by rw [f3_bits,e]; rfl)
  · exact immediate_sail w s cfg op normal .ANDI (by rw [f3_bits,e]; rfl) (by rw [f3_bits,e]; rfl)

/-- Even when the pinned extensions use a different instruction constructor,
    a prefetch is a no-op in these two sequential models. -/
private theorem issue_prefetch (w : BitVec 32) (s : CPU)
    (lo : Machine.RiscV.bits w.toNat 0 15 = 0x6013)
    (m : encdec_cbop_zicbop_backwards_matches (Sail.BitVec.extractLsb w 24 20) = true)
    (hint : cbop_zicbop)
    (dec : encdec_cbop_zicbop_backwards (Sail.BitVec.extractLsb w 24 20) s = .ok hint s) :
    retireWord w.toNat s = .ok RETIRE_SUCCESS s := by
  have h : currentlyEnabled .Ext_Zicbop s = .ok true s := by
    rw [currentlyEnabled,hartSupports]; rfl
  have low : Sail.BitVec.extractLsb w 14 0 = 0x6013#15 := by
    apply BitVec.eq_of_toNat_eq
    simpa [Sail.BitVec.extractLsb, BitVec.extractLsb, Machine.RiscV.bits] using lo
  unfold retireWord
  simp only [show BitVec.ofNat 32 w.toNat = w by simp]
  sailGuard yes
  · simp only [low,m]
    rfl
  sailQuery [dec]
  sailQuery [h]
  rfl

theorem all_prefetch (w : BitVec 32) (s : CPU) (v : Machine.RiscV.State) (alias : PrefetchHint w) :
    (decode w.toNat).bind (fun op => exec op v) = some (next v) ∧
    retireWord w.toNat s = .ok RETIRE_SUCCESS s := by
  obtain ⟨lo,hint⟩ := alias
  constructor
  · have fields : Machine.RiscV.bits w.toNat 0 7 = 0x13 ∧ Machine.RiscV.bits w.toNat 7 5 = 0 ∧
        Machine.RiscV.bits w.toNat 12 3 = 6 := by
      simp [Machine.RiscV.bits] at lo ⊢
      omega
    rw [decode, dif_pos w.isLt]
    simp only [fields.1,fields.2.1,fields.2.2]
    rfl
  · have code : Sail.BitVec.extractLsb w 24 20 = BitVec.ofNat 5 (Machine.RiscV.bits w.toNat 20 5) := by
      apply BitVec.eq_of_toNat_eq
      simp [Sail.BitVec.extractLsb,BitVec.extractLsb,Machine.RiscV.bits,Nat.shiftRight_eq_div_pow]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hint
    rcases hint with e | e | e
    · exact issue_prefetch w s lo (by rw [code,e]; rfl) .PREFETCH_I (by rw [code,e]; rfl)
    · exact issue_prefetch w s lo (by rw [code,e]; rfl) .PREFETCH_R (by rw [code,e]; rfl)
    · exact issue_prefetch w s lo (by rw [code,e]; rfl) .PREFETCH_W (by rw [code,e]; rfl)

/-- A concrete witness of the two distinct instruction constructors. -/
theorem prefetch (s : CPU) (v : Machine.RiscV.State) :
    decode 0x00006013 = some (.ori 0 0 0) ∧
    encdec_backwards 0x00006013#32 s = .ok (.ZICBOP (.PREFETCH_I, idx 0, 0#12)) s ∧
    exec (.ori 0 0 0) v = some (next v) ∧
    retireWord 0x00006013 s = .ok RETIRE_SUCCESS s := by
  have h : currentlyEnabled .Ext_Zicbop s = .ok true s := by
    rw [currentlyEnabled,hartSupports]; rfl
  have dec : encdec_backwards 0x00006013#32 s = .ok (.ZICBOP (.PREFETCH_I, idx 0, 0#12)) s := by
    sailQuery [h]
    rfl
  refine ⟨rfl, dec, rfl, ?_⟩
  unfold retireWord
  simp only [bind,EStateM.bind,dec]
  rfl

/-- An ADD to x0 is decoded as a non-temporal locality hint. -/
theorem ntl (s : CPU) (v : Machine.RiscV.State) :
    decode 0x00200033 = some (.add 0 0 2) ∧
    encdec_backwards 0x00200033#32 s = .ok (.NTL .NTL_P1) s ∧
    exec (.add 0 0 2) v = some (next v) ∧
    retireWord 0x00200033 s = .ok RETIRE_SUCCESS s := by
  have h : currentlyEnabled .Ext_Zihintntl s = .ok true s := by
    rw [currentlyEnabled,hartSupports]; rfl
  have dec : encdec_backwards 0x00200033#32 s = .ok (.NTL .NTL_P1) s := by
    sailQuery [h]
    rfl
  refine ⟨rfl, dec, rfl, ?_⟩
  unfold retireWord
  simp only [bind,EStateM.bind,dec]
  rfl

theorem all_ntl (w : Nat) (s : CPU) (v : Machine.RiscV.State)
    (code : w ∈ [0x00200033, 0x00300033, 0x00400033, 0x00500033]) :
    (decode w).bind (fun op => exec op v) = some (next v) ∧
    retireWord w s = .ok RETIRE_SUCCESS s := by
  have h : currentlyEnabled .Ext_Zihintntl s = .ok true s := by
    rw [currentlyEnabled,hartSupports]; rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at code
  rcases code with rfl | rfl | rfl | rfl <;>
    refine ⟨rfl, ?_⟩ <;> sailQuery [h] <;> rfl

end

open Lean in
run_meta do
  for name in [``word_utype, ``word_jal, ``word_jalr, ``word_branch, ``word_immediate] do
    let deps ← collectAxioms name
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {name}"
    logInfo m!"{name} checked with {deps.size} transitive axioms"

  let pinned ← collectAxioms ``Bridge.add_word
  for name in [``all_prefetch, ``prefetch, ``ntl, ``all_ntl] do
    let deps ← collectAxioms name
    unless deps.all pinned.contains do
      throwError "Unexpected dependencies for {name} in {deps}"
    logInfo m!"{name} checked with {deps.size} transitive axioms"

end Bridge.Decoder
