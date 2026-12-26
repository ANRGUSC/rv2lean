import RV2Lean.EveryReturn

/-! Code that leaves ra alone. If no instruction reads or writes ra except the
    final `ret`, the caller's address cannot be mixed up with anything. The
    stricter theorem then needs no premise about the entry state. It also covers
    certificates for all inputs, which have no finite public layout. -/
open Machine.RiscV
namespace RV2Lean.Return

/-- Registers that an instruction reads or writes. -/
def touched : Instr → List Reg
  | .lui d _ | .auipc d _ | .jal d _ => [d]
  | .jalr d r _ => [d,r]
  | .beq a b _ | .bne a b _ | .blt a b _ | .bge a b _ | .bltu a b _ | .bgeu a b _ => [a,b]
  | .lb d r _ | .lh d r _ | .lw d r _ | .lbu d r _ | .lhu d r _ => [d,r]
  | .sb r x _ | .sh r x _ | .sw r x _ => [r,x]
  | .addi d r _ | .slti d r _ | .sltiu d r _ | .xori d r _ | .ori d r _ | .andi d r _ => [d,r]
  | .slli d r _ | .srli d r _ | .srai d r _ => [d,r]
  | .add d a b | .sub d a b | .sll d a b | .slt d a b | .sltu d a b | .xor d a b | .srl d a b
  | .sra d a b | .or d a b | .and d a b => [d,a,b]
  | .mul d a b | .mulh d a b | .mulhsu d a b | .mulhu d a b | .div d a b | .divu d a b
  | .rem d a b | .remu d a b => [d,a,b]
  | .fence .. | .ecall | .ebreak => []

/-- A direct target, if there is one. -/
def direct : Instr → Option Int
  | .jal _ i | .beq _ _ i | .bne _ _ i | .blt _ _ i | .bge _ _ i | .bltu _ _ i | .bgeu _ _ i => some i
  | _ => none

/-- Either the return itself, or an instruction that ignores ra and cannot
    reach address 0. Every other indirect jump is refused. -/
def quiet (e : Entry) : Bool :=
  match e with
  | (pc,w,op) =>
    match op with
    | .jalr d r i => decide (d = 0 ∧ r = 1 ∧ i = 0)
    | _ => (touched op).all (fun r => decide (r ≠ 1)) && decide (mask (pc+w) ≠ 0) &&
      (match direct op with | some i => decide (unsigned (Int.ofNat pc + i) ≠ 0) | none => true)

variable {back : Nat}

theorem called_read {s : State} {r : Reg} (h : r ≠ 1) :
    Machine.RiscV.read (calledFrom back s) r = Machine.RiscV.read s r := by
  simp [calledFrom,Machine.RiscV.read,h]

theorem called_write {s : State} {d : Reg} (x : Nat) (h : d ≠ 1) :
    write (calledFrom back s) d x = calledFrom back (write s d x) := by
  unfold write calledFrom
  split
  · rfl
  · simp only [State.mk.injEq,true_and,and_true]
    funext r
    by_cases a : r = 1
    · subst r; simp [Ne.symm h]
    · simp [a]

theorem called_addr {s : State} {r : Reg} (i : Int) (h : r ≠ 1) :
    addr (calledFrom back s) r i = addr s r i := by
  unfold addr; rw [called_read h]

theorem called_load {s : State} {d : Reg} (p n : Nat) (f : Nat → Nat) (h : d ≠ 1) :
    loadResult (calledFrom back s) p n (fun x => next (write (calledFrom back s) d (f x))) =
      (loadResult s p n fun x => next (write s d (f x))).map (calledFrom back) := by
  unfold loadResult
  simp only [called_write _ h]
  rw [show loadLE (calledFrom back s) p n = loadLE s p n from rfl]
  cases loadLE s p n <;> rfl

theorem called_store {s : State} (p n x : Nat) :
    storeResult (calledFrom back s) p n x = (storeResult s p n x).map (calledFrom back) := by
  have e : storeLE (next (calledFrom back s)) p n x = (storeLE (next s) p n x).map (calledFrom back) := by
    unfold storeLE
    rw [show (next (calledFrom back s)).memory = (next s).memory from rfl, apply_ite (Option.map _)]
    rfl
  unfold storeResult
  rw [e]
  cases storeLE (next s) p n x <;> rfl

theorem called_branch {s : State} (i : Int) (p : Prop) [Decidable p] :
    some (if p then branchOrTrap (calledFrom back s) i else next (calledFrom back s)) =
      (some (if p then branchOrTrap s i else next s)).map (calledFrom back) := by
  split
  · unfold branchOrTrap
    dsimp only
    rw [show (calledFrom back s).pc = s.pc from rfl]
    split <;> rfl
  · rfl

theorem called_choose {s : State} (w : Nat) (i : Int) (p : Prop) [Decidable p] :
    C.choose (calledFrom back s) w i p = (C.choose s w i p).map (calledFrom back) := by
  unfold C.choose
  split <;> rfl

/-- An instruction that does not touch ra acts the same for every caller. -/
theorem exec_called {op : Instr} {s : State} (h : ∀ r ∈ touched op, r ≠ 1) :
    exec op (calledFrom back s) = (exec op s).map (calledFrom back) := by
  have pc : (calledFrom back s).pc = s.pc := rfl
  cases op
  case fence | ecall | ebreak => rfl
  all_goals simp only [touched,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at h
  case jal d i =>
    simp only [exec,called_write _ h,pc]
    rw [show (calledFrom back (write s d (s.pc+4))).pc = (write s d (s.pc+4)).pc from rfl]
    split <;> rfl
  case jalr d r i =>
    simp only [exec,called_write _ h.1,called_addr i h.2,pc]
    split <;> rfl
  case beq | bne | blt | bge | bltu | bgeu =>
    simp only [exec,called_read h.1,called_read h.2]
    exact called_branch _ _
  case lb d r i => simp only [exec,called_addr i h.2]; exact called_load _ _ (fun x => unsigned (sext 8 x)) h.1
  case lh d r i => simp only [exec,called_addr i h.2]; exact called_load _ _ (fun x => unsigned (sext 16 x)) h.1
  case lw d r i => simp only [exec,called_addr i h.2]; exact called_load _ _ id h.1
  case lbu d r i => simp only [exec,called_addr i h.2]; exact called_load _ _ id h.1
  case lhu d r i => simp only [exec,called_addr i h.2]; exact called_load _ _ id h.1
  case sb | sh | sw => simp only [exec,called_addr _ h.1,called_read h.2]; exact called_store ..
  case lui | auipc => simp only [exec,called_write _ h,pc]; rfl
  case div | rem => simp only [exec,called_write _ h.1,called_read h.2.1,called_read h.2.2]; split <;> rfl
  all_goals first
    | (simp only [exec,called_write _ h.1,called_read h.2]; rfl)
    | (simp only [exec,called_write _ h.1,called_read h.2.1,called_read h.2.2]; rfl)

theorem step_called (c : Isa) {w : Nat} {op : Instr} {s : State} (h : ∀ r ∈ touched op, r ≠ 1) :
    c.step w op (calledFrom back s) = (c.step w op s).map (calledFrom back) := by
  obtain ⟨c⟩ := c
  cases c with
  | false => exact exec_called h
  | true =>
    change C.execute w op (calledFrom back s) = (C.execute w op s).map (calledFrom back)
    have data : C.data w (calledFrom back s) (exec op (calledFrom back s)) =
        (C.data w s (exec op s)).map (calledFrom back) := by
      rw [exec_called h]
      unfold C.data
      split
      · rfl
      · cases exec op s with
        | none => rfl
        | some t =>
          simp only [Option.map_some]
          rw [show (calledFrom back t).trap = t.trap from rfl]
          split <;> rfl
    cases op
    case jal d i =>
      simp only [touched,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at h
      simp only [C.execute,C.jumpTo,called_write _ h]
      rw [show (calledFrom back s).pc = s.pc from rfl]
      split <;> rfl
    case jalr d r i =>
      simp only [touched,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at h
      simp only [C.execute,C.jumpTo,called_addr i h.2]
      rw [show (calledFrom back s).pc = s.pc from rfl]
      simp only [called_write _ h.1]
      split <;> rfl
    case beq | bne | blt | bge | bltu | bgeu =>
      simp only [touched,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at h
      simp only [C.execute,called_read h.1,called_read h.2]
      exact called_choose _ _ _
    all_goals exact data

theorem write_keeps_link {s : State} {d : Reg} (x : Nat) (h : d ≠ 1) :
    Machine.RiscV.read (write s d x) 1 = Machine.RiscV.read s 1 := by
  rw [read_write]; split
  · rfl
  · rw [ite_eq_right (Ne.symm h)]

/-- Where a healthy instruction other than `jalr` can go, and that it keeps ra. -/
def Lands (w : Nat) (op : Instr) (s t : State) : Prop :=
  Machine.RiscV.read t 1 = Machine.RiscV.read s 1 ∧
  (t.pc = mask (s.pc+w) ∨ ∃ i, direct op = some i ∧ t.pc = unsigned (Int.ofNat s.pc + i))

private theorem lands_load {w : Nat} {op : Instr} {s t : State} {d : Reg} {p n : Nat} {f : Nat → Nat}
    (h : d ≠ 1) (hw : w = 4) (e : loadResult s p n (fun x => next (write s d (f x))) = some t)
    (live : t.trap = none) : Lands w op s t := by
  subst w
  unfold loadResult at e
  cases l : loadLE s p n with
  | none => simp only [l] at e; cases e; contradiction
  | some x =>
    simp only [l] at e
    cases e
    refine ⟨write_keeps_link _ h,Or.inl ?_⟩
    simp [next,write_pc]

private theorem lands_store {w : Nat} {op : Instr} {s t : State} {p n x : Nat}
    (hw : w = 4) (e : storeResult s p n x = some t) (live : t.trap = none) : Lands w op s t := by
  subst w
  unfold storeResult storeLE at e
  split at e
  next l =>
    split at l
    · cases l; cases e; exact ⟨rfl,Or.inl rfl⟩
    · contradiction
  next => cases e; contradiction

private theorem lands_branch {w : Nat} {op : Instr} {s t : State} {i : Int} (p : Prop) [Decidable p]
    (hw : w = 4) (e : some (if p then branchOrTrap s i else next s) = some t) (live : t.trap = none)
    (d : direct op = some i) : Lands w op s t := by
  subst w
  split at e
  · unfold branchOrTrap at e
    dsimp only at e
    split at e
    · cases e; exact ⟨rfl,Or.inr ⟨i,d,rfl⟩⟩
    · cases e; contradiction
  · cases e; exact ⟨rfl,Or.inl rfl⟩

private theorem lands_write {op : Instr} {s t : State} {d : Reg} {x : Nat} (h : d ≠ 1)
    (e : some (next (write s d x)) = some t) : Lands 4 op s t := by
  cases e
  exact ⟨write_keeps_link _ h,Or.inl (by simp [next,write_pc])⟩

theorem exec_lands {op : Instr} {s t : State} (h : ∀ r ∈ touched op, r ≠ 1)
    (nj : ∀ d r i, op ≠ .jalr d r i) (e : exec op s = some t) (live : t.trap = none) :
    Lands 4 op s t := by
  cases op
  case jalr d r i => exact absurd rfl (nj d r i)
  case fence => cases e; exact ⟨rfl,Or.inl rfl⟩
  case ecall | ebreak => cases e; contradiction
  all_goals simp only [touched,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at h
  case jal d i =>
    simp only [exec,write_pc] at e
    split at e
    · cases e; exact ⟨write_keeps_link _ h,Or.inr ⟨i,rfl,rfl⟩⟩
    · cases e; contradiction
  case beq | bne | blt | bge | bltu | bgeu => exact lands_branch _ rfl e live rfl
  case lb => exact lands_load (f := fun x => unsigned (sext 8 x)) h.1 rfl e live
  case lh => exact lands_load (f := fun x => unsigned (sext 16 x)) h.1 rfl e live
  case lw | lbu | lhu => exact lands_load (f := id) h.1 rfl e live
  case sb | sh | sw => exact lands_store rfl e live
  case lui | auipc => exact lands_write h e
  case div | rem =>
    simp only [exec] at e
    split at e <;> exact lands_write h.1 e
  all_goals exact lands_write h.1 e

theorem step_lands (c : Isa) {w : Nat} {op : Instr} {s t : State} (hw : c.Width w)
    (h : ∀ r ∈ touched op, r ≠ 1) (nj : ∀ d r i, op ≠ .jalr d r i)
    (e : c.step w op s = some t) (live : t.trap = none) : Lands w op s t := by
  obtain ⟨c⟩ := c
  cases c with
  | false =>
    rcases hw with rfl | ⟨a,_⟩
    · exact exec_lands h nj e live
    · contradiction
  | true =>
    change C.execute w op s = some t at e
    have data (f : C.data w s (exec op s) = some t) : Lands w op s t := by
      unfold C.data at f
      split at f
      next z => subst z; exact exec_lands h nj f live
      next =>
        cases x : exec op s with
        | none => simp [x] at f
        | some u =>
          simp only [x,Option.map_some,Option.some.injEq] at f
          split at f
          next bad => subst f; rw [live] at bad; contradiction
          next =>
            subst f
            exact ⟨(exec_lands h nj x live).1,Or.inl rfl⟩
    have choose (i : Int) (p : Prop) [Decidable p] (d : direct op = some i)
        (e : C.choose s w i p = some t) : Lands w op s t := by
      unfold C.choose at e
      split at e
      · cases e; exact ⟨rfl,Or.inr ⟨i,d,rfl⟩⟩
      · cases e; exact ⟨rfl,Or.inl rfl⟩
    cases op
    case jalr d r i => exact absurd rfl (nj d r i)
    case jal d i =>
      simp only [touched,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at h
      simp only [C.execute,C.jumpTo] at e
      split at e
      · cases e; exact ⟨write_keeps_link _ h,Or.inr ⟨i,rfl,rfl⟩⟩
      · cases e; contradiction
    case beq | bne | blt | bge | bltu | bgeu => exact choose _ _ rfl e
    all_goals exact data e

theorem step_ret (c : Isa) {w : Nat} {s : State} {back : Nat} (ra : Machine.RiscV.read s 1 = back)
    (small : back < modulus) (aligned : back % c.align = 0) :
    c.step w (.jalr 0 1 0) s = some {s with pc := back} := by
  have clear : addr s 1 0 &&& 0xfffffffe = back := by
    rw [addr_zero, ra]
    apply clear_low small
    revert aligned
    unfold Isa.align
    split <;> omega
  obtain ⟨c⟩ := c
  cases c with
  | false =>
    change back % 4 = 0 at aligned
    change some (if (addr s 1 0 &&& 0xfffffffe) % 4 = 0 then _ else _) = _
    rw [clear, ite_eq_left aligned]; rfl
  | true =>
    change back % 2 = 0 at aligned
    change some (if (addr s 1 0 &&& 0xfffffffe) % 2 = 0 then _ else _) = _
    rw [clear, ite_eq_left aligned]; rfl

/-- Every instruction is quiet, so ra still holds the caller's address at `ret`. -/
def leaf (es : List Entry) : Bool := es.all quiet

/-- **A leaf certificate holds for every caller**, on its whole domain and with
    the same result, memory and events. -/
theorem leaf_every_caller {tick : Action} {c : Isa} {es : List Entry} (listed : Listed tick c es)
    (ok : leaf es = true) {s : State} (link : Machine.RiscV.read s 1 = 0) (entry : s.pc ≠ 0)
    {v : Nat} {m : List Byte} {log : List Event} (run : Total tick s v m log) :
    EveryCaller tick c.align s v (fun _ => m) (fun _ => log) := by
  intro back env
  obtain ⟨n,run⟩ := run
  have go : ∀ (n : Nat) (s : State), Machine.RiscV.read s 1 = 0 → s.pc ≠ 0 → ∀ u,
      drive tick 0 n s = .returned u →
      drive tick back n (calledFrom back s) = .returned {calledFrom back u with pc := back} := by
    intro n
    induction n with
    | zero =>
      intro s _ ne u h
      simp only [drive] at h
      split at h
      · contradiction
      · simp at h
    | succ n ih =>
      intro s link ne u h
      rw [drive] at h
      split at h
      · contradiction
      next live =>
        have live : (s.halted || s.trap.isSome) = false := by simpa using live
        cases ht : tick s with
        | none => simp [ht] at h
        | some t =>
          simp only [ht] at h
          obtain ⟨w,op,mem⟩ := listed.covers ht
          have q := List.all_eq_true.mp ok _ mem
          obtain ⟨hw,es'⟩ := listed.reads mem
          have hc := (listed.reads (s := calledFrom back s) mem).2
          have liveT : (t.halted || t.trap.isSome) = false := by
            cases n <;> (rw [drive] at h; split at h; contradiction; next x => simpa using x)
          have liveC : ((calledFrom back s).halted || (calledFrom back s).trap.isSome) = false := live
          have readC : Machine.RiscV.read (calledFrom back s) 1 = back := by
            rw [calledFrom_read _ _ _ env.small]; simp
          by_cases jr : ∃ d r i, op = .jalr d r i
          · obtain ⟨d,r,i,rfl⟩ := jr
            obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true (show decide (d = 0 ∧ r = 1 ∧ i = 0) = true from q)
            rw [ht, step_ret c link (by decide) (Nat.zero_mod _)] at es'
            cases es'
            have ends : u = {s with pc := 0} := by
              cases n with
              | zero =>
                rw [drive] at h
                rw [ite_eq_right (by simpa using liveT)] at h
                simpa using h.symm
              | succ =>
                rw [drive] at h
                rw [ite_eq_right (by simpa using liveT)] at h
                simpa using h.symm
            subst u
            rw [stepAt env _ liveC (hc.trans (step_ret c readC env.small env.aligned))]
            have lc : ¬ (({calledFrom back s with pc := back} : State).halted ||
                ({calledFrom back s with pc := back} : State).trap.isSome) = true := by
              change ¬ (s.halted || s.trap.isSome) = true
              simpa using live
            cases n <;> (rw [drive, ite_eq_right lc]; simp; exact ⟨rfl,rfl,rfl,rfl,rfl⟩)
          · have nj : ∀ d r i, op ≠ .jalr d r i := fun d r i e => jr ⟨d,r,i,e⟩
            have q' : ((touched op).all (fun r => decide (r ≠ 1)) && decide (mask (s.pc+w) ≠ 0) &&
                (match direct op with | some i => decide (unsigned (Int.ofNat s.pc + i) ≠ 0) | none => true)) = true := by
              unfold quiet at q
              cases op <;> first | exact q | exact absurd rfl (nj _ _ _)
            simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at q'
            obtain ⟨⟨clean,fall⟩,dir⟩ := q'
            have trap : t.trap = none := by
              cases x : t.trap with
              | none => rfl
              | some => simp [x] at liveT
            obtain ⟨keep,to⟩ := step_lands c hw clean nj (es'.symm.trans ht) trap
            have pcT : t.pc ≠ 0 := by
              rcases to with e | ⟨i,di,e⟩
              · rw [e]; exact fall
              · rw [e]; rw [di] at dir; exact of_decide_eq_true dir
            rw [stepAt env (calledFrom back t) liveC (by rw [hc, step_called c clean, ← es', ht]; rfl)]
            exact ih t (keep.trans link) pcT u h
  cases e : drive tick 0 n s with
  | returned u =>
    refine ⟨n,?_⟩
    rw [go n s link entry u e]
    rw [e] at run
    simp only [observe,Option.some.injEq,Prod.mk.injEq] at run ⊢
    refine ⟨?_,?_,run.2.2⟩
    · exact (called_read (s := u) (back := back) (r := 10) (by decide)).trans run.1
    · exact ((frame_called back u).trans run.2.1).trans (frame_called back s).symm
  | _ => simp [e,observe] at run

end RV2Lean.Return
