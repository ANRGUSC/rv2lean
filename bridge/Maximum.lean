import Correspondence
import Generated.CBigger

open Sail LeanRV32D.Functions Machine.RiscV
namespace Bridge.Maximum
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def put (s : CPU) (r : Register) (v : RegisterType r) : CPU :=
  { s with regs := s.regs.insert r v }

theorem get (s : CPU) (r : Register) (v : RegisterType r)
    (h : s.regs.get? r = some v) : readReg r s = .ok v s := by
  simp only [readReg,PreSail.readReg,bind,EStateM.bind,MonadState.get,getThe,MonadStateOf.get,EStateM.get,h,pure,EStateM.pure]

theorem read10 (s : CPU) (x : BitVec 32) (h : s.regs.get? .x10 = some x) :
    rX_bits (idx 10) s = .ok x s := by
  have e := get _ _ _ h
  change (do let v ← (readReg Register.x10 : SailM (BitVec 32))
             pure v) s = _
  simp only [bind,EStateM.bind,e,pure,EStateM.pure]

theorem read11 (s : CPU) (x : BitVec 32) (h : s.regs.get? .x11 = some x) :
    rX_bits (idx 11) s = .ok x s := by
  have e := get _ _ _ h
  change (do let v ← (readReg Register.x11 : SailM (BitVec 32))
             pure v) s = _
  simp only [bind,EStateM.bind,e,pure,EStateM.pure]

theorem read1 (s : CPU) (x : BitVec 32) (h : s.regs.get? .x1 = some x) :
    rX_bits (idx 1) s = .ok x s := by
  have e := get _ _ _ h
  change (do let v ← (readReg Register.x1 : SailM (BitVec 32))
             pure v) s = _
  simp only [bind,EStateM.bind,e,pure,EStateM.pure]

theorem zca (s : CPU) (m : BitVec 32) (h : s.regs.get? .misa = some m) :
    ∃ b, currentlyEnabled .Ext_Zca s = .ok b s := by
  rw [currentlyEnabled,currentlyEnabled]
  simp only [bind,EStateM.bind,get s .misa m h,pure,EStateM.pure]
  exact ⟨_, rfl⟩

theorem jump8 (s : CPU) (m : BitVec 32) (h : s.regs.get? .misa = some m) :
    jump_to 0x80010008#32 s = .ok RETIRE_SUCCESS (put s .nextPC 0x80010008#32) := by
  obtain ⟨v,hv⟩ := zca _ _ h
  sailQuery [hv]
  rfl

theorem jump0 (s : CPU) (m : BitVec 32) (h : s.regs.get? .misa = some m) :
    jump_to 0#32 s = .ok RETIRE_SUCCESS (put s .nextPC 0#32) := by
  obtain ⟨v,hv⟩ := zca _ _ h
  sailQuery [hv]
  rfl

/-- Read the exact byte cells from the generated RV2Lean image. -/
def fetch (pc : BitVec 32) : Option Nat := do
  let i ← RV2Lean.index CBigger.image.base pc.toNat
  let bytes ← CBigger.image.text[i]?
  return RV2Lean.word bytes

/-- Fixed read-only code. The harness preloads the fall-through address and
latches nextPC on success. Sail selects the next PC for a taken transfer. -/
def run (fuel : Nat) (s : CPU) : Option CPU := do
  let pc ← s.regs.get? .PC
  if pc == 0#32 then return s
  match fuel with
  | 0 => none
  | n+1 =>
    let w ← fetch pc
    let t ← sailStep some w (put s .nextPC (pc+4))
    let dest ← t.regs.get? .nextPC
    run n (put t .PC dest)

structure Ready (s : CPU) (pc x y : BitVec 32) : Prop where
  here : s.regs.get? .PC = some pc
  ra : s.regs.get? .x1 = some 0#32
  first : s.regs.get? .x10 = some x
  second : s.regs.get? .x11 = some y
  priv : s.regs.get? .cur_privilege = some Privilege.Machine
  sec : s.regs.get? .mseccfg = some 0#64
  isa : s.regs.get? .misa = some 0x40001100#32

/-- A concrete witness for the entry conditions at every pair of input words. -/
theorem inhabited (x y : BitVec 32) : ∃ s, Ready s 0x80010000#32 x y := by
  let empty : CPU := ⟨∅,(),∅,(),0,#[]⟩
  let a := put (put (put empty .PC 0x80010000#32) .x1 0#32) .x10 x
  let b := put (put (put a .x11 y) .cur_privilege .Machine) .mseccfg 0#64
  refine ⟨put b .misa 0x40001100#32, ?_⟩
  constructor <;> simp [a,b,put,Std.ExtDHashMap.get?_insert]

variable {s : CPU} {pc x y : BitVec 32}

theorem Ready.config (h : Ready s pc x y) : Configured s :=
  ⟨get _ _ _ h.priv,_,get _ _ _ h.sec⟩

theorem Ready.stage (h : Ready s pc x y) (p : BitVec 32) :
    Ready (put s .nextPC p) pc x y := by
  constructor <;> simp [put,Std.ExtDHashMap.get?_insert,h.here,h.ra,h.first,h.second,h.priv,h.sec,h.isa]

theorem Ready.tick (h : Ready s pc x y) (p : BitVec 32) :
    Ready (put s .PC p) p x y := by
  constructor <;> simp [put,Std.ExtDHashMap.get?_insert,h.ra,h.first,h.second,h.priv,h.sec,h.isa]

theorem Ready.copy (h : Ready s pc x y) :
    Ready (put s .x10 y) pc y y := by
  constructor <;> simp [put,Std.ExtDHashMap.get?_insert,h.here,h.ra,h.second,h.priv,h.sec,h.isa]

theorem test (h : Ready s 0x80010000#32 x y) :
    sailStep some 0x00a5e463 s = some
      (if y.toNat < x.toNat then put s .nextPC 0x80010008#32 else s) := by
  have eq : zopz0zI_u y x = true ↔ y.toNat < x.toNat := by
    simp [zopz0zI_u, Sail.BitVec.toNatInt]
  have dec := decode_test s h.config
  have rr : retireWord 0x00a5e463 s = execute_BTYPE 8#13 (idx 10) (idx 11) .BLTU s := by
    simp only [retireWord, bind,EStateM.bind,dec]
    rfl
  simp only [sailStep,rr,execute_BTYPE,bind,EStateM.bind,pure,EStateM.pure,
    read10 _ _ h.first,read11 _ _ h.second,eq]
  have sum : 0x80010000#32 + sign_extend (m:=32) 8#13 = 0x80010008#32 := rfl
  by_cases lt : y.toNat < x.toNat
  · simp only [lt,if_true,EStateM.bind,get _ _ _ h.here,sum,jump8 _ _ h.isa]; rfl
  · simp only [lt,if_false]; rfl

theorem move (h : Ready s 0x80010004#32 x y) :
    sailStep some 0x00058513 s = some (put s .x10 y) := by
  have dec := decode_move s h.config
  have rr : retireWord 0x00058513 s = execute_ITYPE 0#12 (idx 11) (idx 10) .ADDI s := by
    simp only [retireWord,bind,EStateM.bind,dec]
    rfl
  have eq : y + sign_extend (m:=32) 0#12 = y := by
    change y + 0#32 = _
    simp
  simp only [sailStep,rr,execute_ITYPE,bind,EStateM.bind,pure,EStateM.pure,
    read11 _ _ h.second,eq]
  rfl

theorem ret (h : Ready s 0x80010008#32 x y) (link : s.regs.get? .nextPC = some 0x8001000c#32) :
    sailStep some 0x00008067 s = some (put s .nextPC 0#32) := by
  have dec := decode_return s h.config
  have rr : retireWord 0x00008067 s = execute_JALR 0#12 (idx 1) (idx 0) s := by
    simp only [retireWord, bind,EStateM.bind,dec]
    rfl
  have target : Sail.BitVec.update (0#32 + sign_extend (m:=32) 0#12) 0 0#1 = 0#32 := rfl
  simp only [sailStep,rr,execute_JALR,update_elp_state,landing_guard _ h.config,get_next_pc,
    bind,EStateM.bind,pure,EStateM.pure,if_false,Bool.false_eq_true,
    get _ _ _ link,read1 _ _ h.ra,target,jump0 _ _ h.isa]
  rfl

def Returns (result : Option CPU) (x y : BitVec 32) : Prop :=
  ∃ t, result = some t ∧ Ready t 0#32 x y

theorem finish (h : Ready s 0x80010008#32 x y) (n : Nat) :
    Returns (run (n+1) s) x y := by
  let c := put s .nextPC 0x8001000c#32
  have hc : Ready c 0x80010008#32 x y := h.stage _
  have ok : c.regs.get? .nextPC = some 0x8001000c#32 := by simp [c,put]
  have done : Ready (put (put c .nextPC 0#32) .PC 0#32) 0#32 x y :=
    (hc.stage _).tick _
  refine ⟨_,?_,done⟩
  rw [run]
  simp only [h.here,Option.bind_eq_bind,Option.bind_some]
  change (sailStep some 0x00008067 c).bind _ = _
  rw [ret hc ok]
  have zero : (put c .nextPC 0#32).regs.get? .nextPC = some 0#32 := by simp [put]
  simp only [Option.bind_some,zero]
  rw [run]
  simp [done.here]

theorem copy_finish (h : Ready s 0x80010004#32 x y) :
    Returns (run 2 s) y y := by
  let c := put s .nextPC 0x80010008#32
  have hc : Ready c 0x80010004#32 x y := h.stage _
  have ok : (put c .x10 y).regs.get? .nextPC = some 0x80010008#32 := by
    simp [c,put,Std.ExtDHashMap.get?_insert]
  rw [run]
  simp only [h.here,Option.bind_eq_bind,Option.bind_some]
  change Returns ((sailStep some 0x00058513 c).bind _) _ _
  rw [move hc]
  simp only [Option.bind_some,ok]
  exact finish (hc.copy.tick _) 0

theorem program (h : Ready s 0x80010000#32 x y) :
    Returns (run 3 s) (if y.toNat < x.toNat then x else y) y := by
  let c := put s .nextPC 0x80010004#32
  have hc : Ready c 0x80010000#32 x y := h.stage _
  have ok : c.regs.get? .nextPC = some 0x80010004#32 := by simp [c,put]
  have taken : (put c .nextPC 0x80010008#32).regs.get? .nextPC = some 0x80010008#32 := by
    simp [put]
  rw [run]
  simp only [h.here,Option.bind_eq_bind,Option.bind_some]
  change Returns ((sailStep some 0x00a5e463 c).bind _) _ _
  rw [test hc]
  split
  · simp only [Option.bind_some,taken]
    exact finish ((hc.stage _).tick _) 1
  · simp only [Option.bind_some,ok]
    exact copy_finish (hc.tick _)

/-- Agreement on the return value for all inputs. Both machines fetch
the same immutable byte image. The Sail run is bounded by three steps.
The local theorem includes its own termination and frame conditions. -/
theorem same_binary (x y z : Nat) (localState : State) (cpu : CPU)
    (h : Ready cpu (BitVec.ofNat 32 CBigger.image.entry)
      (BitVec.ofNat 32 x) (BitVec.ofNat 32 y)) :
    RV2Lean.Correct CBigger.image (RV2Lean.enter CBigger.image.entry x y z localState)
      (max (mask x) (mask y)) ∧
    ∃ t, run 3 cpu = some t ∧ t.regs.get? .PC = some 0#32 ∧
      ∃ v : BitVec 32, t.regs.get? .x10 = some v ∧
        v.toNat = CBigger.scalar x y z ∧ v.toNat = max (mask x) (mask y) := by
  have eq : CBigger.scalar x y z = max (mask x) (mask y) := by
    unfold CBigger.scalar
    split <;> omega
  have cert := CBigger.scalar_correct x y z localState
  rw [eq] at cert
  obtain ⟨t,ht,ready⟩ := program h
  refine ⟨cert,t,ht,ready.here,_,ready.first,?_⟩
  rw [← eq]
  constructor <;>
    change (if mask y < mask x then BitVec.ofNat 32 x else BitVec.ofNat 32 y).toNat =
           (if mask y < mask x then mask x else mask y) <;>
    split <;> rfl
end

open Lean in
run_meta do
  -- Correspondence pins the exact dispatcher dependencies of add_word.
  let pinned ← collectAxioms ``Bridge.add_word
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``inhabited, ``same_binary, ``program, ``test, ``move, ``ret, ``CBigger.scalar_correct, ``CBigger.correspondence] do
    let actual ← collectAxioms name
    let localOnly := name.getRoot == `CBigger || name == ``inhabited
    let allowed := if localOnly then standard else pinned.toList
    unless actual.all allowed.contains && (localOnly || pinned.all actual.contains) do
      throwError "Unexpected dependencies for {name} in {actual}"
    logInfo m!"{name} checked with {actual.size} transitive axioms"
end Bridge.Maximum
