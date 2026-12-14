import Decoder
import Generated.IMCCBigger

open Sail LeanRV32D.Functions Machine.RiscV
namespace Bridge.Mixed
noncomputable section
open Bridge.Maximum (put get read1 read10 read11 jump0)

set_option maxRecDepth 65000
set_option maxHeartbeats 4000000

/-- Halfword fetch uses the width bits in the low byte. As in RV2Lean,
    only packet starts are legal targets in this immutable image. -/
def locate : List RV2Lean.C.Packet → Nat → Option (Nat × Nat)
  | [], _ => none
  | .half lo hi :: ps, n =>
    if lo.val % 4 = 3 then none else
    if n = 0 then some (2, lo.val + 256 * hi.val) else
    if n < 2 then none else locate ps (n-2)
  | .full bytes :: ps, n =>
    if bytes.1.val % 4 ≠ 3 then none else
    if n = 0 then some (4, RV2Lean.word bytes) else
    if n < 4 then none else locate ps (n-4)

def fetch (image : RV2Lean.C.Image) (pc : BitVec 32) : Option (Nat × Nat) :=
  if image.base ≤ pc.toNat ∧ pc.toNat % 2 = 0 then
    locate image.text (pc.toNat - image.base)
  else none

/-- The compressed dispatcher returns ExecuteAs for Zca instructions.
    As in Sail's Step module, dispatch the expansion exactly once. -/
def retireHalf (w : Nat) : SailM ExecutionResult := do
  match ← Decoder.expandHalf w with
  | .ExecuteAs base => execute base
  | r => pure r

theorem dispatchHalf {w : Nat} (ok : Decoder.HalfOK w) {s : CPU} (cfg : Decoder.Config s) :
    retireHalf w s = execute (Decoder.lower ((RV2Lean.C.decode16 w).getD .ebreak)) s := by
  simp only [retireHalf,bind,EStateM.bind,ok.2.2 s cfg]

def issue (width w : Nat) (cpu : CPU) : Option CPU :=
  if width = 4 then sailStep some w cpu
  else if width = 2 then
    match retireHalf w cpu with
    | .ok (.Retire_Success _) t => some t
    | _ => none
  else none

def run (image : RV2Lean.C.Image) (fuel : Nat) (s : CPU) : Option CPU := do
  let pc ← s.regs.get? .PC
  if pc == 0#32 then return s
  match fuel with
  | 0 => none
  | n+1 =>
    let (width,w) ← fetch image pc
    let t ← issue width w (put s .nextPC (pc + BitVec.ofNat 32 width))
    let dest ← t.regs.get? .nextPC
    run image n (put t .PC dest)

theorem enabled (s : CPU) (h : s.regs.get? .misa = some 0x40001104#32) :
    currentlyEnabled .Ext_Zca s = .ok true s := by
  rw [currentlyEnabled,currentlyEnabled]
  simp only [bind,EStateM.bind,get _ _ _ h,pure,EStateM.pure]
  rw [hartSupports]
  cases hartSupports .Ext_C <;> rfl

theorem decode_test (s : CPU) (cfg : Configured s) :
    encdec_backwards 0x00a5e363#32 s = .ok (.BTYPE (6#13, idx 10, idx 11, .BLTU)) s := by
  have hp := pause_guard s
  have hl := landing_guard s cfg
  sailQuery [hp]
  sailQuery [hl]
  rfl

theorem decode_move (s : CPU) (isa : s.regs.get? .misa = some 0x40001104#32) :
    encdec_compressed_backwards 0x852e#16 s = .ok (.C_MV (idx 10,idx 11)) s := by
  have hc := enabled s isa
  repeat' sailQuery [hc]
  rfl

theorem decode_return (s : CPU) (isa : s.regs.get? .misa = some 0x40001104#32) :
    encdec_compressed_backwards 0x8082#16 s = .ok (.C_JR (idx 1)) s := by
  have hc := enabled s isa
  repeat' sailQuery [hc]
  rfl

theorem jump6 (s : CPU) (isa : s.regs.get? .misa = some 0x40001104#32) :
    jump_to 0x42010006#32 s = .ok RETIRE_SUCCESS (put s .nextPC 0x42010006#32) := by
  have hc := enabled s isa
  repeat' sailQuery [hc]
  rfl

structure Ready (s : CPU) (pc x y : BitVec 32) : Prop where
  here : s.regs.get? .PC = some pc
  ra : s.regs.get? .x1 = some 0#32
  first : s.regs.get? .x10 = some x
  second : s.regs.get? .x11 = some y
  priv : s.regs.get? .cur_privilege = some Privilege.Machine
  sec : s.regs.get? .mseccfg = some 0#64
  isa : s.regs.get? .misa = some 0x40001104#32

/-- A concrete witness for the entry conditions at every pair of input words. -/
theorem inhabited (x y : BitVec 32) : ∃ s, Ready s 0x42010000#32 x y := by
  let empty : CPU := ⟨∅,(),∅,(),0,#[]⟩
  let a := put (put (put empty .PC 0x42010000#32) .x1 0#32) .x10 x
  let b := put (put (put a .x11 y) .cur_privilege .Machine) .mseccfg 0#64
  refine ⟨put b .misa 0x40001104#32, ?_⟩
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

theorem Ready.write10 (h : Ready s pc x y) (z : BitVec 32) :
    Ready (put s .x10 z) pc z y := by
  constructor <;> simp [put,Std.ExtDHashMap.get?_insert,h.here,h.ra,h.second,h.priv,h.sec,h.isa]

theorem test (h : Ready s 0x42010000#32 x y) :
    sailStep some 0x00a5e363 s = some
      (if y.toNat < x.toNat then put s .nextPC 0x42010006#32 else s) := by
  have eq : zopz0zI_u y x = true ↔ y.toNat < x.toNat := by
    simp [zopz0zI_u, Sail.BitVec.toNatInt]
  have dec := decode_test s h.config
  have rr : retireWord 0x00a5e363 s = execute_BTYPE 6#13 (idx 10) (idx 11) .BLTU s := by
    simp only [retireWord, bind,EStateM.bind,dec]
    rfl
  simp only [sailStep,rr,execute_BTYPE,bind,EStateM.bind,pure,EStateM.pure,
    read10 _ _ h.first,read11 _ _ h.second,eq]
  have sum : 0x42010000#32 + sign_extend (m:=32) 6#13 = 0x42010006#32 := rfl
  by_cases lt : y.toNat < x.toNat
  · simp only [lt,if_true,EStateM.bind,get _ _ _ h.here,sum,jump6 _ h.isa]; rfl
  · simp only [lt,if_false]; rfl

theorem move (h : Ready s 0x42010004#32 x y) :
    issue 2 0x852e s = some (put s .x10 y) := by
  have dec := decode_move s h.isa
  have rr : retireHalf 0x852e s = execute_RTYPE (idx 11) (idx 0) (idx 10) .ADD s := by
    simp only [retireHalf,Decoder.expandHalf,bind,EStateM.bind,dec]
    rfl
  have z : rX_bits (idx 0) s = .ok 0#32 s := rfl
  simp only [issue,rr,execute_RTYPE,bind,EStateM.bind,pure,EStateM.pure,
    z,read11 _ _ h.second,BitVec.zero_add]
  rfl

theorem ret (h : Ready s 0x42010006#32 x y) (link : s.regs.get? .nextPC = some 0x42010008#32) :
    issue 2 0x8082 s = some (put s .nextPC 0#32) := by
  have dec := decode_return s h.isa
  have rr : retireHalf 0x8082 s = execute_JALR 0#12 (idx 1) (idx 0) s := by
    simp only [retireHalf, Decoder.expandHalf, bind,EStateM.bind,dec]
    rfl
  have target : Sail.BitVec.update (0#32 + sign_extend (m:=32) 0#12) 0 0#1 = 0#32 := rfl
  simp only [issue,rr,execute_JALR,update_elp_state,landing_guard _ h.config,get_next_pc,
    bind,EStateM.bind,pure,EStateM.pure,if_false,Bool.false_eq_true,
    get _ _ _ link,read1 _ _ h.ra,target,jump0 _ _ h.isa]
  rfl

def Returns (result : Option CPU) (x y : BitVec 32) : Prop :=
  ∃ t, result = some t ∧ Ready t 0#32 x y

theorem finish {image : RV2Lean.C.Image} (h : Ready s 0x42010006#32 x y) (n : Nat)
    (last : fetch image 0x42010006#32 = some (2,0x8082)) :
    Returns (run image (n+1) s) x y := by
  let c := put s .nextPC 0x42010008#32
  have hc : Ready c 0x42010006#32 x y := h.stage _
  have ok : c.regs.get? .nextPC = some 0x42010008#32 := by simp [c,put]
  have done : Ready (put (put c .nextPC 0#32) .PC 0#32) 0#32 x y :=
    (hc.stage _).tick _
  refine ⟨_,?_,done⟩
  rw [run]
  simp only [h.here,Option.bind_eq_bind,Option.bind_some]
  rw [last]
  change (issue 2 0x8082 c).bind _ = _
  rw [ret hc ok]
  have zero : (put c .nextPC 0#32).regs.get? .nextPC = some 0#32 := by simp [put]
  simp only [Option.bind_some,zero]
  rw [run]
  simp [done.here]

theorem copy_finish (h : Ready s 0x42010004#32 x y) :
    Returns (run IMCCBigger.image 2 s) y y := by
  let c := put s .nextPC 0x42010006#32
  have hc : Ready c 0x42010004#32 x y := h.stage _
  have ok : (put c .x10 y).regs.get? .nextPC = some 0x42010006#32 := by
    simp [c,put,Std.ExtDHashMap.get?_insert]
  rw [run]
  simp only [h.here,Option.bind_eq_bind,Option.bind_some]
  change Returns ((issue 2 0x852e c).bind _) _ _
  rw [move hc]
  simp only [Option.bind_some,ok]
  exact finish ((hc.write10 _).tick _) 0 rfl

theorem program (h : Ready s 0x42010000#32 x y) :
    Returns (run IMCCBigger.image 3 s) (if y.toNat < x.toNat then x else y) y := by
  let c := put s .nextPC 0x42010004#32
  have hc : Ready c 0x42010000#32 x y := h.stage _
  have ok : c.regs.get? .nextPC = some 0x42010004#32 := by simp [c,put]
  have taken : (put c .nextPC 0x42010006#32).regs.get? .nextPC = some 0x42010006#32 := by
    simp [put]
  rw [run]
  simp only [h.here,Option.bind_eq_bind,Option.bind_some]
  change Returns ((sailStep some 0x00a5e363 c).bind _) _ _
  rw [test hc]
  split
  · simp only [Option.bind_some,taken]
    exact finish ((hc.stage _).tick _) 1 rfl
  · simp only [Option.bind_some,ok]
    exact copy_finish (hc.tick _)

/-- Agreement on the return value for all inputs. Both machines fetch
the same immutable byte image. The Sail run is bounded by three steps.
The local theorem includes its own termination and frame conditions. -/
theorem same_binary (x y z : Nat) (localState : State) (cpu : CPU)
    (h : Ready cpu (BitVec.ofNat 32 IMCCBigger.image.entry)
      (BitVec.ofNat 32 x) (BitVec.ofNat 32 y)) :
    RV2Lean.C.Correct IMCCBigger.image (RV2Lean.enter IMCCBigger.image.entry x y z localState)
      (max (mask x) (mask y)) ∧
    ∃ t, run IMCCBigger.image 3 cpu = some t ∧ t.regs.get? .PC = some 0#32 ∧
      ∃ v : BitVec 32, t.regs.get? .x10 = some v ∧
        v.toNat = IMCCBigger.scalar x y z ∧ v.toNat = max (mask x) (mask y) := by
  have eq : IMCCBigger.scalar x y z = max (mask x) (mask y) := by
    unfold IMCCBigger.scalar
    simp only [Nat.zero_add,RV2Lean.mask_mask]
    split <;> omega
  have cert := IMCCBigger.scalar_correct x y z localState
  rw [eq] at cert
  obtain ⟨t,ht,ready⟩ := program h
  refine ⟨cert,t,ht,ready.here,_,ready.first,?_⟩
  have mx : max (mask x) (mask y) = if mask y < mask x then mask x else mask y := by
    split <;> omega
  rw [eq,mx]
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
  for name in [``dispatchHalf, ``inhabited, ``same_binary, ``program, ``test, ``move, ``ret, ``IMCCBigger.scalar_correct, ``IMCCBigger.correspondence] do
    let actual ← collectAxioms name
    let localOnly := name.getRoot == `IMCCBigger || name == ``inhabited
    let allowed := if localOnly then standard else pinned.toList
    unless actual.all allowed.contains && (localOnly || pinned.all actual.contains) do
      throwError "Unexpected dependencies for {name} in {actual}"
    logInfo m!"{name} checked with {actual.size} transitive axioms"
end Bridge.Mixed
