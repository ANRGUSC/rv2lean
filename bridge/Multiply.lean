import Mixed
import Generated.IMCCMix

open Sail LeanRV32D.Functions Machine.RiscV
namespace Bridge.Mixed
noncomputable section
open Bridge.Maximum (put get read10 read11)
set_option maxRecDepth 65000
set_option maxHeartbeats 4000000

theorem mul_word : Decoder.WordOK 0x02a58533 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s cfg
  have hp := pause_guard s
  have hl := landing_guard s cfg.toConfigured
  have hm := Decoder.enabledM s cfg
  have hu := Decoder.enabledMul s cfg
  repeat' sailQuery [hp hl hm hu]
  rfl

theorem add_half : Decoder.HalfOK 0x9532 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro s cfg
  have hc := enabled s cfg.isa
  repeat' sailQuery [hc]
  rfl

theorem read12 (s : CPU) (z : BitVec 32) (h : s.regs.get? .x12 = some z) :
    rX_bits (idx 12) s = .ok z s := by
  have e := get _ _ _ h
  change (do let v ← (readReg Register.x12 : SailM (BitVec 32))
             pure v) s = _
  simp only [bind,EStateM.bind,e,pure,EStateM.pure]

variable {s : CPU} {x y z : BitVec 32}

theorem mul (h : Ready s 0x42010000#32 x y) :
    issue 4 0x02a58533 s = some (put s .x10 (y*x)) := by
  have cfg : Decoder.Config s := ⟨h.config,h.isa⟩
  have rr : retireWord 0x02a58533 s =
      execute_MUL (idx 10) (idx 11) (idx 10) ⟨.Low,.Signed,.Signed⟩ s :=
    Decoder.dispatch mul_word cfg
  have prod : mult_to_bits_half (l := LeanRV32D.Functions.xlen) .Signed .Signed y x .Low = y*x := by
    simp [mult_to_bits_half, to_bits_truncate, get_slice_int, Sail.BitVec.extractLsb,
      LeanRV32D.Functions.xlen]
    have low (i : Int) : BitVec.extractLsb 31 0 (BitVec.extractLsb' 0 64 (BitVec.ofInt 65 i)) =
        BitVec.ofInt 32 i := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.extractLsb]
      omega
    rw [low,BitVec.ofInt_mul,BitVec.ofInt_toInt,BitVec.ofInt_toInt]
  change sailStep some 0x02a58533 s = _
  simp only [sailStep,rr,execute_MUL,bind,EStateM.bind,pure,EStateM.pure,
    read10 _ _ h.first,read11 _ _ h.second,prod]
  rfl

theorem accumulate (h : Ready s 0x42010004#32 x y) (hz : s.regs.get? .x12 = some z) :
    issue 2 0x9532 s = some (put s .x10 (x+z)) := by
  have cfg : Decoder.Config s := ⟨h.config,h.isa⟩
  have rr : retireHalf 0x9532 s = execute_RTYPE (idx 12) (idx 10) (idx 10) .ADD s :=
    dispatchHalf add_half cfg
  simp only [issue,rr,execute_RTYPE,bind,EStateM.bind,pure,EStateM.pure,
    read10 _ _ h.first,read12 _ _ hz]
  rfl

theorem mul_add (h : Ready s 0x42010000#32 x y) (hz : s.regs.get? .x12 = some z) :
    Returns (run IMCCMix.image 3 s) (y*x+z) y := by
  let a := put s .nextPC 0x42010004#32
  let b := put (put a .x10 (y*x)) .PC 0x42010004#32
  let c := put b .nextPC 0x42010006#32
  have ha : Ready a 0x42010000#32 x y := h.stage _
  have hc : Ready c 0x42010004#32 (y*x) y := ((ha.write10 _).tick _).stage _
  have zc : c.regs.get? .x12 = some z := by
    simp [c,b,a,put,Std.ExtDHashMap.get?_insert,hz]
  have n1 : (put a .x10 (y*x)).regs.get? .nextPC = some 0x42010004#32 := by
    simp [a,put,Std.ExtDHashMap.get?_insert]
  have n2 : (put c .x10 (y*x+z)).regs.get? .nextPC = some 0x42010006#32 := by
    simp [c,put,Std.ExtDHashMap.get?_insert]
  rw [run]
  simp only [h.here,Option.bind_eq_bind,Option.bind_some]
  change Returns ((issue 4 0x02a58533 a).bind _) _ _
  rw [mul ha]
  simp only [Option.bind_some,n1]
  change Returns (run IMCCMix.image 2 b) _ _
  have hb : Ready b 0x42010004#32 (y*x) y := (ha.write10 _).tick _
  rw [run]
  simp only [hb.here,Option.bind_eq_bind,Option.bind_some]
  change Returns ((issue 2 0x9532 c).bind _) _ _
  rw [accumulate hc zc]
  simp only [Option.bind_some,n2]
  exact finish ((hc.write10 _).tick _) 0 rfl

theorem mul_entry (x y z : BitVec 32) :
    ∃ s, Ready s 0x42010000#32 x y ∧ s.regs.get? .x12 = some z := by
  obtain ⟨s,h⟩ := inhabited x y
  refine ⟨put s .x12 z,?_,by simp [put]⟩
  constructor <;> simp [put,Std.ExtDHashMap.get?_insert,h.here,h.ra,h.first,h.second,h.priv,h.sec,h.isa]

theorem mix_binary (x y z : Nat) (state : State) (cpu : CPU)
    (h : Ready cpu (BitVec.ofNat 32 IMCCMix.image.entry) (BitVec.ofNat 32 x) (BitVec.ofNat 32 y))
    (hz : cpu.regs.get? .x12 = some (BitVec.ofNat 32 z)) :
    RV2Lean.C.Correct IMCCMix.image (RV2Lean.enter IMCCMix.image.entry x y z state)
      (IMCCMix.scalar x y z) ∧
    ∃ t, run IMCCMix.image 3 cpu = some t ∧ t.regs.get? .PC = some 0#32 ∧
      ∃ v : BitVec 32, t.regs.get? .x10 = some v ∧ v.toNat = IMCCMix.scalar x y z := by
  obtain ⟨t,done,ht⟩ := mul_add h hz
  refine ⟨IMCCMix.scalar_correct x y z state,t,done,ht.here,_,ht.first,?_⟩
  rw [BitVec.toNat_add,BitVec.toNat_mul]
  rfl

end

open Lean in
run_meta do
  let pinned ← collectAxioms ``Bridge.add_word
  for name in [``mul_entry,``mix_binary,``mul_add,``mul,``accumulate,``IMCCMix.scalar_correct,``IMCCMix.correspondence] do
    let actual ← collectAxioms name
    let localOnly := name.getRoot == `IMCCMix || name == ``mul_entry
    let allowed := if localOnly then [``propext,``Classical.choice,``Quot.sound] else pinned.toList
    unless actual.all allowed.contains && (localOnly || pinned.all actual.contains) do
      throwError "Unexpected dependencies for {name} in {actual}"
    logInfo m!"{name} checked with {actual.size} transitive axioms"
end Bridge.Mixed
