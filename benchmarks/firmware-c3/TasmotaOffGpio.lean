import TasmotaOffDriverImage
import TasmotaOffSymbolic

/-!
TS-D compiled GPIO hardware boundary, Athom V3 provisioning, and pin-map uniqueness.

This module proves three compiled properties directly against the linked TS-D RV32IMC
instruction windows (`TasmotaOff.fullCode`, verified against the original TS-D ELF/BIN pair)
on ANY `C3.Board` satisfying the initial register/memory assumptions and permission oracle:

1. **`digitalWrite_to_mmio`**: compiled `digitalWrite(5, level)` -> `perimanGetPinBus(5, 1)`
   -> `gpio_set_level(5, level)` executes through the actual ESP32-C3 hardware MMIO store:
   - `level = false` writes `0x20` (`1 <<< 5`) to `GPIO_OUT_W1TC_REG` (`0x6000400c`) and
     leaves `GPIO_OUT_W1TS_REG` (`0x60004008`) untouched.
   - `level = true` writes `0x20` (`1 <<< 5`) to `GPIO_OUT_W1TS_REG` (`0x60004008`) and
     leaves `GPIO_OUT_W1TC_REG` (`0x6000400c`) untouched.
   - Every unrelated byte of RAM/MMIO outside the stack frame and that single 4-byte register
     is preserved identically, and all callee-saved registers (`sp`, `gp`, `s0..s11`) are
     preserved. Only the ESP32-C3 mask-ROM `__lshrdi3` helper (`0x40000830`) is abstracted.

2. **`athom_gpio_provisioning`**: compiled `TemplateGpios` + inlined `GpioInit`
   (`0x42005ad0 .. 0x42005b86`) on the configured Athom V3 `PG03V3-US16A-TAS` template
   (`GPIO3=32 Button1`, `GPIO5=224/256 Relay1/Relay1i`, `GPIO6=576 LedLink_i`,
   `GPIO20=3104 CSE7766_RX`) populates `TasmotaGlobal.gpio_pin[0..21]` (`0x3fc906b4`) with
   `{3: 32, 5: 0x00e0, 6: 544, 20: 3104}` (all other 18 pins zero), sets
   `TasmotaGlobal.rel_inverted` (`0x3fc90688`) to `if inverted then 1 else 0`, and sets
   `TasmotaGlobal.ledlnk_inverted` (`0x3fc90777`) to `1`. Only ROM `memset` (`0x40000354`)
   and `FUNC_PIN_STATE` (`201`) driver/sensor decline are abstracted.

3. **`athom_pin_lookup` & `athom_pin_uniqueness`**: on the provisioned Athom V3 `gpio_pin`
   array, compiled `Pin(7, 0)` returns `5` (`GPIO5`), compiled `PinUsed(7, 0)` returns `1`,
   and for every `idx : Fin 32` with `idx.val ≠ 0`, compiled `PinUsed(7, idx)` returns `0`.
-/
namespace TasmotaOff.Gpio
open RV2Lean Machine.RiscV Tasmota TasmotaOff.Symbolic

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

-- =========================================================================
-- Shared address constants and permission oracle
-- =========================================================================

def gpVal : Nat := 0x3fc8d400
def gpioContextPtr : Nat := TasmotaOff.linkedGpioContext   -- gp - 648
def gpioHalDevPtr : Nat := TasmotaOff.linkedGpioHal    -- pointed to by gpio_context; holds 0x60004000
def gpioRegBase : Nat := TasmotaOff.linkedGpioBase
def gpioW1TS : Nat := 0x60004008         -- GPIO_OUT_W1TS_REG (set output bits)
def gpioW1TC : Nat := 0x6000400c         -- GPIO_OUT_W1TC_REG (clear output bits)
def perimanPin5Type : Nat := 0x3fc9631c  -- pins[5].type (ESP32_BUS_TYPE_GPIO = 1)
def perimanPin5Bus : Nat := 0x3fc96324   -- pins[5].bus (non-null bus handle)
def gpio5BusHandle : Nat := 5 + 1  -- pinMode passes pin + 1 to perimanSetPinBus
def gpioPinArray : Nat := globalBase + 0xe8     -- 0x3fc906b4 (22 × uint16)
def gpioPinTemp : Nat := globalBase + 0x114     -- 0x3fc906e0 (22 × uint16)
def relInvertedAddr : Nat := globalBase + 0xbc  -- 0x3fc90688
def ledLnkInvAddr : Nat := globalBase + 0x1ab   -- 0x3fc90777

/-- Permission oracle for TS-D DRAM, DROM, and ESP32-C3 GPIO W1TS/W1TC MMIO registers. -/
def tsPerm (p n : Nat) (w : Bool) : Bool :=
  if n == 0 || p % n != 0 then false
  else if 0x3fc80000 ≤ p && p + n ≤ 0x3fce0000 then true
  else if !w && 0x3c170000 ≤ p && p + n ≤ 0x3c200000 then true
  else if w && n == 4 && (p == gpioW1TS || p == gpioW1TC) then true
  else false

/-- No unaligned loads needed anywhere in GPIO, provisioning, or pin lookup. -/
def noUnaligned (_ : Nat) : Bool := false

/-- Standard callee-saved symbolic register file (`ra` = sym 1, `s0..s11` = sym 8..27). -/
def initCalleeRegs (sp0 a0 a1 a2 : Nat) : RegTree SVal :=
  RegTree.ofFn fun r =>
    match r.val with
    | 0 => .lit 0
    | 1 => .sym 1
    | 2 => .lit sp0
    | 3 => .lit gpVal
    | 8 => .sym 8
    | 9 => .sym 9
    | 10 => .lit a0
    | 11 => .lit a1
    | 12 => .lit a2
    | 18 => .sym 18
    | 19 => .sym 19
    | 20 => .sym 20
    | 21 => .sym 21
    | 22 => .sym 22
    | 23 => .sym 23
    | 24 => .sym 24
    | 25 => .sym 25
    | 26 => .sym 26
    | 27 => .sym 27
    | _ => .unk

/-- The Athom V3 `PG03V3-US16A-TAS` runtime `TasmotaGlobal.gpio_pin[0..21]` table
(`0x3fc906b4`, 44 bytes): GPIO3=Button1(32), GPIO5=Relay1(224=0x00e0),
GPIO6=LedLink(544=0x0220), GPIO20=CSE7766_RX(3104=0x0c20), all other 18 pins unused (0). -/
def athomGpioPinBytes : List (Nat × SByte) :=
  (List.range 22).flatMap fun i =>
    let v := if i == 3 then 32 else if i == 5 then 224
             else if i == 6 then 544 else if i == 20 then 3104 else 0
    halfLit (gpioPinArray + 2 * i) v

-- =========================================================================
-- 1. Compiled digitalWrite(5, level) -> perimanGetPinBus -> gpio_set_level -> MMIO
-- =========================================================================

/-- Explicit ESP32-C3 mask-ROM contract for `__lshrdi3` (`0x40000830`) on
64-bit unsigned right shift `(0x3fffff : uint64) >> 5 = 0x1ffff`.
Preserves all memory, `sp`, `gp`, and callee-saved registers, and returns to `ra`. -/
def lshrdi3Step (b : C3.Board) : Option C3.Board := do
  guard (!b.cpu.halted && b.cpu.trap.isNone)
  guard (b.cpu.pc == 0x40000830)
  guard (read b.cpu 10 == 0x3fffff && read b.cpu 11 == 0 && read b.cpu 12 == 5)
  let c1 := write b.cpu 10 0x1ffff
  let c2 := write c1 11 0
  return {b with cpu := {c2 with pc := read b.cpu 1}}

/-- Symbolic counterpart of `lshrdi3Step`. -/
def symLshrdi3 (st : SymState) : Option SymState := do
  guard (st.pc == .lit 0x40000830)
  let .lit a0 := st.rd 10 | none
  let .lit a1 := st.rd 11 | none
  let .lit a2 := st.rd 12 | none
  guard (mask a0 == 0x3fffff && mask a1 == 0 && mask a2 == 5)
  let .lit ra := st.rd 1 | none
  let st1 : SymState := {st with pc := .lit (mask ra), regs := st.wr 10 (.lit 0x1ffff)}
  return {st1 with regs := st1.wr 11 (.lit 0)}

private theorem of_guard {p : Prop} [Decidable p] {u : Unit} (h : guard p = some u) : p := by
  by_cases hp : p
  · exact hp
  · simp [guard, hp] at h

private theorem mem_of_lookup_some {α β} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.lookup] at h
    by_cases hak : (a == k) = true
    · have hae : a = k := eq_of_beq hak
      subst hae
      simp only [hak, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    · have hakf : (a == k) = false := Bool.eq_false_iff.mpr hak
      simp only [hakf] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem symLshrdi3_sound {env : Nat → Nat} {b0 b : C3.Board} {st st' : SymState}
    (hm : Matches env b0 b st) (hs : symLshrdi3 st = some st') :
    ∃ b', lshrdi3Step b = some b' ∧ Matches env b0 b' st' := by
  simp only [symLshrdi3, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨_, hpc, hrest⟩ := hs
  have hpcEq : st.pc = .lit 0x40000830 := eq_of_beq (of_guard hpc)
  have hbpc : b.cpu.pc = 0x40000830 := by have := hm.pc; rw [hpcEq] at this; exact this
  cases ha0 : st.rd 10 <;> simp [ha0] at hrest
  rename_i a0
  cases ha1 : st.rd 11 <;> simp [ha1] at hrest
  rename_i a1
  cases ha2 : st.rd 12 with
  | sym _ => simp [ha2] at hrest
  | unk => simp [ha2] at hrest
  | lit a2 =>
  simp only [ha2, Option.bind_eq_some_iff] at hrest
  obtain ⟨_, hargs, hrest2⟩ := hrest
  obtain ⟨⟨h0v, h1v⟩, h2v⟩ := of_guard hargs
  have hb0 : read b.cpu 10 = 0x3fffff := by have := hm.regs 10; rw [ha0] at this; rw [this, h0v]
  have hb1 : read b.cpu 11 = 0 := by have := hm.regs 11; rw [ha1] at this; rw [this, h1v]
  have hb2 : read b.cpu 12 = 5 := by have := hm.regs 12; rw [ha2] at this; rw [this, h2v]
  cases hra : st.rd 1 <;> simp [hra] at hrest2
  rename_i ra
  subst hrest2
  have hbra : read b.cpu 1 = mask ra := by have := hm.regs 1; rw [hra] at this; exact this
  have h10z : (10 : Reg) ≠ 0 := by decide
  have h11z : (11 : Reg) ≠ 0 := by decide
  refine ⟨{b with cpu := {write (write b.cpu 10 0x1ffff) 11 0 with pc := read b.cpu 1}}, ?_, ?_⟩
  · simp [lshrdi3Step, hm.halted, hm.trap, hbpc, hb0, hb1, hb2, guard]
  · refine ⟨?_, ?_, ?_, ?_, hm.regions, hm.io, hm.mem, hm.frame, hm.trace, hm.dirtyMem⟩
    · simp [Machine.RiscV.write, hm.halted]
    · simp [Machine.RiscV.write, hm.trap]
    · simp [SPC.ok, hbra]
    · intro r
      unfold SymState.rd SymState.wr Machine.RiscV.read Machine.RiscV.write
      by_cases hr0 : r = 0
      · subst hr0; simp [SVal.ok, mask]
      · simp only [hr0, h10z, h11z, ↓reduceIte, RegTree.get_set]
        by_cases hr11 : r = 11
        · subst hr11; simp [SVal.ok, mask, modulus]
        · have h11r : (11 : Reg) ≠ r := Ne.symm hr11
          simp only [hr11, h11r, ↓reduceIte]
          by_cases hr10 : r = 10
          · subst hr10; simp [SVal.ok, mask, modulus]
          · have h10r : (10 : Reg) ≠ r := Ne.symm hr10
            simp only [hr10, h10r, ↓reduceIte]
            have := hm.regs r
            simpa [SymState.rd, Machine.RiscV.read, hr0] using this

/-- Concrete board execution for the GPIO boundary: executes compiled `TasmotaOff.fullCode`
instructions, dispatching only `0x40000830` to the explicit ROM `__lshrdi3` contract. -/
def gpioStep (b : C3.Board) : Option C3.Board :=
  if b.cpu.pc == 0x40000830 then lshrdi3Step b
  else boardStep TasmotaOff.fullCode noUnaligned b

def gpioRun : Nat → C3.Board → Option C3.Board
  | 0, b => some b
  | n + 1, b => do gpioRun n (← gpioStep b)

theorem gpioRun_add (m n : Nat) (b : C3.Board) :
    gpioRun (m + n) b = (gpioRun m b).bind (gpioRun n) := by
  induction m generalizing b with
  | zero => simp [gpioRun]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [gpioRun, Option.bind_eq_bind]
    cases gpioStep b with
    | none => rfl
    | some c => exact ih c

private theorem gpioStep_of_boardStep {b b' : C3.Board}
    (hne : b.cpu.pc ≠ 0x40000830) (h : boardStep TasmotaOff.fullCode noUnaligned b = some b') :
    gpioStep b = some b' := by
  have hneB : (b.cpu.pc == 0x40000830) = false := beq_false_of_ne hne
  simp [gpioStep, hneB, h]

/-- Symbolic multi-step for `gpioStep`. -/
def symGpioStep (st : SymState) : Option SymState :=
  if st.pc == .lit 0x40000830 then symLshrdi3 st
  else symStep TasmotaOff.fullCode tsPerm noUnaligned st

def symGpioRun : Nat → SymState → Option SymState
  | 0, st => some st
  | n + 1, st => do symGpioRun n (← symGpioStep st)

theorem symGpioRun_sound {env : Nat → Nat} {b0 b : C3.Board} {st st' : SymState} {n : Nat}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hm : Matches env b0 b st) (hs : symGpioRun n st = some st') :
    ∃ b', gpioRun n b = some b' ∧ Matches env b0 b' st' := by
  induction n generalizing b st with
  | zero => simp [symGpioRun] at hs; subst hs; exact ⟨b, rfl, hm⟩
  | succ n ih =>
    simp only [symGpioRun, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨mid, h1, h2⟩ := hs
    by_cases hrom : (st.pc == .lit 0x40000830) = true
    · have hpcEq : st.pc = .lit 0x40000830 := eq_of_beq hrom
      have hbpc : b.cpu.pc = 0x40000830 := by have := hm.pc; rw [hpcEq] at this; exact this
      simp only [symGpioStep, hrom, ↓reduceIte] at h1
      obtain ⟨bm, hbm, hmm⟩ := symLshrdi3_sound hm h1
      have hgs : gpioStep b = some bm := by simp [gpioStep, hbpc, hbm]
      obtain ⟨bf, hbf, hmf⟩ := ih hmm h2
      exact ⟨bf, by simp [gpioRun, hgs, hbf], hmf⟩
    · have hne : st.pc ≠ .lit 0x40000830 := fun e => hrom (by simp [e])
      have hromF : (st.pc == .lit 0x40000830) = false := Bool.eq_false_iff.mpr hrom
      simp only [symGpioStep, hromF, Bool.false_eq_true, ↓reduceIte] at h1
      have hbne : b.cpu.pc ≠ 0x40000830 := by
        cases hpc : st.pc with
        | sym _ => simp [symStep, hpc] at h1
        | lit p =>
          have hbp : b.cpu.pc = p := by have := hm.pc; rw [hpc] at this; exact this
          rw [hbp]; intro e; subst e; exact hne hpc
      obtain ⟨bm, hbm, hmm⟩ := symStep_sound hperm heven hm h1
      have hgs := gpioStep_of_boardStep hbne hbm
      obtain ⟨bf, hbf, hmf⟩ := ih hmm h2
      exact ⟨bf, by simp [gpioRun, hgs, hbf], hmf⟩

/-- Memory prerequisites for `digitalWrite(5, level)` at stack pointer `sp0`:
periman `pins[5]` configured as `ESP32_BUS_TYPE_GPIO` (`1`) with non-null bus handle,
`gpio_context` pointing to ESP32-C3 GPIO peripheral base `0x60004000`, and 192 bytes of stack. -/
def digitalWriteMem (sp0 busHandle : Nat) : List (Nat × SByte) :=
  wordLit perimanPin5Type 1 ++
  wordLit perimanPin5Bus busHandle ++
  wordLit gpioContextPtr gpioHalDevPtr ++
  wordLit gpioHalDevPtr gpioRegBase ++
  unkRegion (sp0 - 192) 192

def digitalWriteInit (sp0 busHandle : Nat) (level : Bool) : SymState :=
  { pc := .lit 0x420b8916
    regs := initCalleeRegs sp0 5 (if level then 1 else 0) 0
    mem := MemTree.ofList (digitalWriteMem sp0 busHandle)
    dirty := .empty }

def digitalWriteSteps (level : Bool) : Nat := if level then 120 else 121

/-- Post-state check for `digitalWrite(5, level)`: returns to symbolic `ra`, preserves `sp`,
`gp`, and `s0..s11`, writes `0x20` (`1 <<< 5`) to `W1TC` (`level = false`) or `W1TS`
(`level = true`), and writes nothing outside `[sp0 - 192, sp0)` and that 4-byte MMIO word. -/
def digitalWritePostOk (sp0 : Nat) (level : Bool) (st : SymState) : Bool :=
  let targetReg := if level then gpioW1TS else gpioW1TC
  decide (st.gpio = some [.store targetReg 4 0x20]) &&
  st.pc == .sym 1 &&
  st.rd 2 == .lit sp0 &&
  st.rd 3 == .lit gpVal &&
  st.rd 8 == .sym 8 && st.rd 9 == .sym 9 &&
  st.rd 18 == .sym 18 && st.rd 19 == .sym 19 &&
  st.rd 20 == .sym 20 && st.rd 21 == .sym 21 &&
  st.rd 22 == .sym 22 && st.rd 23 == .sym 23 &&
  st.rd 24 == .sym 24 && st.rd 25 == .sym 25 &&
  st.rd 26 == .sym 26 && st.rd 27 == .sym 27 &&
  st.mem.get targetReg == some (.lit (C3.tx 0x20)) &&
  st.mem.get (targetReg + 1) == some (.lit (C3.tx 0)) &&
  st.mem.get (targetReg + 2) == some (.lit (C3.tx 0)) &&
  st.mem.get (targetReg + 3) == some (.lit (C3.tx 0)) &&
  st.dirty.all fun a _ =>
    (sp0 - 192 ≤ a && a < sp0) || (targetReg ≤ a && a < targetReg + 4)

/-- Reusable theorem lifting a kernel-checked `digitalWrite(5, level)` symbolic trace to
a matching `C3.Board` at stack pointer `sp0 ≤ 0x3fce0000`. -/
theorem digitalWrite_at_sp {sp0 busHandle : Nat} {level : Bool}
    (hsp : sp0 ≤ 0x3fce0000)
    (hcheck : (symGpioRun (digitalWriteSteps level) (digitalWriteInit sp0 busHandle level)).map
      (digitalWritePostOk sp0 level) = some true)
    {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hinit : Matches env b0 b0 (digitalWriteInit sp0 busHandle level)) :
    let targetReg := if level then gpioW1TS else gpioW1TC
    let otherReg := if level then gpioW1TC else gpioW1TS
    ∃ b1, gpioRun (digitalWriteSteps level) b0 = some b1 ∧
      b1.cpu.halted = false ∧ b1.cpu.trap = none ∧
      b1.cpu.pc = mask (env 1) ∧
      read b1.cpu 2 = mask sp0 ∧
      read b1.cpu 3 = mask gpVal ∧
      (∀ r ∈ ([8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List Reg),
        read b1.cpu r = mask (env r.val)) ∧
      gpioTrace b1 = gpioTrace b0 ++ [.store targetReg 4 0x20] ∧
      C3.load b1 targetReg 4 = some 0x20 ∧
      (∀ a, ¬(sp0 - 192 ≤ a ∧ a < sp0) → ¬(targetReg ≤ a ∧ a < targetReg + 4) →
        C3.byteAt b1 a = C3.byteAt b0 a) ∧
      (∀ i < 4, C3.byteAt b1 (otherReg + i) = C3.byteAt b0 (otherReg + i)) := by
  dsimp only
  rw [Option.map_eq_some_iff] at hcheck
  obtain ⟨st1, hrun, hok⟩ := hcheck
  obtain ⟨b1, hbrun, hm1⟩ := symGpioRun_sound hperm heven hinit hrun
  simp only [digitalWritePostOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgpio, hpc⟩, hr2⟩, hr3⟩, hr8⟩, hr9⟩, hr18⟩, hr19⟩, hr20⟩, hr21⟩,
    hr22⟩, hr23⟩, hr24⟩, hr25⟩, hr26⟩, hr27⟩, hm0⟩, hm1_⟩, hm2⟩, hm3⟩, hdirtyAll⟩ := hok
  have htargetMapped : C3.mapped b0 (if level then gpioW1TS else gpioW1TC) 4 false = true := by
    have h4 : tsPerm (if level then gpioW1TS else gpioW1TC) 4 true = true := by
      cases level <;> decide
    have hmw := (hperm _ _ _ h4).2
    simp only [C3.mapped, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.not_true,
      Bool.not_false, true_or, and_true] at hmw ⊢
    obtain ⟨hmod, d, hd, hbounds, _⟩ := hmw
    exact ⟨hmod, d, hd, hbounds⟩
  have hframe : ∀ a, ¬(sp0 - 192 ≤ a ∧ a < sp0) →
      ¬((if level then gpioW1TS else gpioW1TC) ≤ a ∧
        a < (if level then gpioW1TS else gpioW1TC) + 4) →
      C3.byteAt b1 a = C3.byteAt b0 a := by
    intro a hns hnt
    apply hm1.frame
    cases hlu : st1.dirty.get a with
    | none => rfl
    | some sb =>
      have hall := MemTree.all_get hdirtyAll hlu
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
      rcases hall with h1 | h2
      · exact absurd h1 hns
      · exact absurd h2 hnt
  refine ⟨b1, hbrun, hm1.halted, hm1.trap, ?_, ?_, ?_, ?_,
    hm1.trace _ (of_decide_eq_true hgpio), ?_, hframe, ?_⟩
  · have := hm1.pc; rw [hpc] at this; exact this
  · have := hm1.regs 2; rw [hr2] at this; exact this
  · have := hm1.regs 3; rw [hr3] at this; exact this
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have := hm1.regs 8; rw [hr8] at this; exact this
    · have := hm1.regs 9; rw [hr9] at this; exact this
    · have := hm1.regs 18; rw [hr18] at this; exact this
    · have := hm1.regs 19; rw [hr19] at this; exact this
    · have := hm1.regs 20; rw [hr20] at this; exact this
    · have := hm1.regs 21; rw [hr21] at this; exact this
    · have := hm1.regs 22; rw [hr22] at this; exact this
    · have := hm1.regs 23; rw [hr23] at this; exact this
    · have := hm1.regs 24; rw [hr24] at this; exact this
    · have := hm1.regs 25; rw [hr25] at this; exact this
    · have := hm1.regs 26; rw [hr26] at this; exact this
    · have := hm1.regs 27; rw [hr27] at this; exact this
  · have hld := hm1.loadWord htargetMapped hm0 hm1_ hm2 hm3
    change C3.load b1 (if level then gpioW1TS else gpioW1TC) 4 = some 0x20 at hld
    exact hld
  · intro i hi
    apply hframe
    · cases level <;> simp only [gpioW1TC, gpioW1TS, Bool.false_eq_true, ↓reduceIte] <;> omega
    · cases level <;> simp only [gpioW1TC, gpioW1TS, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Kernel-checked `digitalWrite(5, level)` symbolic trace at `sp = 0x3fcc1000`. -/
theorem digitalWrite_check (level : Bool) :
    (symGpioRun (digitalWriteSteps level) (digitalWriteInit sp gpio5BusHandle level)).map
      (digitalWritePostOk sp level) = some true := by
  cases level <;> decide +kernel

/-- Compiled `digitalWrite(5, level)` -> `perimanGetPinBus(5, 1)` -> `gpio_set_level(5, level)`
through the ESP32-C3 hardware MMIO register (`W1TC` for `false`, `W1TS` for `true`) on a board meeting the entry conditions. -/
theorem digitalWrite_to_mmio (level : Bool) {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hinit : Matches env b0 b0 (digitalWriteInit sp gpio5BusHandle level)) :
    let targetReg := if level then gpioW1TS else gpioW1TC
    let otherReg := if level then gpioW1TC else gpioW1TS
    ∃ b1, gpioRun (digitalWriteSteps level) b0 = some b1 ∧
      b1.cpu.halted = false ∧ b1.cpu.trap = none ∧
      b1.cpu.pc = mask (env 1) ∧
      read b1.cpu 2 = mask sp ∧
      read b1.cpu 3 = mask gpVal ∧
      (∀ r ∈ ([8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List Reg),
        read b1.cpu r = mask (env r.val)) ∧
      gpioTrace b1 = gpioTrace b0 ++ [.store targetReg 4 0x20] ∧
      C3.load b1 targetReg 4 = some 0x20 ∧
      (∀ a, ¬(sp - 192 ≤ a ∧ a < sp) → ¬(targetReg ≤ a ∧ a < targetReg + 4) →
        C3.byteAt b1 a = C3.byteAt b0 a) ∧
      (∀ i < 4, C3.byteAt b1 (otherReg + i) = C3.byteAt b0 (otherReg + i)) :=
  digitalWrite_at_sp (by decide) (digitalWrite_check level) hperm heven hinit

-- =========================================================================
-- 2. Compiled Athom V3 GPIO provisioning (`TemplateGpios` + inlined `GpioInit`)
-- =========================================================================

/-- Explicit ESP32-C3 mask-ROM `memset(dst, val, len)` (`0x40000354`) contract for
clearing the 44-byte local `MYIO` buffer inside `TemplateGpios`. -/
def memsetStep (b : C3.Board) : Option C3.Board := do
  guard (!b.cpu.halted && b.cpu.trap.isNone && b.cpu.pc == 0x40000354)
  let dst := read b.cpu 10
  let val := read b.cpu 11
  let len := read b.cpu 12
  guard (len ≤ 64 && 0x3fc80000 ≤ dst && dst + len ≤ 0x3fce0000)
  let rec writeBytes (k : Nat) (cur : C3.Board) : Option C3.Board :=
    match k with
    | 0 => some cur
    | k' + 1 => do
      let next ← C3.store cur (dst + k') 1 val
      writeBytes k' next
  let b1 ← writeBytes len b
  return {b1 with cpu := {write b1.cpu 10 dst with pc := read b.cpu 1}}

/-- Explicit boot-time `FUNC_PIN_STATE` (`201`) decline contract for `XdrvCall(201)` /
`XsnsCall(201)` during `GpioInit`: no driver/sensor claims standard `Button1`/`Relay1`/`CSE7766_RX`
pins, returning `0` while preserving RAM and callee-saved registers. -/
def pinStateDeclineStep (b : C3.Board) : Option C3.Board := do
  guard (!b.cpu.halted && b.cpu.trap.isNone)
  guard ((b.cpu.pc == 0x4207ae66 || b.cpu.pc == 0x4207af08) && read b.cpu 10 == 201)
  return {b with cpu := {write b.cpu 10 0 with pc := read b.cpu 1}}

def setupStep (b : C3.Board) : Option C3.Board :=
  if b.cpu.pc == 0x40000354 then memsetStep b
  else if b.cpu.pc == 0x4207ae66 || b.cpu.pc == 0x4207af08 then pinStateDeclineStep b
  else boardStep TasmotaOff.fullCode noUnaligned b

def setupRun : Nat → C3.Board → Option C3.Board
  | 0, b => some b
  | n + 1, b => do setupRun n (← setupStep b)

def symMemset (st : SymState) : Option SymState := do
  guard (st.pc == .lit 0x40000354)
  let .lit dst := st.rd 10 | none
  let .lit val := st.rd 11 | none
  let .lit len := st.rd 12 | none
  let .lit ra := st.rd 1 | none
  let d := mask dst
  let l := mask len
  guard (l ≤ 64 && 0x3fc80000 ≤ d && d + l ≤ 0x3fce0000)
  let upd := (List.range l).map fun i => (d + i, SByte.lit (C3.tx (mask val)))
  return {st with pc := .lit (mask ra), regs := st.wr 10 (.lit d),
                  mem := st.mem.putList upd, dirty := st.dirty.putList upd}

def symPinStateDecline (st : SymState) : Option SymState := do
  guard ((st.pc == .lit 0x4207ae66 || st.pc == .lit 0x4207af08) && st.rd 10 == .lit 201)
  let .lit ra := st.rd 1 | none
  return {st with pc := .lit (mask ra), regs := st.wr 10 (.lit 0)}

def symSetupStep (st : SymState) : Option SymState :=
  if st.pc == .lit 0x40000354 then symMemset st
  else if st.pc == .lit 0x4207ae66 || st.pc == .lit 0x4207af08 then symPinStateDecline st
  else symStep TasmotaOff.fullCode tsPerm noUnaligned st

def symSetupRun : Nat → SymState → Option SymState
  | 0, st => some st
  | n + 1, st => do symSetupRun n (← symSetupStep st)

private theorem writeBytes_sound {env : Nat → Nat} {b0 b : C3.Board} {st : SymState}
    {dst val : Nat} (hperm : PermOk b0 tsPerm) (hm : Matches env b0 b st)
    (hlo : 0x3fc80000 ≤ dst) :
    ∀ (k : Nat), dst + k ≤ 0x3fce0000 →
    ∃ b1, memsetStep.writeBytes dst val k b = some b1 ∧
      b1.cpu = b.cpu ∧ b1.regions = b0.regions ∧ b1.io = b0.io ∧
      (∀ a sb, (st.mem.putList ((List.range k).map fun i => (dst + i, SByte.lit (C3.tx val)))).get a = some sb →
        ∃ by_, C3.byteAt b1 a = some by_ ∧ sb.ok env by_) ∧
      (∀ a, (st.dirty.putList ((List.range k).map fun i => (dst + i, SByte.lit (C3.tx val)))).get a = none →
        C3.byteAt b1 a = C3.byteAt b0 a) ∧
      (∀ a sb, (st.dirty.putList ((List.range k).map fun i => (dst + i, SByte.lit (C3.tx val)))).get a = some sb →
        (st.mem.putList ((List.range k).map fun i => (dst + i, SByte.lit (C3.tx val)))).get a = some sb) := by
  intro k
  induction k generalizing b st with
  | zero =>
    intro _
    exact ⟨b, rfl, rfl, hm.regions, hm.io, hm.mem, hm.frame, hm.dirtyMem⟩
  | succ k ih =>
    intro hhi
    have hp1 : tsPerm (dst + k) 1 true = true := by
      simp only [tsPerm, Nat.mod_one]
      simp; omega
    obtain ⟨_, hmap0⟩ := hperm _ _ _ hp1
    have hmapB : C3.mapped b (dst + k) 1 true = true := by
      simp only [C3.mapped, hm.regions] at hmap0 ⊢; exact hmap0
    let b' : C3.Board := {b with writes := [(dst + k, C3.tx val)] ++ b.writes}
    have hst1 : C3.store b (dst + k) 1 val = some b' := by
      have hr1 : List.range 1 = [0] := rfl
      simp [C3.store, hmapB, guard, hr1, b']
    let st' : SymState := {st with mem := st.mem.put (dst + k) (.lit (C3.tx val)),
                                   dirty := st.dirty.put (dst + k) (.lit (C3.tx val))}
    have hm' : Matches env b0 b' st' := by
      refine ⟨hm.halted, hm.trap, hm.pc, hm.regs, hm.regions, hm.io, ?_, ?_, hm.trace, ?_⟩
      · intro a sb hlu
        simp only [st', MemTree.get_put] at hlu
        by_cases ha : (a == dst + k) = true
        · simp only [ha, ↓reduceIte, Option.some.injEq] at hlu; subst hlu
          exact ⟨C3.tx val, by simp [b', C3.byteAt, List.lookup, ha], rfl⟩
        · have haf : (a == dst + k) = false := Bool.eq_false_iff.mpr ha
          simp only [haf, Bool.false_eq_true, ↓reduceIte] at hlu
          obtain ⟨by_, hba, hok⟩ := hm.mem a sb hlu
          exact ⟨by_, by simp only [b', C3.byteAt, List.lookup_append, List.lookup, haf] at hba ⊢; exact hba, hok⟩
      · intro a hnone
        simp only [st', MemTree.get_put] at hnone
        by_cases ha : (a == dst + k) = true
        · simp [ha] at hnone
        · have haf : (a == dst + k) = false := Bool.eq_false_iff.mpr ha
          simp only [haf, Bool.false_eq_true, ↓reduceIte] at hnone
          simpa [b', C3.byteAt, List.lookup_append, List.lookup, haf] using hm.frame a hnone
      · intro a sb hlu
        simp only [st', MemTree.get_put] at hlu ⊢
        by_cases ha : (a == dst + k) = true
        · simp only [ha, ↓reduceIte] at hlu ⊢; exact hlu
        · have haf : (a == dst + k) = false := Bool.eq_false_iff.mpr ha
          simp only [haf, Bool.false_eq_true, ↓reduceIte] at hlu ⊢
          exact hm.dirtyMem a sb hlu
    obtain ⟨b1, hwb, hcpu, hreg, hio, hmem1, hfr1, hdm1⟩ := ih hm' (by omega)
    have hmemPutList_snoc : ∀ (m : MemTree) (xs : List (Nat × SByte)) (p : Nat × SByte),
        m.putList (xs ++ [p]) = (m.putList xs).put p.1 p.2 := by
      intro m xs p
      induction xs generalizing m with
      | nil => rfl
      | cons hd tl iht => exact iht (m.put hd.1 hd.2)
    have hmeq : ∀ (tl : List (Nat × SByte)) (m1 m2 : MemTree),
        (∀ q, m1.get q = m2.get q) →
        ∀ q, (m1.putList tl).get q = (m2.putList tl).get q := by
      intro tl
      induction tl with
      | nil => intro m1 m2 hq; exact hq
      | cons x xs ihx =>
        intro m1 m2 hq q
        apply ihx (m1.put x.1 x.2) (m2.put x.1 x.2)
        intro z; rw [MemTree.get_put, MemTree.get_put, hq]
    have hcomm : ∀ (l : List (Nat × SByte)) (m : MemTree) (a : Nat),
        (∀ p ∈ l, p.1 ≠ dst + k) →
        ((m.put (dst + k) (.lit (C3.tx val))).putList l).get a =
        if a == dst + k then some (.lit (C3.tx val)) else (m.putList l).get a := by
      intro l
      induction l with
      | nil => intro m a _; exact MemTree.get_put m (dst + k) a (.lit (C3.tx val))
      | cons hd tl iht =>
        intro m a hdisj
        rcases hd with ⟨key, s⟩
        have hneK : key ≠ dst + k := hdisj (key, s) (List.mem_cons_self ..)
        have htl : ∀ p ∈ tl, p.1 ≠ dst + k := fun p hp => hdisj p (List.mem_cons_of_mem _ hp)
        simp only [MemTree.putList]
        have hswap : ∀ q, ((m.put (dst + k) (.lit (C3.tx val))).put key s).get q =
            ((m.put key s).put (dst + k) (.lit (C3.tx val))).get q := by
          intro q
          rw [MemTree.get_put, MemTree.get_put, MemTree.get_put, MemTree.get_put]
          by_cases hqk : (q == key) = true
          · have hqe : q = key := eq_of_beq hqk
            have hqne : (q == dst + k) = false := beq_false_of_ne (hqe ▸ hneK)
            simp [hqk, hqne]
          · simp [hqk]
        rw [hmeq tl _ _ hswap, iht (m.put key s) a htl]
    have hputComm : ∀ (m : MemTree) (a : Nat),
        ((m.put (dst + k) (.lit (C3.tx val))).putList
          ((List.range k).map fun i => (dst + i, SByte.lit (C3.tx val)))).get a =
        (m.putList ((List.range (k + 1)).map fun i => (dst + i, SByte.lit (C3.tx val)))).get a := by
      intro m a
      rw [List.range_succ, List.map_append, List.map_singleton, hmemPutList_snoc, MemTree.get_put]
      apply hcomm
      intro p hp
      simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨i, hi, rfl⟩ := hp; omega
    refine ⟨b1, by simp [memsetStep.writeBytes, hst1, hwb], hcpu, hreg, hio, ?_, ?_, ?_⟩
    · intro a sb hlu; rw [← hputComm] at hlu; exact hmem1 a sb hlu
    · intro a hnone; rw [← hputComm] at hnone; exact hfr1 a hnone
    · intro a sb hlu; rw [← hputComm] at hlu ⊢; exact hdm1 a sb hlu

private theorem symMemset_sound {env : Nat → Nat} {b0 b : C3.Board} {st st' : SymState}
    (hperm : PermOk b0 tsPerm) (hm : Matches env b0 b st) (hs : symMemset st = some st') :
    ∃ b', memsetStep b = some b' ∧ Matches env b0 b' st' := by
  simp only [symMemset, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨_, hpc, hrest⟩ := hs
  have hpcEq : st.pc = .lit 0x40000354 := eq_of_beq (of_guard hpc)
  have hbpc : b.cpu.pc = 0x40000354 := by have := hm.pc; rw [hpcEq] at this; exact this
  cases hdst : st.rd 10 <;> simp [hdst] at hrest
  rename_i dst
  cases hval : st.rd 11 <;> simp [hval] at hrest
  rename_i val
  cases hlen : st.rd 12 <;> simp [hlen] at hrest
  rename_i len
  cases hra : st.rd 1 with
  | sym _ => simp [hra] at hrest
  | unk => simp [hra] at hrest
  | lit ra =>
  simp only [hra, Option.bind_eq_some_iff, Option.some.injEq] at hrest
  obtain ⟨_, hguard, rfl⟩ := hrest
  obtain ⟨⟨hl64, hlo⟩, hhi⟩ := of_guard hguard
  have hbdst : read b.cpu 10 = mask dst := by have := hm.regs 10; rw [hdst] at this; exact this
  have hbval : read b.cpu 11 = mask val := by have := hm.regs 11; rw [hval] at this; exact this
  have hblen : read b.cpu 12 = mask len := by have := hm.regs 12; rw [hlen] at this; exact this
  have hbra : read b.cpu 1 = mask ra := by have := hm.regs 1; rw [hra] at this; exact this
  have h10z : (10 : Reg) ≠ 0 := by decide
  obtain ⟨b1, hwb, hcpu, hreg, hio, hmem1, hfr1, hdm1⟩ :=
    writeBytes_sound (val := mask val) hperm hm hlo (mask len) hhi
  refine ⟨{b1 with cpu := {write b1.cpu 10 (mask dst) with pc := read b.cpu 1}}, ?_, ?_⟩
  · simp [memsetStep, hm.halted, hm.trap, hbpc, hbdst, hbval, hblen, hl64, hlo, hhi, guard, hwb]
  · refine ⟨?_, ?_, ?_, ?_, hreg, hio, hmem1, hfr1, by simpa only [gpioTrace, hcpu, write_events] using hm.trace, hdm1⟩
    · simp [Machine.RiscV.write, hcpu, hm.halted]
    · simp [Machine.RiscV.write, hcpu, hm.trap]
    · simp [SPC.ok, hbra]
    · intro r
      unfold SymState.rd SymState.wr Machine.RiscV.read Machine.RiscV.write
      by_cases hr0 : r = 0
      · subst hr0; simp [SVal.ok, mask]
      · simp only [hr0, h10z, ↓reduceIte, RegTree.get_set]
        by_cases hr10 : r = 10
        · subst hr10; simp [SVal.ok, mask, modulus]
        · have h10r : (10 : Reg) ≠ r := Ne.symm hr10
          simp only [hr10, h10r, ↓reduceIte, hcpu]
          have := hm.regs r
          simpa [SymState.rd, Machine.RiscV.read, hr0] using this

private theorem symPinStateDecline_sound {env : Nat → Nat} {b0 b : C3.Board} {st st' : SymState}
    (hm : Matches env b0 b st) (hs : symPinStateDecline st = some st') :
    ∃ b', pinStateDeclineStep b = some b' ∧ Matches env b0 b' st' := by
  simp only [symPinStateDecline, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨_, hcond, hrest⟩ := hs
  have hc := of_guard hcond
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨hpcOr, ha10⟩ := hc
  have hbpc : b.cpu.pc = 0x4207ae66 ∨ b.cpu.pc = 0x4207af08 := by
    rcases hpcOr with h | h
    · left; have := hm.pc; rw [h] at this; exact this
    · right; have := hm.pc; rw [h] at this; exact this
  have hb10 : read b.cpu 10 = 201 := by
    have := hm.regs 10; rw [ha10] at this; simpa [SVal.ok, mask, modulus] using this
  cases hra : st.rd 1 <;> simp [hra] at hrest
  rename_i ra
  subst hrest
  have hbra : read b.cpu 1 = mask ra := by have := hm.regs 1; rw [hra] at this; exact this
  have h10z : (10 : Reg) ≠ 0 := by decide
  refine ⟨{b with cpu := {write b.cpu 10 0 with pc := read b.cpu 1}}, ?_, ?_⟩
  · rcases hbpc with h | h <;> simp [pinStateDeclineStep, hm.halted, hm.trap, h, hb10, guard]
  · refine ⟨by simp [Machine.RiscV.write, hm.halted], by simp [Machine.RiscV.write, hm.trap],
      by simp [SPC.ok, hbra], ?_, hm.regions, hm.io, hm.mem, hm.frame, hm.trace, hm.dirtyMem⟩
    intro r
    unfold SymState.rd SymState.wr Machine.RiscV.read Machine.RiscV.write
    by_cases hr0 : r = 0
    · subst hr0; simp [SVal.ok, mask]
    · simp only [hr0, h10z, ↓reduceIte, RegTree.get_set]
      by_cases hr10 : r = 10
      · subst hr10; simp [SVal.ok, mask, modulus]
      · have h10r : (10 : Reg) ≠ r := Ne.symm hr10
        simp only [hr10, h10r, ↓reduceIte]
        have := hm.regs r
        simpa [SymState.rd, Machine.RiscV.read, hr0] using this

theorem symSetupRun_sound {env : Nat → Nat} {b0 b : C3.Board} {st st' : SymState} {n : Nat}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hm : Matches env b0 b st) (hs : symSetupRun n st = some st') :
    ∃ b', setupRun n b = some b' ∧ Matches env b0 b' st' := by
  induction n generalizing b st with
  | zero => simp [symSetupRun] at hs; subst hs; exact ⟨b, rfl, hm⟩
  | succ n ih =>
    simp only [symSetupRun, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨mid, h1, h2⟩ := hs
    by_cases hmset : (st.pc == .lit 0x40000354) = true
    · have hpcEq : st.pc = .lit 0x40000354 := eq_of_beq hmset
      have hbpc : b.cpu.pc = 0x40000354 := by have := hm.pc; rw [hpcEq] at this; exact this
      simp only [symSetupStep, hmset, ↓reduceIte] at h1
      obtain ⟨bm, hbm, hmm⟩ := symMemset_sound hperm hm h1
      obtain ⟨bf, hbf, hmf⟩ := ih hmm h2
      exact ⟨bf, by simp [setupRun, setupStep, hbpc, hbm, hbf], hmf⟩
    · have hmsetF : (st.pc == .lit 0x40000354) = false := Bool.eq_false_iff.mpr hmset
      simp only [symSetupStep, hmsetF, Bool.false_eq_true, ↓reduceIte] at h1
      by_cases hps : (st.pc == .lit 0x4207ae66 || st.pc == .lit 0x4207af08) = true
      · simp only [hps, ↓reduceIte] at h1
        obtain ⟨bm, hbm, hmm⟩ := symPinStateDecline_sound hm h1
        have hstep : setupStep b = some bm := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hps
          rcases hps with h | h
          · have hbp : b.cpu.pc = 0x4207ae66 := by have := hm.pc; rw [h] at this; exact this
            simp [setupStep, hbp, hbm]
          · have hbp : b.cpu.pc = 0x4207af08 := by have := hm.pc; rw [h] at this; exact this
            simp [setupStep, hbp, hbm]
        obtain ⟨bf, hbf, hmf⟩ := ih hmm h2
        exact ⟨bf, by simp [setupRun, hstep, hbf], hmf⟩
      · have hpsF : (st.pc == .lit 0x4207ae66 || st.pc == .lit 0x4207af08) = false :=
          Bool.eq_false_iff.mpr hps
        simp only [hpsF, Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨bm, hbm, hmm⟩ := symStep_sound hperm heven hm h1
        cases hpc : st.pc with
        | sym _ => simp [symStep, hpc] at h1
        | lit p =>
          have hbp : b.cpu.pc = p := by have := hm.pc; rw [hpc] at this; exact this
          have hne0 : (b.cpu.pc == 0x40000354) = false := by
            rw [hbp]; apply beq_false_of_ne; intro e; subst e; exact hmset (by simp [hpc])
          have hne1 : (b.cpu.pc == 0x4207ae66) = false := by
            rw [hbp]; apply beq_false_of_ne; intro e; subst e; exact hps (by simp [hpc])
          have hne2 : (b.cpu.pc == 0x4207af08) = false := by
            rw [hbp]; apply beq_false_of_ne; intro e; subst e; exact hps (by simp [hpc])
          have hstep : setupStep b = some bm := by simp [setupStep, hne0, hne1, hne2, hbm]
          obtain ⟨bf, hbf, hmf⟩ := ih hmm h2
          exact ⟨bf, by simp [setupRun, hstep, hbf], hmf⟩

/-- Athom V3 `PG03V3-US16A-TAS` user-template memory precondition for compiled `GpioInit`. -/
def athomTemplateMem (inverted : Bool) : List (Nat × SByte) :=
  wordLit 0x3fc9ba48 settings ++
  byteLit (settings + 1140) 255 ++
  bytesLit (settings + 940) (List.replicate 44 0) ++
  ((List.range 22).flatMap fun i =>
    let v := if i == 3 then 32 else if i == 5 then (if inverted then 256 else 224)
             else if i == 6 then 576 else if i == 20 then 3104 else 0
    halfLit (settings + 1020 + 2 * i) v) ++
  bytesLit gpioPinArray (List.replicate 44 0) ++
  bytesLit gpioPinTemp (List.replicate 44 0) ++
  wordLit relInvertedAddr 0 ++
  byteLit ledLnkInvAddr 0 ++
  unkRegion 0x3fc8fa38 16 ++
  unkRegion (sp - 128) 256

def athomSetupInit (inverted : Bool) : SymState :=
  { pc := .lit 0x42005ad0
    regs := RegTree.ofFn fun r =>
      if r.val == 0 then .lit 0
      else if r.val == 2 then .lit sp
      else if r.val == 3 then .lit gpVal
      else if r.val == 8 then .lit settings
      else .unk
    mem := MemTree.ofList (athomTemplateMem inverted)
    dirty := .empty }

def athomSetupSteps (inverted : Bool) : Nat := if inverted then 923 else 942

/-- Post-state check for Athom V3 `TemplateGpios` + inlined `GpioInit`: reaches `0x42005b86`,
populates EVERY byte of `TasmotaGlobal.gpio_pin[0..21]` (`0x3fc906b4`) identically to
`athomGpioPinBytes` (`GPIO3=32, GPIO5=0x00e0, GPIO6=544, GPIO20=3104`, all others 0),
sets `rel_inverted` (`0x3fc90688`) to `if inverted then 1 else 0`, and sets
`ledlnk_inverted` (`0x3fc90777`) to `1`. -/
def athomSetupPostOk (inverted : Bool) (st : SymState) : Bool :=
  st.pc == .lit 0x42005b86 &&
  athomGpioPinBytes.all (fun (a, sb) => st.mem.get a == some sb) &&
  st.mem.get relInvertedAddr == some (.lit (C3.tx (if inverted then 1 else 0))) &&
  st.mem.get (relInvertedAddr + 1) == some (.lit (C3.tx 0)) &&
  st.mem.get (relInvertedAddr + 2) == some (.lit (C3.tx 0)) &&
  st.mem.get (relInvertedAddr + 3) == some (.lit (C3.tx 0)) &&
  st.mem.get ledLnkInvAddr == some (.lit (C3.tx 1))

theorem athom_setup_check (inverted : Bool) :
    (symSetupRun (athomSetupSteps inverted) (athomSetupInit inverted)).map
      (athomSetupPostOk inverted) = some true := by
  cases inverted <;> decide +kernel

/-- Compiled Athom V3 provisioning (`TemplateGpios` + inlined `GpioInit`, `0x42005ad0..0x42005b86`)
produces the exact `TasmotaGlobal.gpio_pin[0..21]` map (`GPIO5 = 0x00e0 Relay1`, no other
relay channel) and `rel_inverted` / `ledlnk_inverted` flags on any board meeting the entry conditions. -/
theorem athom_gpio_provisioning (inverted : Bool) {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hinit : Matches env b0 b0 (athomSetupInit inverted)) :
    ∃ b1, setupRun (athomSetupSteps inverted) b0 = some b1 ∧
      b1.cpu.halted = false ∧ b1.cpu.trap = none ∧
      b1.cpu.pc = 0x42005b86 ∧
      (∀ p ∈ athomGpioPinBytes, ∃ by_, C3.byteAt b1 p.1 = some by_ ∧ p.2.ok env by_) ∧
      C3.load b1 relInvertedAddr 4 = some (if inverted then 1 else 0) ∧
      C3.byteAt b1 ledLnkInvAddr = some (C3.tx 1) := by
  have hcheck := athom_setup_check inverted
  rw [Option.map_eq_some_iff] at hcheck
  obtain ⟨st1, hrun, hok⟩ := hcheck
  obtain ⟨b1, hbrun, hm1⟩ := symSetupRun_sound hperm heven hinit hrun
  simp only [athomSetupPostOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hpc, hgpins⟩, hr0⟩, hr1⟩, hr2⟩, hr3⟩, hled⟩ := hok
  have hrelMap : C3.mapped b0 relInvertedAddr 4 false = true :=
    (hperm relInvertedAddr 4 false (by decide)).2
  refine ⟨b1, hbrun, hm1.halted, hm1.trap, ?_, ?_, ?_, ?_⟩
  · have := hm1.pc; rw [hpc] at this; exact this
  · intro ⟨a, sb⟩ hmem
    have hlu := hgpins (a, sb) hmem
    exact hm1.mem a sb hlu
  · have hld := hm1.loadWord hrelMap hr0 hr1 hr2 hr3
    cases inverted <;> simpa [C3.tx] using hld
  · obtain ⟨by_, hba, hok_⟩ := hm1.mem ledLnkInvAddr _ hled
    simp only [SByte.ok] at hok_; subst hok_; exact hba

-- =========================================================================
-- 3. Compiled Pin(7, 0) = 5 and PinUsed(7, idx) uniqueness across all 32 indices
-- =========================================================================

def pinInit (entry a0 a1 : Nat) : SymState :=
  { pc := .lit entry
    regs := initCalleeRegs sp a0 a1 0
    mem := MemTree.ofList (athomGpioPinBytes ++ unkRegion (sp - 64) 64)
    dirty := .empty }

def pinPostOk (retVal : Nat) (st : SymState) : Bool :=
  st.pc == .sym 1 &&
  st.rd 2 == .lit sp &&
  st.rd 10 == .lit retVal &&
  st.dirty.all fun a _ => sp - 64 ≤ a && a < sp

theorem pin_7_0_check :
    (symRun TasmotaOff.fullCode tsPerm noUnaligned 49 (pinInit 0x403802da 7 0)).map
      (pinPostOk 5) = some true := by decide +kernel

theorem pinUsed_7_0_check :
    (symRun TasmotaOff.fullCode tsPerm noUnaligned 69 (pinInit 0x4200196e 7 0)).map
      (pinPostOk 1) = some true := by decide +kernel

theorem pinUsed_7_other_check (idx : Fin 32) (hne : idx.val ≠ 0) :
    (symRun TasmotaOff.fullCode tsPerm noUnaligned 169 (pinInit 0x4200196e 7 idx.val)).map
      (pinPostOk 0) = some true := by
  rcases idx with ⟨v, hv⟩
  match v with
  | 0 => exact absurd rfl hne
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 =>
    dsimp only; decide +kernel
  | _ + 32 => omega

private theorem pin_of_check {entry a0 a1 steps retVal : Nat}
    (hcheck : (symRun TasmotaOff.fullCode tsPerm noUnaligned steps (pinInit entry a0 a1)).map
      (pinPostOk retVal) = some true)
    {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hinit : Matches env b0 b0 (pinInit entry a0 a1)) :
    ∃ b1, boardRun TasmotaOff.fullCode noUnaligned steps b0 = some b1 ∧
      b1.cpu.pc = mask (env 1) ∧ read b1.cpu 2 = mask sp ∧
      read b1.cpu 10 = mask retVal ∧
      (∀ a, ¬(sp - 64 ≤ a ∧ a < sp) → C3.byteAt b1 a = C3.byteAt b0 a) := by
  rw [Option.map_eq_some_iff] at hcheck
  obtain ⟨st1, hrun, hok⟩ := hcheck
  obtain ⟨b1, hbrun, hm1⟩ := symRun_sound hperm heven hinit hrun
  simp only [pinPostOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hpc, hr2⟩, hr10⟩, hdirty⟩ := hok
  refine ⟨b1, hbrun, ?_, ?_, ?_, ?_⟩
  · have := hm1.pc; rw [hpc] at this; exact this
  · have := hm1.regs 2; rw [hr2] at this; exact this
  · have := hm1.regs 10; rw [hr10] at this; exact this
  · intro a hns
    apply hm1.frame
    cases hlu : st1.dirty.get a with
    | none => rfl
    | some sb =>
      have hmem := MemTree.all_get hdirty hlu
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
      exact absurd hmem hns

/-- Compiled `Pin(7, 0)` on the provisioned Athom V3 `gpio_pin` array returns GPIO 5. -/
theorem athom_pin_lookup {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hinit : Matches env b0 b0 (pinInit 0x403802da 7 0)) :
    ∃ b1, boardRun TasmotaOff.fullCode noUnaligned 49 b0 = some b1 ∧
      b1.cpu.pc = mask (env 1) ∧ read b1.cpu 2 = mask sp ∧ read b1.cpu 10 = 5 ∧
      (∀ a, ¬(sp - 64 ≤ a ∧ a < sp) → C3.byteAt b1 a = C3.byteAt b0 a) :=
  pin_of_check pin_7_0_check hperm heven hinit

/-- Compiled `PinUsed(7, 0)` on the provisioned Athom V3 `gpio_pin` array returns 1. -/
theorem athom_pinUsed_relay1 {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hinit : Matches env b0 b0 (pinInit 0x4200196e 7 0)) :
    ∃ b1, boardRun TasmotaOff.fullCode noUnaligned 69 b0 = some b1 ∧
      b1.cpu.pc = mask (env 1) ∧ read b1.cpu 2 = mask sp ∧ read b1.cpu 10 = 1 ∧
      (∀ a, ¬(sp - 64 ≤ a ∧ a < sp) → C3.byteAt b1 a = C3.byteAt b0 a) :=
  pin_of_check pinUsed_7_0_check hperm heven hinit

/-- Compiled `PinUsed(7, idx)` on the provisioned Athom V3 `gpio_pin` array returns 0
for ALL 31 non-Relay1 indices `idx ∈ {1..31}`: Relay1 (GPIO5) is the unique relay channel. -/
theorem athom_pinUsed_uniqueness (idx : Fin 32) (hne : idx.val ≠ 0)
    {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hinit : Matches env b0 b0 (pinInit 0x4200196e 7 idx.val)) :
    ∃ b1, boardRun TasmotaOff.fullCode noUnaligned 169 b0 = some b1 ∧
      b1.cpu.pc = mask (env 1) ∧ read b1.cpu 2 = mask sp ∧ read b1.cpu 10 = 0 ∧
      (∀ a, ¬(sp - 64 ≤ a ∧ a < sp) → C3.byteAt b1 a = C3.byteAt b0 a) :=
  pin_of_check (pinUsed_7_other_check idx hne) hperm heven hinit

#print axioms digitalWrite_to_mmio
#print axioms athom_gpio_provisioning
#print axioms athom_pin_lookup
#print axioms athom_pinUsed_relay1
#print axioms athom_pinUsed_uniqueness

end TasmotaOff.Gpio

