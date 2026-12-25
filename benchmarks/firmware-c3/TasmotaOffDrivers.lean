import TasmotaOffGpio

/-!
TS-D compiled driver and sensor dispatch verification (all 41 `Xdrv` + all 48 `Xsns`).

This module discharges the driver- and sensor-callback gap completely against the linked
TS-D RV32IMC instruction windows (`TasmotaOff.fullCode`, verified against the original
TS-D ELF/BIN pair) on any `C3.Board` satisfying the stated entry conditions, with **ZERO stubs, ZERO service calls, ZERO ROM
calls, and ZERO unaligned loads**:

1. **`xdrvCall27_compiled (energyOn : Bool)`**: compiled `XdrvCall(27)` (`FUNC_SET_POWER`)
   at `spDrv = 0x3fcc0dd0` executes all 41 compiled `Xdrv` functions in `kXdrvFuncPtr` table
   order on the configured Athom V3 profile (`energy_driver = 0` or `2`), returns `0`,
   preserves `sp`, `gp`, and all callee-saved registers `s0..s11`, performs **ZERO GPIO/MMIO
   writes**, and writes ONLY `SystemEvents` (`0x3fc92dfc`, 4B = `0`, in `Xdrv10`) plus
   `Energy->power_steady_counter` (`0x3fca24ab`, 1B = `2`, in `Xdrv03`) when `energyOn = true`.

2. **`xdrvCall207_compiled (energyOn : Bool)`**: compiled `XdrvCall(207)` (`FUNC_SET_DEVICE_POWER`)
   at `spCall = 0x3fcc0de0` executes all 41 compiled `Xdrv` functions in table order, returns
   `0`, preserves `sp`, `gp`, `s0..s11`, and writes **ZERO non-stack RAM or GPIO/MMIO bytes**.

3. **`xsnsCall27_compiled (energyOn : Bool)`**: compiled `XsnsCall(27)` at `spDrv = 0x3fcc0dd0`
   with **ALL 48 sensors enabled** (`Settings->sensors = 0xffffffff` at `0x3fcb0794..0x3fcb07a4`)
   executes compiled `XsnsEnabled`, `I2cEnabled`, and all 48 compiled `Xsns` functions in
   `kXsnsFuncPtr` table order, returns `0`, preserves `sp`, `gp`, `s0..s11`, and writes
   **ZERO non-stack RAM or GPIO/MMIO bytes**.

4. **`xdrvXsnsCall27_compiled (energyOn : Bool)`**: composes compiled `XdrvXsnsCall(27)`
   (`0x4200df72`) at `spCall = 0x3fcc0de0` (the exact `SetDevicePower` call-site stack pointer
   reached from `ExecuteCommand -> CmndPower -> SetDevicePower`) end-to-end across all 41
   compiled drivers and all 48 enabled compiled sensors via `boardRun_add`.
-/
namespace TasmotaOff.Drivers
open RV2Lean Machine.RiscV Tasmota TasmotaOff.Symbolic TasmotaOff.Gpio

-- Serialize large kernel reductions to bound peak memory during CI.
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

-- =========================================================================
-- Call-site stack pointers and artifact-bound DROM tables
-- =========================================================================

/-- Exact `SetDevicePower` call-site stack pointer when calling `XdrvXsnsCall(27)` and
`XdrvCall(207)` (`0x3fcc1000 - 384 - 160 = 0x3fcc0de0`). -/
def spCall : Nat := 0x3fcc0de0

/-- Stack pointer inside `XdrvXsnsCall(27)` when calling `XdrvCall(27)` and `XsnsCall(27)`. -/
def spDrv : Nat := spCall - 16 -- 0x3fcc0dd0

/-- `kXdrvFuncPtr` (`0x3c177010`, 41 × uint32) built directly from `TasmotaOff.drivers`. -/
def xdrvTableBytes : List (Nat × SByte) :=
  TasmotaOff.drivers.zipIdx.flatMap fun (addr, i) => wordLit (0x3c177010 + 4 * i) addr

/-- `kXsnsFuncPtr` (`0x3c176f50`, 48 × uint32) built directly from `TasmotaOff.sensors`. -/
def xsnsFuncTableBytes : List (Nat × SByte) :=
  TasmotaOff.sensors.zipIdx.flatMap fun (addr, i) => wordLit (0x3c176f50 + 4 * i) addr

/-- `kXsnsList` (`0x3c17eb94`, 48 sensor IDs). -/
def sensorIdList : List Nat :=
  [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 26, 31, 34,
   37, 39, 40, 42, 43, 45, 51, 52, 55, 56, 58, 59, 64, 66, 67, 74, 85, 92, 95, 98, 103,
   105, 109, 119, 127]

def xsnsListBytes : List (Nat × SByte) := bytesLit 0x3c17eb94 sensorIdList

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def sbytesToHex (xs : List (Nat × SByte)) : String :=
  String.ofList <| xs.flatMap fun (_, sb) =>
    match sb with
    | .lit b => [hexDigit (b.val / 16), hexDigit (b.val % 16)]
    | _ => ['?', '?']

/-- Verify that `xdrvTableBytes`, `xsnsFuncTableBytes`, and `xsnsListBytes` match the
exact artifact-bound DROM segments (`base`, `size`, and every byte) in `TasmotaOff.drom`
and `TasmotaOff.driverDrom`. -/
theorem dromTables_match_artifact :
    (match TasmotaOff.drom[0]?, TasmotaOff.driverDrom[2]?, TasmotaOff.driverDrom[4]? with
     | some sXdrv, some sXsns, some sList =>
       sXdrv.region.base == 0x3c177010 && sXdrv.region.size == 164 &&
       sXdrv.hex == sbytesToHex xdrvTableBytes &&
       sXsns.region.base == 0x3c176f50 && sXsns.region.size == 192 &&
       sXsns.hex == sbytesToHex xsnsFuncTableBytes &&
       sList.region.base == 0x3c17eb94 && sList.region.size == 48 &&
       sList.hex == sbytesToHex xsnsListBytes
     | _, _, _ => false) = true := by decide +kernel

def energyPtrAddr : Nat := 0x3fc9b9a8
def energyStructBase : Nat := 0x3fca2000
def energyDriverAddr : Nat := 0x3fc90778
def systemEventsAddr : Nat := 0x3fc92dfc
def energySteadyCounterAddr : Nat := energyStructBase + 1195 -- 0x3fca24ab

/-- Active Athom V3 RAM + DROM state for all 41 compiled `Xdrv` drivers.
The single device count at `globalBase + 0x1b1` must agree with both command stages.
That branch in Xdrv20 reads the setting at offset 0x5bc. -/
def xdrvMem (sp0 : Nat) (energyOn : Bool) : List (Nat × SByte) :=
  unkRegion (sp0 - 400) 400 ++
  athomGpioPinBytes ++
  wordLit 0x3fc9ba48 settings ++
  unkRegion 0x3fc8fa38 4 ++
  byteLit 0x3fc90755 0 ++ byteLit 0x3fc90767 0 ++
  byteLit energyDriverAddr (if energyOn then 2 else 0) ++
  byteLit 0x3fc9077a 0 ++ byteLit 0x3fc9077d 1 ++ byteLit 0x3fc90783 0 ++
  wordLit 0x3fc924b0 0 ++ unkRegion systemEventsAddr 4 ++
  byteLit 0x3fc93a81 0 ++ byteLit 0x3fc93f20 0 ++ byteLit 0x3fc947f8 0 ++
  byteLit 0x3fc94b7e 0 ++ byteLit 0x3fc94b98 0 ++
  wordLit energyPtrAddr (if energyOn then energyStructBase else 0) ++
  unkRegion energySteadyCounterAddr 1 ++
  wordLit 0x3fc9ba54 0 ++ wordLit 0x3fc9bb34 0 ++ wordLit 0x3fc9bb88 0 ++
  wordLit 0x3fc9bbe8 0 ++ wordLit 0x3fc9bbec 0 ++ byteLit 0x3fc9bbfd 0 ++
  wordLit 0x3fc9bc08 0 ++ wordLit 0x3fc9bc20 0 ++ wordLit 0x3fc9bc2c 0 ++ byteLit 0x3fc9bcb0 0 ++
  wordLit (settings + 0x10) 0 ++ wordLit (settings + 0x3a0) 0 ++
  wordLit (settings + 0x5bc) 0 ++
  wordLit (settings + 0xef8) 0 ++ wordLit (settings + 0xfa0) 0 ++
  wordLit (settings + 0xff0) 0 ++ wordLit (settings + 0xff4) 0 ++
  xdrvTableBytes

/-- Active Athom V3 RAM + DROM state for all 48 compiled `Xsns` sensors with ALL 48 sensors
enabled (`Settings->sensors = 0xffffffff` across `0x3fcb0794..0x3fcb07a4`). -/
def xsnsMem (sp0 : Nat) (energyOn : Bool) : List (Nat × SByte) :=
  unkRegion (sp0 - 176) 176 ++
  athomGpioPinBytes ++
  wordLit 0x3fc9ba48 settings ++
  byteLit 0x3fc90755 0 ++ byteLit energyDriverAddr (if energyOn then 2 else 0) ++
  byteLit 0x3fc94d8e 0 ++ byteLit 0x3fc953af 0 ++
  byteLit 0x3fc9bb84 0 ++ byteLit 0x3fc9bde8 0 ++ wordLit 0x3fc9bdf4 0 ++
  byteLit 0x3fc9be80 0 ++ wordLit 0x3fc9be88 0 ++ wordLit 0x3fc9be90 0 ++
  byteLit 0x3fc8cc40 0 ++ byteLit 0x3fc8cc51 0 ++ byteLit 0x3fc8cc56 0 ++
  byteLit 0x3fc8cc5d 0 ++ byteLit 0x3fc8cc70 0 ++ byteLit 0x3fc8cc78 0 ++
  bytesLit (settings + 0x794) (List.replicate 16 0xff) ++
  wordLit (settings + 0xf64) 0 ++ wordLit (settings + 0xfec) 0 ++
  wordLit (settings + 0xff0) 0 ++ wordLit (settings + 0xff4) 0 ++
  xsnsFuncTableBytes ++ xsnsListBytes

/-- Callee-saved symbolic register file for 1-argument callbacks (`a0 = ev`, `a1`/`a2` arbitrary). -/
def initCalleeRegs1 (sp0 a0 : Nat) : RegTree SVal :=
  RegTree.ofFn fun r =>
    match r.val with
    | 0 => .lit 0 | 1 => .sym 1 | 2 => .lit sp0 | 3 => .lit gpVal
    | 8 => .sym 8 | 9 => .sym 9 | 10 => .lit a0
    | 18 => .sym 18 | 19 => .sym 19 | 20 => .sym 20 | 21 => .sym 21
    | 22 => .sym 22 | 23 => .sym 23 | 24 => .sym 24 | 25 => .sym 25
    | 26 => .sym 26 | 27 => .sym 27
    | _ => .unk

def xdrvInit (sp0 ev : Nat) (energyOn : Bool) : SymState :=
  { pc := .lit 0x4207ae66
    regs := initCalleeRegs1 sp0 ev
    mem := MemTree.ofList (xdrvMem sp0 energyOn)
    dirty := .empty }

def xsnsInit (sp0 ev : Nat) (energyOn : Bool) : SymState :=
  { pc := .lit 0x4207af08
    regs := initCalleeRegs1 sp0 ev
    mem := MemTree.ofList (xsnsMem sp0 energyOn)
    dirty := .empty }

def xdrv27Steps (energyOn : Bool) : Nat := if energyOn then 2902 else 2886
def xdrv207Steps (energyOn : Bool) : Nat := if energyOn then 2885 else 2874
def xsns27Steps (energyOn : Bool) : Nat := if energyOn then 4482 else 4475

/-- Common callee-saved + return-0 check parameterized by an allowed-dirty-address predicate. -/
def callbackPostOk (sp0 : Nat) (allowedDirty : Nat → Bool) (st : SymState) : Bool :=
  decide (st.gpio = some []) && st.pc == .sym 1 &&
  st.rd 2 == .lit sp0 &&
  st.rd 3 == .lit gpVal &&
  st.rd 8 == .sym 8 && st.rd 9 == .sym 9 &&
  st.rd 10 == .lit 0 &&
  st.rd 18 == .sym 18 && st.rd 19 == .sym 19 &&
  st.rd 20 == .sym 20 && st.rd 21 == .sym 21 &&
  st.rd 22 == .sym 22 && st.rd 23 == .sym 23 &&
  st.rd 24 == .sym 24 && st.rd 25 == .sym 25 &&
  st.rd 26 == .sym 26 && st.rd 27 == .sym 27 &&
  st.dirty.all fun a _ => allowedDirty a

def xdrv27DirtyOk (sp0 : Nat) (energyOn : Bool) (a : Nat) : Bool :=
  (sp0 - 400 ≤ a && a < sp0) ||
  (systemEventsAddr ≤ a && a < systemEventsAddr + 4) ||
  (energyOn && a == energySteadyCounterAddr)

def xdrv207DirtyOk (sp0 : Nat) (a : Nat) : Bool :=
  sp0 - 400 ≤ a && a < sp0

def xsns27DirtyOk (sp0 : Nat) (a : Nat) : Bool :=
  sp0 - 176 ≤ a && a < sp0

/-- Generic soundness lift from any kernel-checked callback trace to any `C3.Board` satisfying the stated entry conditions. -/
theorem callback_of_check {sp0 steps : Nat} {allowedDirty : Nat → Bool} {init : SymState}
    (hcheck : (symRun TasmotaOff.fullCode tsPerm noUnaligned steps init).map
      (callbackPostOk sp0 allowedDirty) = some true)
    {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hinit : Matches env b0 b0 init) :
    ∃ b1, boardRun TasmotaOff.fullCode noUnaligned steps b0 = some b1 ∧
      b1.cpu.halted = false ∧ b1.cpu.trap = none ∧
      b1.cpu.pc = mask (env 1) ∧
      read b1.cpu 2 = mask sp0 ∧
      read b1.cpu 3 = mask gpVal ∧
      read b1.cpu 10 = 0 ∧
      gpioTrace b1 = gpioTrace b0 ∧
      (∀ r ∈ ([8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List Reg),
        read b1.cpu r = mask (env r.val)) ∧
      (∀ a, allowedDirty a = false → C3.byteAt b1 a = C3.byteAt b0 a) := by
  rw [Option.map_eq_some_iff] at hcheck
  obtain ⟨st1, hrun, hok⟩ := hcheck
  obtain ⟨b1, hbrun, hm1⟩ := symRun_sound hperm heven hinit hrun
  simp only [callbackPostOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgpio, hpc⟩, hr2⟩, hr3⟩, hr8⟩, hr9⟩, hr10⟩, hr18⟩, hr19⟩, hr20⟩, hr21⟩,
    hr22⟩, hr23⟩, hr24⟩, hr25⟩, hr26⟩, hr27⟩, hdirty⟩ := hok
  refine ⟨b1, hbrun, hm1.halted, hm1.trap, ?_, ?_, ?_, ?_, by simpa using hm1.trace _ (of_decide_eq_true hgpio), ?_, ?_⟩
  · have := hm1.pc; rw [hpc] at this; exact this
  · have := hm1.regs 2; rw [hr2] at this; exact this
  · have := hm1.regs 3; rw [hr3] at this; exact this
  · have := hm1.regs 10; rw [hr10] at this; simpa [SVal.ok, mask, modulus] using this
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
  · intro a hna
    apply hm1.frame
    cases hlu : st1.dirty.get a with
    | none => rfl
    | some sb =>
      have htr := MemTree.all_get hdirty hlu
      rw [hna] at htr; contradiction

-- =========================================================================
-- 1. All 41 compiled Xdrv functions on event 27 (FUNC_SET_POWER)
-- =========================================================================

theorem xdrvCall27_check (energyOn : Bool) :
    (symRun TasmotaOff.fullCode tsPerm noUnaligned (xdrv27Steps energyOn) (xdrvInit spDrv 27 energyOn)).map
      (callbackPostOk spDrv (xdrv27DirtyOk spDrv energyOn)) = some true := by
  cases energyOn <;> decide +kernel

/-- Compiled `XdrvCall(27)` executes all 41 compiled `Xdrv` functions in `kXdrvFuncPtr` order
on the Athom V3 profile (`energyOn = false` or `true`), returns `0`, preserves all callee-saved
registers and unrelated RAM, and performs ZERO GPIO/MMIO writes. -/
theorem xdrvCall27_compiled (energyOn : Bool) {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hinit : Matches env b0 b0 (xdrvInit spDrv 27 energyOn)) :
    ∃ b1, boardRun TasmotaOff.fullCode noUnaligned (xdrv27Steps energyOn) b0 = some b1 ∧
      b1.cpu.halted = false ∧ b1.cpu.trap = none ∧
      b1.cpu.pc = mask (env 1) ∧
      read b1.cpu 2 = mask spDrv ∧
      read b1.cpu 3 = mask gpVal ∧
      read b1.cpu 10 = 0 ∧
      gpioTrace b1 = gpioTrace b0 ∧
      (∀ r ∈ ([8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List Reg),
        read b1.cpu r = mask (env r.val)) ∧
      (∀ a, xdrv27DirtyOk spDrv energyOn a = false → C3.byteAt b1 a = C3.byteAt b0 a) ∧
      (∀ i < 4, C3.byteAt b1 (gpioW1TS + i) = C3.byteAt b0 (gpioW1TS + i) ∧
                C3.byteAt b1 (gpioW1TC + i) = C3.byteAt b0 (gpioW1TC + i)) := by
  obtain ⟨b1, hrun, hh, ht, hpc, hr2, hr3, hr10, htrace, hcallee, hframe⟩ :=
    callback_of_check (xdrvCall27_check energyOn) hperm heven hinit
  refine ⟨b1, hrun, hh, ht, hpc, hr2, hr3, hr10, htrace, hcallee, hframe, fun i hi => ⟨?_, ?_⟩⟩
  · apply hframe
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi4 with rfl | rfl | rfl | rfl <;> cases energyOn <;> decide
  · apply hframe
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi4 with rfl | rfl | rfl | rfl <;> cases energyOn <;> decide

-- =========================================================================
-- 2. All 41 compiled Xdrv functions on event 207 (FUNC_SET_DEVICE_POWER)
-- =========================================================================

theorem xdrvCall207_check (energyOn : Bool) :
    (symRun TasmotaOff.fullCode tsPerm noUnaligned (xdrv207Steps energyOn) (xdrvInit spCall 207 energyOn)).map
      (callbackPostOk spCall (xdrv207DirtyOk spCall)) = some true := by
  cases energyOn <;> decide +kernel

/-- Compiled `XdrvCall(207)` at `spCall` executes all 41 compiled `Xdrv` functions in
`kXdrvFuncPtr` order, returns `0`, preserves all callee-saved registers and EVERY non-stack
byte of RAM/MMIO. -/
theorem xdrvCall207_compiled (energyOn : Bool) {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hinit : Matches env b0 b0 (xdrvInit spCall 207 energyOn)) :
    ∃ b1, boardRun TasmotaOff.fullCode noUnaligned (xdrv207Steps energyOn) b0 = some b1 ∧
      b1.cpu.halted = false ∧ b1.cpu.trap = none ∧
      b1.cpu.pc = mask (env 1) ∧
      read b1.cpu 2 = mask spCall ∧
      read b1.cpu 3 = mask gpVal ∧
      read b1.cpu 10 = 0 ∧
      gpioTrace b1 = gpioTrace b0 ∧
      (∀ r ∈ ([8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List Reg),
        read b1.cpu r = mask (env r.val)) ∧
      (∀ a, ¬(spCall - 400 ≤ a ∧ a < spCall) → C3.byteAt b1 a = C3.byteAt b0 a) := by
  obtain ⟨b1, hrun, hh, ht, hpc, hr2, hr3, hr10, htrace, hcallee, hframe⟩ :=
    callback_of_check (xdrvCall207_check energyOn) hperm heven hinit
  refine ⟨b1, hrun, hh, ht, hpc, hr2, hr3, hr10, htrace, hcallee, fun a ha => hframe a ?_⟩
  simp only [xdrv207DirtyOk, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

-- =========================================================================
-- 3. All 48 compiled Xsns functions ENABLED on event 27 (FUNC_SET_POWER)
-- =========================================================================

theorem xsnsCall27_check (energyOn : Bool) :
    (symRun TasmotaOff.fullCode tsPerm noUnaligned (xsns27Steps energyOn) (xsnsInit spDrv 27 energyOn)).map
      (callbackPostOk spDrv (xsns27DirtyOk spDrv)) = some true := by
  cases energyOn <;> decide +kernel

/-- Compiled `XsnsCall(27)` with ALL 48 sensors enabled (`Settings->sensors = 0xffffffff`)
executes `XsnsEnabled`, `I2cEnabled`, and all 48 compiled `Xsns` functions in `kXsnsFuncPtr`
order, returns `0`, preserves all callee-saved registers and EVERY non-stack byte of RAM/MMIO. -/
theorem xsnsCall27_compiled (energyOn : Bool) {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hinit : Matches env b0 b0 (xsnsInit spDrv 27 energyOn)) :
    ∃ b1, boardRun TasmotaOff.fullCode noUnaligned (xsns27Steps energyOn) b0 = some b1 ∧
      b1.cpu.halted = false ∧ b1.cpu.trap = none ∧
      b1.cpu.pc = mask (env 1) ∧
      read b1.cpu 2 = mask spDrv ∧
      read b1.cpu 3 = mask gpVal ∧
      read b1.cpu 10 = 0 ∧
      gpioTrace b1 = gpioTrace b0 ∧
      (∀ r ∈ ([8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List Reg),
        read b1.cpu r = mask (env r.val)) ∧
      (∀ a, ¬(spDrv - 176 ≤ a ∧ a < spDrv) → C3.byteAt b1 a = C3.byteAt b0 a) := by
  obtain ⟨b1, hrun, hh, ht, hpc, hr2, hr3, hr10, htrace, hcallee, hframe⟩ :=
    callback_of_check (xsnsCall27_check energyOn) hperm heven hinit
  refine ⟨b1, hrun, hh, ht, hpc, hr2, hr3, hr10, htrace, hcallee, fun a ha => hframe a ?_⟩
  simp only [xsns27DirtyOk, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

-- =========================================================================
-- 4. Composed XdrvXsnsCall(27) wrapper (`0x4200df72`) at `spCall` via boardRun_add
-- =========================================================================

/-- `XdrvXsnsCall(27)` (`0x4200df72`) prologue (10 steps: calls `__riscv_save_2`, saving
`s2`/`s1`/`s0`/`ra` at `[spDrv, spCall)`, and enters `XdrvCall(27)` with `ra = 0x4200df80`),
middle (2 steps: calls `XsnsCall(27)` with `ra = 0x4200df86`), and epilogue (8 steps:
jumps to `__riscv_restore_2`, restoring `s2`/`s1`/`s0`/`ra`, and returns). -/
def xdrvXsnsPrologueInit : SymState :=
  { pc := .lit 0x4200df72
    regs := initCalleeRegs1 spCall 27
    mem := MemTree.ofList (unkRegion spDrv 16)
    dirty := .empty }

def savedFrameBytes : List (Nat × SByte) :=
  placeBytes spDrv (packSVal 4 (.sym 18)) ++
  placeBytes (spDrv + 4) (packSVal 4 (.sym 9)) ++
  placeBytes (spDrv + 8) (packSVal 4 (.sym 8)) ++
  placeBytes (spDrv + 12) (packSVal 4 (.sym 1))

theorem xdrvXsnsPrologue_check :
    (symRun TasmotaOff.fullCode tsPerm noUnaligned 10 xdrvXsnsPrologueInit).map
      (fun st =>
        decide (st.gpio = some []) && st.pc == .lit 0x4207ae66 &&
        st.rd 1 == .lit 0x4200df80 &&
        st.rd 2 == .lit spDrv &&
        st.rd 3 == .lit gpVal &&
        st.rd 8 == .lit 27 &&
        st.rd 9 == .sym 9 &&
        st.rd 10 == .lit 27 &&
        st.rd 18 == .sym 18 && st.rd 19 == .sym 19 &&
        st.rd 20 == .sym 20 && st.rd 21 == .sym 21 &&
        st.rd 22 == .sym 22 && st.rd 23 == .sym 23 &&
        st.rd 24 == .sym 24 && st.rd 25 == .sym 25 &&
        st.rd 26 == .sym 26 && st.rd 27 == .sym 27 &&
        savedFrameBytes.all (fun (a, sb) => st.mem.get a == some sb) &&
        st.dirty.all fun a _ => spDrv ≤ a && a < spCall) = some true := by
  decide +kernel

def xdrvXsnsMidInit : SymState :=
  { pc := .lit 0x4200df80
    regs := RegTree.ofFn fun r =>
      match r.val with
      | 0 => .lit 0 | 2 => .lit spDrv | 3 => .lit gpVal | 8 => .lit 27 | 9 => .sym 9
      | 18 => .sym 18 | 19 => .sym 19 | 20 => .sym 20 | 21 => .sym 21 | 22 => .sym 22
      | 23 => .sym 23 | 24 => .sym 24 | 25 => .sym 25 | 26 => .sym 26 | 27 => .sym 27
      | _ => .unk
    mem := .empty
    dirty := .empty }

theorem xdrvXsnsMid_check :
    (symRun TasmotaOff.fullCode tsPerm noUnaligned 2 xdrvXsnsMidInit).map (fun st =>
      decide (st.gpio = some []) && st.pc == .lit 0x4207af08 && st.rd 1 == .lit 0x4200df86 &&
      st.rd 2 == .lit spDrv && st.rd 3 == .lit gpVal && st.rd 8 == .lit 27 &&
      st.rd 9 == .sym 9 && st.rd 10 == .lit 27 &&
      st.rd 18 == .sym 18 && st.rd 19 == .sym 19 && st.rd 20 == .sym 20 &&
      st.rd 21 == .sym 21 && st.rd 22 == .sym 22 && st.rd 23 == .sym 23 &&
      st.rd 24 == .sym 24 && st.rd 25 == .sym 25 && st.rd 26 == .sym 26 &&
      st.rd 27 == .sym 27 && st.dirty == .empty) = some true := by
  decide +kernel

def xdrvXsnsEpilogueInit : SymState :=
  { pc := .lit 0x4200df86
    regs := RegTree.ofFn fun r =>
      match r.val with
      | 0 => .lit 0 | 2 => .lit spDrv | 3 => .lit gpVal | 10 => .lit 0
      | 19 => .sym 19 | 20 => .sym 20 | 21 => .sym 21 | 22 => .sym 22
      | 23 => .sym 23 | 24 => .sym 24 | 25 => .sym 25 | 26 => .sym 26 | 27 => .sym 27
      | _ => .unk
    mem := MemTree.ofList savedFrameBytes
    dirty := .empty }

theorem xdrvXsnsEpilogue_check :
    (symRun TasmotaOff.fullCode tsPerm noUnaligned 8 xdrvXsnsEpilogueInit).map
      (callbackPostOk spCall (fun _ => false)) = some true := by
  decide +kernel

def xdrvXsns27Steps (energyOn : Bool) : Nat :=
  10 + xdrv27Steps energyOn + 2 + xsns27Steps energyOn + 8

/-- Composed end-to-end `XdrvXsnsCall(27)` (`0x4200df72`) theorem at `spCall` over ALL 41
compiled `Xdrv` drivers AND ALL 48 enabled compiled `Xsns` sensors on any `C3.Board` satisfying the stated entry conditions, via
`boardRun_add`. -/
theorem xdrvXsnsCall27_compiled (energyOn : Bool) {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hhalted : b0.cpu.halted = false) (htrap : b0.cpu.trap = none)
    (hpc : b0.cpu.pc = 0x4200df72)
    (hregs : ∀ r : Reg, ((initCalleeRegs1 spCall 27).get r).ok env (read b0.cpu r))
    (hstack16 : ∀ a, spDrv ≤ a → a < spCall → ∃ by_, C3.byteAt b0 a = some by_)
    (hxdrvMem : ∀ a sb, (MemTree.ofList (xdrvMem spDrv energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_)
    (hxsnsMem : ∀ a sb, (MemTree.ofList (xsnsMem spDrv energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_) :
    ∃ b1, boardRun TasmotaOff.fullCode noUnaligned (xdrvXsns27Steps energyOn) b0 = some b1 ∧
      b1.cpu.halted = false ∧ b1.cpu.trap = none ∧
      b1.cpu.pc = mask (env 1) ∧
      read b1.cpu 2 = mask spCall ∧
      read b1.cpu 3 = mask gpVal ∧
      read b1.cpu 10 = 0 ∧
      gpioTrace b1 = gpioTrace b0 ∧
      (∀ r ∈ ([8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List Reg),
        read b1.cpu r = mask (env r.val)) ∧
      (∀ a, xdrv27DirtyOk spDrv energyOn a = false → ¬(spDrv ≤ a ∧ a < spCall) →
        C3.byteAt b1 a = C3.byteAt b0 a) ∧
      (∀ i < 4, C3.byteAt b1 (gpioW1TS + i) = C3.byteAt b0 (gpioW1TS + i) ∧
                C3.byteAt b1 (gpioW1TC + i) = C3.byteAt b0 (gpioW1TC + i)) := by
  -- 1. Prologue (10 steps): 0x4200df72 -> 0x4207ae66 (ra=0x4200df80, sp'=spDrv, s0=27, a0=27)
  have hpro := xdrvXsnsPrologue_check
  rw [Option.map_eq_some_iff] at hpro
  obtain ⟨stP, hrunP, hokP⟩ := hpro
  have hinitP : Matches env b0 b0 xdrvXsnsPrologueInit := by
    apply Matches.init hhalted htrap (by exact hpc)
    · intro r; unfold SymState.rd
      by_cases hr0 : r = 0
      · subst hr0; simp [SVal.ok, Machine.RiscV.read, mask]
      · simp only [hr0, ↓reduceIte]; exact hregs r
    · intro a sb hget
      have ha : spDrv ≤ a ∧ a < spCall := by
        have hall : (MemTree.ofList (unkRegion spDrv 16)).all
            (fun k _ => spDrv ≤ k && k < spCall) = true := by decide +kernel
        have := MemTree.all_get hall hget
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this
      obtain ⟨by_, hby⟩ := hstack16 a ha.1 ha.2
      have hunk : sb = .unk := by
        have hall : (MemTree.ofList (unkRegion spDrv 16)).all
            (fun _ v => v == .unk) = true := by decide +kernel
        exact eq_of_beq (MemTree.all_get hall hget)
      subst hunk; exact ⟨by_, hby, trivial⟩
    · rfl
  obtain ⟨bP, hbrunP, hmP⟩ := symRun_sound hperm heven hinitP hrunP
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hokP
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgpioP, hpcP⟩, hr1P⟩, hr2P⟩, hr3P⟩, hr8P⟩, hr9P⟩, hr10P⟩, hr18P⟩, hr19P⟩,
    hr20P⟩, hr21P⟩, hr22P⟩, hr23P⟩, hr24P⟩, hr25P⟩, hr26P⟩, hr27P⟩, hsavedP⟩, hdirtyP⟩ := hokP
  have hframeP : ∀ a, ¬(spDrv ≤ a ∧ a < spCall) → C3.byteAt bP a = C3.byteAt b0 a := by
    intro a hna; apply hmP.frame
    cases hlu : stP.dirty.get a with
    | none => rfl
    | some sb =>
      have htr := MemTree.all_get hdirtyP hlu
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htr; exact absurd htr hna
  have hpermP : PermOk bP tsPerm := by
    intro p n w hp; obtain ⟨hne, hm_⟩ := hperm p n w hp
    exact ⟨hne, by simp only [C3.mapped, hmP.regions]; exact hm_⟩
  -- 2. XdrvCall(27) with env1 (env1 1 = 0x4200df80, env1 8 = 27, else env)
  let env1 : Nat → Nat := fun id => if id == 1 then 0x4200df80 else if id == 8 then 27 else env id
  have heven1 : SymEven env1 := by simp [SymEven, env1, mask, modulus]
  have hmemD_ok : ∀ a sb, (MemTree.ofList (xdrvMem spDrv energyOn)).get a = some sb →
      ∃ by_, C3.byteAt bP a = some by_ ∧ sb.ok env1 by_ := by
    intro a sb hget
    have hall : (MemTree.ofList (xdrvMem spDrv energyOn)).all
        (fun k v => !(spDrv ≤ k && k < spCall) && (match v with | .sym _ _ => false | _ => true)) = true := by
      apply MemTree.all_ofList; cases energyOn <;> decide +kernel
    have hkv := MemTree.all_get hall hget
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hkv
    have hna : ¬(spDrv ≤ a ∧ a < spCall) := by omega
    obtain ⟨by_, hby, hok⟩ := hxdrvMem a sb hget
    refine ⟨by_, by rw [hframeP a hna]; exact hby, ?_⟩
    cases sb with
    | lit x => exact hok
    | unk => trivial
    | sym _ _ => simp at hkv
  have hinitD : Matches env1 bP bP (xdrvInit spDrv 27 energyOn) := by
    apply Matches.init hmP.halted hmP.trap (by have := hmP.pc; rw [hpcP] at this; exact this)
    · intro r; unfold SymState.rd
      by_cases hr0 : r = 0
      · subst hr0; simp [SVal.ok, Machine.RiscV.read, mask]
      · simp only [hr0, ↓reduceIte, xdrvInit, initCalleeRegs1, RegTree.get_ofFn]
        rcases r with ⟨rv, hrv⟩
        match rv with
        | 0 => exact absurd rfl hr0
        | 1 => have := hmP.regs 1; rw [hr1P] at this; exact this
        | 2 => have := hmP.regs 2; rw [hr2P] at this; exact this
        | 3 => have := hmP.regs 3; rw [hr3P] at this; exact this
        | 8 => have := hmP.regs 8; rw [hr8P] at this; exact this
        | 9 => have := hmP.regs 9; rw [hr9P] at this; exact this
        | 10 => have := hmP.regs 10; rw [hr10P] at this; exact this
        | 18 => have := hmP.regs 18; rw [hr18P] at this; exact this
        | 19 => have := hmP.regs 19; rw [hr19P] at this; exact this
        | 20 => have := hmP.regs 20; rw [hr20P] at this; exact this
        | 21 => have := hmP.regs 21; rw [hr21P] at this; exact this
        | 22 => have := hmP.regs 22; rw [hr22P] at this; exact this
        | 23 => have := hmP.regs 23; rw [hr23P] at this; exact this
        | 24 => have := hmP.regs 24; rw [hr24P] at this; exact this
        | 25 => have := hmP.regs 25; rw [hr25P] at this; exact this
        | 26 => have := hmP.regs 26; rw [hr26P] at this; exact this
        | 27 => have := hmP.regs 27; rw [hr27P] at this; exact this
        | 4 | 5 | 6 | 7 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 28 | 29 | 30 | 31 => trivial
        | _ + 32 => omega
    · dsimp only [xdrvInit]; exact hmemD_ok
    · rfl
  obtain ⟨bD, hbrunD, hhD, htD, hpcD, hr2D, hr3D, _, htraceD, hcalD, hframeD, _⟩ :=
    xdrvCall27_compiled energyOn hpermP heven1 hinitD
  have hcheckD := xdrvCall27_check energyOn
  rw [Option.map_eq_some_iff] at hcheckD
  obtain ⟨stD, hrunD, _⟩ := hcheckD
  obtain ⟨bD', hbrunD', hmD'⟩ := symRun_sound hpermP heven1 hinitD hrunD
  rw [hbrunD] at hbrunD'; obtain rfl := Option.some.inj hbrunD'
  have hregD : bD.regions = b0.regions := by rw [hmD'.regions, hmP.regions]
  have hpermD : PermOk bD tsPerm := by
    intro p n w hp; obtain ⟨hne, hm_⟩ := hperm p n w hp
    exact ⟨hne, by simp only [C3.mapped, hregD]; exact hm_⟩
  -- 3. Middle (2 steps): 0x4200df80 -> 0x4207af08 (ra=0x4200df86, sp=spDrv, s0=27, a0=27)
  have hmid := xdrvXsnsMid_check
  rw [Option.map_eq_some_iff] at hmid
  obtain ⟨stM, hrunM, hokM⟩ := hmid
  have hinitM : Matches env bD bD xdrvXsnsMidInit := by
    apply Matches.init hhD htD (by simpa [SPC.ok, xdrvXsnsMidInit, env1, mask, modulus] using hpcD)
    · intro r; unfold SymState.rd
      by_cases hr0 : r = 0
      · subst hr0; simp [SVal.ok, Machine.RiscV.read, mask]
      · simp only [hr0, ↓reduceIte, xdrvXsnsMidInit, RegTree.get_ofFn]
        rcases r with ⟨rv, hrv⟩
        match rv with
        | 0 => exact absurd rfl hr0
        | 2 => exact hr2D
        | 3 => exact hr3D
        | 8 => exact hcalD 8 (by decide)
        | 9 => exact hcalD 9 (by decide)
        | 18 => exact hcalD 18 (by decide)
        | 19 => exact hcalD 19 (by decide)
        | 20 => exact hcalD 20 (by decide)
        | 21 => exact hcalD 21 (by decide)
        | 22 => exact hcalD 22 (by decide)
        | 23 => exact hcalD 23 (by decide)
        | 24 => exact hcalD 24 (by decide)
        | 25 => exact hcalD 25 (by decide)
        | 26 => exact hcalD 26 (by decide)
        | 27 => exact hcalD 27 (by decide)
        | 1 | 4 | 5 | 6 | 7 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 28 | 29 | 30 | 31 => trivial
        | _ + 32 => omega
    · intro a sb hget; simp [xdrvXsnsMidInit, MemTree.get, MemTree.getAux] at hget
    · rfl
  obtain ⟨bM, hbrunM, hmM⟩ := symRun_sound hpermD heven hinitM hrunM
  simp only [Bool.and_eq_true, beq_iff_eq] at hokM
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgpioM, hpcM⟩, hr1M⟩, hr2M⟩, hr3M⟩, hr8M⟩, hr9M⟩, hr10M⟩,
    hr18M⟩, hr19M⟩, hr20M⟩, hr21M⟩, hr22M⟩, hr23M⟩, hr24M⟩, hr25M⟩, hr26M⟩, hr27M⟩, hdirtyM⟩ := hokM
  have hframeM : ∀ a, C3.byteAt bM a = C3.byteAt bD a := by
    intro a; apply hmM.frame; simp [hdirtyM, MemTree.get, MemTree.getAux]
  have hpermM : PermOk bM tsPerm := by
    intro p n w hp; obtain ⟨hne, hm_⟩ := hpermD p n w hp
    exact ⟨hne, by simp only [C3.mapped, hmM.regions]; exact hm_⟩
  -- 4. XsnsCall(27) with env2 (env2 1 = 0x4200df86, env2 8 = 27, else env)
  let env2 : Nat → Nat := fun id => if id == 1 then 0x4200df86 else if id == 8 then 27 else env id
  have heven2 : SymEven env2 := by simp [SymEven, env2, mask, modulus]
  have hmemS_ok : ∀ a sb, (MemTree.ofList (xsnsMem spDrv energyOn)).get a = some sb →
      ∃ by_, C3.byteAt bM a = some by_ ∧ sb.ok env2 by_ := by
    intro a sb hget
    have hall : (MemTree.ofList (xsnsMem spDrv energyOn)).all
        (fun k v =>
          !(spDrv ≤ k && k < spCall) &&
          ((v == .unk) || (!xdrv27DirtyOk spDrv energyOn k && (match v with | .sym _ _ => false | _ => true)))) = true := by
      cases energyOn <;> decide +kernel
    have hkv := MemTree.all_get hall hget
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkv
    have hnaP : ¬(spDrv ≤ a ∧ a < spCall) := by
      have := hkv.1; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at this; omega
    obtain ⟨by0, hby0, hok0⟩ := hxsnsMem a sb hget
    cases sb with
    | unk =>
      cases hgd : stD.dirty.get a with
      | some sbD =>
        obtain ⟨byD, hbyD, _⟩ := hmD'.mem a sbD (hmD'.dirtyMem a sbD hgd)
        exact ⟨byD, by rw [hframeM a]; exact hbyD, trivial⟩
      | none =>
        exact ⟨by0, by rw [hframeM a, hmD'.frame a hgd, hframeP a hnaP]; exact hby0, trivial⟩
    | sym _ _ => simp at hkv
    | lit x =>
      have hnaD : xdrv27DirtyOk spDrv energyOn a = false := by
        have h2 := hkv.2
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          beq_iff_eq, reduceCtorEq, false_or] at h2
        exact h2.1
      refine ⟨by0, ?_, hok0⟩
      rw [hframeM a, hframeD a hnaD, hframeP a hnaP]; exact hby0
  have hinitS : Matches env2 bM bM (xsnsInit spDrv 27 energyOn) := by
    apply Matches.init hmM.halted hmM.trap (by have := hmM.pc; rw [hpcM] at this; exact this)
    · intro r; unfold SymState.rd
      by_cases hr0 : r = 0
      · subst hr0; simp [SVal.ok, Machine.RiscV.read, mask]
      · simp only [hr0, ↓reduceIte, xsnsInit, initCalleeRegs1, RegTree.get_ofFn]
        rcases r with ⟨rv, hrv⟩
        match rv with
        | 0 => exact absurd rfl hr0
        | 1 => have := hmM.regs 1; rw [hr1M] at this; exact this
        | 2 => have := hmM.regs 2; rw [hr2M] at this; exact this
        | 3 => have := hmM.regs 3; rw [hr3M] at this; exact this
        | 8 => have := hmM.regs 8; rw [hr8M] at this; exact this
        | 9 => have := hmM.regs 9; rw [hr9M] at this; exact this
        | 10 => have := hmM.regs 10; rw [hr10M] at this; exact this
        | 18 => have := hmM.regs 18; rw [hr18M] at this; exact this
        | 19 => have := hmM.regs 19; rw [hr19M] at this; exact this
        | 20 => have := hmM.regs 20; rw [hr20M] at this; exact this
        | 21 => have := hmM.regs 21; rw [hr21M] at this; exact this
        | 22 => have := hmM.regs 22; rw [hr22M] at this; exact this
        | 23 => have := hmM.regs 23; rw [hr23M] at this; exact this
        | 24 => have := hmM.regs 24; rw [hr24M] at this; exact this
        | 25 => have := hmM.regs 25; rw [hr25M] at this; exact this
        | 26 => have := hmM.regs 26; rw [hr26M] at this; exact this
        | 27 => have := hmM.regs 27; rw [hr27M] at this; exact this
        | 4 | 5 | 6 | 7 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 28 | 29 | 30 | 31 => trivial
        | _ + 32 => omega
    · dsimp only [xsnsInit]; exact hmemS_ok
    · rfl
  obtain ⟨bS, hbrunS, hhS, htS, hpcS, hr2S, hr3S, hr10S, htraceS, hcalS, hframeS⟩ :=
    xsnsCall27_compiled energyOn hpermM heven2 hinitS
  have hregS : bS.regions = b0.regions := by
    have hcheck := xsnsCall27_check energyOn
    rw [Option.map_eq_some_iff] at hcheck
    obtain ⟨_, hrunS, _⟩ := hcheck
    obtain ⟨bS', hbrunS', hmS'⟩ := symRun_sound hpermM heven2 hinitS hrunS
    rw [hbrunS] at hbrunS'; obtain rfl := Option.some.inj hbrunS'
    rw [hmS'.regions, hmM.regions, hregD]
  have hpermS : PermOk bS tsPerm := by
    intro p n w hp; obtain ⟨hne, hm_⟩ := hperm p n w hp
    exact ⟨hne, by simp only [C3.mapped, hregS]; exact hm_⟩
  -- 5. Epilogue (8 steps): 0x4200df86 -> returns to env 1 with spCall, a0=0, s0..s11 restored
  have hinitE : Matches env bS bS xdrvXsnsEpilogueInit := by
    apply Matches.init hhS htS (by simpa [SPC.ok, xdrvXsnsEpilogueInit, env2, mask, modulus] using hpcS)
    · intro r; unfold SymState.rd
      by_cases hr0 : r = 0
      · subst hr0; simp [SVal.ok, Machine.RiscV.read, mask]
      · simp only [hr0, ↓reduceIte, xdrvXsnsEpilogueInit, RegTree.get_ofFn]
        rcases r with ⟨rv, hrv⟩
        match rv with
        | 0 => exact absurd rfl hr0
        | 2 => exact hr2S
        | 3 => exact hr3S
        | 10 => simpa [SVal.ok, mask, modulus] using hr10S
        | 19 => exact hcalS 19 (by decide)
        | 20 => exact hcalS 20 (by decide)
        | 21 => exact hcalS 21 (by decide)
        | 22 => exact hcalS 22 (by decide)
        | 23 => exact hcalS 23 (by decide)
        | 24 => exact hcalS 24 (by decide)
        | 25 => exact hcalS 25 (by decide)
        | 26 => exact hcalS 26 (by decide)
        | 27 => exact hcalS 27 (by decide)
        | 1 | 4 | 5 | 6 | 7 | 8 | 9 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 28 | 29 | 30 | 31 => trivial
        | _ + 32 => omega
    · intro a sb hget
      have hmemSaved : (a, sb) ∈ savedFrameBytes := by
        have hall : xdrvXsnsEpilogueInit.mem.all (fun k v => savedFrameBytes.contains (k, v)) = true := by
          decide +kernel
        exact List.elem_iff.mp (MemTree.all_get hall hget)
      have hgetP : stP.mem.get a = some sb := hsavedP (a, sb) hmemSaved
      obtain ⟨by_, hbyP, hokP_⟩ := hmP.mem a sb hgetP
      have haBounds : spDrv ≤ a ∧ a < spCall := by
        have hall : savedFrameBytes.all (fun (k, _) => spDrv ≤ k && k < spCall) = true := by decide +kernel
        have := List.all_eq_true.mp hall (a, sb) hmemSaved
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this
      have hnaS : ¬(spDrv - 176 ≤ a ∧ a < spDrv) := by omega
      have hnaD : xdrv27DirtyOk spDrv energyOn a = false := by
        have h16 : a = spDrv ∨ a = spDrv+1 ∨ a = spDrv+2 ∨ a = spDrv+3 ∨
                   a = spDrv+4 ∨ a = spDrv+5 ∨ a = spDrv+6 ∨ a = spDrv+7 ∨
                   a = spDrv+8 ∨ a = spDrv+9 ∨ a = spDrv+10 ∨ a = spDrv+11 ∨
                   a = spDrv+12 ∨ a = spDrv+13 ∨ a = spDrv+14 ∨ a = spDrv+15 := by
          simp only [spDrv, spCall] at haBounds ⊢; omega
        rcases h16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases energyOn <;> decide
      refine ⟨by_, ?_, hokP_⟩
      rw [hframeS a hnaS, hframeM a, hframeD a hnaD]; exact hbyP
    · rfl
  obtain ⟨bE, hbrunE, hhE, htE, hpcE, hr2E, hr3E, hr10E, htraceE, hcalE, hframeE⟩ :=
    callback_of_check xdrvXsnsEpilogue_check hpermS heven hinitE
  -- Compose all 5 phases via boardRun_add
  have hrunAll : boardRun TasmotaOff.fullCode noUnaligned (xdrvXsns27Steps energyOn) b0 = some bE := by
    unfold xdrvXsns27Steps
    rw [boardRun_add, boardRun_add, boardRun_add, boardRun_add]
    simp [hbrunP, hbrunD, hbrunM, hbrunS, hbrunE]
  have hframeAll : ∀ a, xdrv27DirtyOk spDrv energyOn a = false → ¬(spDrv ≤ a ∧ a < spCall) →
      C3.byteAt bE a = C3.byteAt b0 a := by
    intro a hnaD hnaP
    have hnaS : ¬(spDrv - 176 ≤ a ∧ a < spDrv) := by
      intro h
      have h1 : (spDrv - 400 ≤ a && a < spDrv) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      have htrue : xdrv27DirtyOk spDrv energyOn a = true := by
        unfold xdrv27DirtyOk; rw [h1]; simp
      rw [htrue] at hnaD; contradiction
    rw [hframeE a rfl, hframeS a hnaS, hframeM a, hframeD a hnaD, hframeP a hnaP]
  have htraceAll : gpioTrace bE = gpioTrace b0 := by
    rw [htraceE, htraceS, hmM.trace _ (of_decide_eq_true hgpioM), htraceD,
      hmP.trace _ (of_decide_eq_true hgpioP)]
    simp
  refine ⟨bE, hrunAll, hhE, htE, hpcE, hr2E, hr3E, hr10E, htraceAll, hcalE, hframeAll, fun i hi => ⟨?_, ?_⟩⟩
  · apply hframeAll
    · have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi4 with rfl | rfl | rfl | rfl <;> cases energyOn <;> decide
    · simp only [spDrv, spCall, gpioW1TS]; omega
  · apply hframeAll
    · have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi4 with rfl | rfl | rfl | rfl <;> cases energyOn <;> decide
    · simp only [spDrv, spCall, gpioW1TC]; omega

#print axioms dromTables_match_artifact
#print axioms xdrvCall27_compiled
#print axioms xdrvCall207_compiled
#print axioms xsnsCall27_compiled
#print axioms xdrvXsnsCall27_compiled

end TasmotaOff.Drivers
