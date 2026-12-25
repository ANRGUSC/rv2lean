import TasmotaOffDrivers

/-!
Conditional TS-D verification of ten OFF command/source cases against the linked
RV32IMC instruction windows (`TasmotaOff.fullCode`, TS-D ELF/BIN pair
`b347df7d...` / `5e092824...`). The theorems start at explicit entry states with
register, byte and permission premises. They do not establish boot reachability,
interrupt behavior, or physical relay behavior.

`tsStepWith` / `tsRunWith` execute the driver, sensor and GPIO code and model
20 services, including logging, allocation, ROM helpers and MQTT publication.
The service effects and exceptional unaligned load rule are assumptions.
`gpioTrace` filters the board CPU event history for stores that overlap the
GPIO page. The normal OFF path extends that history by exactly one 32-bit
store of 0x20. No assumption is made about the initial register contents
at either GPIO output address.

1. **Stage A (`cmndPower_off_complete`)**: compiled `CmndPower` -> `ExecuteCommandPower` /
   `SetAllPower` -> `_SendDeviceGroupMessage` -> `SetDevicePower` -> **ALL 41 compiled `Xdrv`
   drivers + ALL 48 enabled compiled `Xsns` sensors** (`XdrvXsnsCall(27)` and `XdrvCall(207)`)
   -> **compiled `DigitalWrite` -> `PinUsed` -> `Pin` -> `digitalWrite` -> `perimanGetPinBus`
   -> `gpio_set_level` -> modeled ESP32-C3 MMIO (`GPIO_OUT_W1TC_REG` / `GPIO_OUT_W1TS_REG`)**
   -> `DomoticzUpdatePowerState` -> `SetPulseTimer` -> `MqttPublishPowerState` -> `ResponseClear`
   -> return, quantified over `index0 : Bool` (`Power`/`Power1` vs `Power0`), `wasOn : Bool`,
   `inverted : Bool`, ALL five non-always-on policy modes `pos ∈ {0, 1, 2, 3, 5}`,
   `energyOn : Bool`, and any `C3.Board` satisfying the entry assumptions.

2. **Stage B (Override Contrasts)**:
   - `cmndPower_alwaysOn_override`: `Settings->poweronstate = 4` (`POWER_ALL_ALWAYS_ON`)
     overrides OFF to ON (`TasmotaGlobal.power = 1`, writes `0x20` to the active ON MMIO
     register) through all 41 compiled drivers, 48 enabled sensors, and compiled `digitalWrite`.
   - `cmndPower_powerLock_override_power1`: `Settings->powerlock = 1` blocks `Power1 OFF`
     (logs via `AddLog`, performs ZERO writes to both `W1TS` and `W1TC`, preserves `wasOn`).
   - `cmndPower_powerLock_override_power0`: `Settings->powerlock = 1` on `Power0 OFF` with
     `wasOn = true` preserves `TasmotaGlobal.power = 1` and re-asserts the ON MMIO register.

3. **Stage C (Parser cases and representative sources)**:
   - `strcasecmp_power_all_32_cases`: all 32 ASCII case variants of `"Power"` match `"Power"`.
   - `getStateNumber_off_all_8_cases`: all 8 ASCII case variants of `"OFF"` return `0`.
   - `getStateNumber_all_9_synonyms`: all 9 state-0 synonyms in `kStateText` return `0`.
   - `showSource_boundary_sources`: compiled `ShowSource` (`GetTextIndexed` over `kCommandSource`)
     across boundary & representative sources (`SRC_MQTT=1`, `SRC_SERIAL=6`, `SRC_WEBCONSOLE=9`,
     `SRC_TELNET=34`) with memory preserved outside the modeled stack.

4. **Stage D (`executeCommand_off_complete` & `executeCommand_aligned_zero_unaligned`)**:
   ONE unbroken `tsRun` from `ExecuteCommand` (`0x42006ef0`) through `ShowSource` ->
   `CommandHandler` -> `DecodeCommand` -> `CmndPower` -> all 41 compiled drivers + 48
   enabled compiled sensors -> compiled GPIO MMIO -> compiled `ResponseData`/`ResponseLength`
   -> caller return (`mask (env 1)`), quantified over 10 OFF command/source pairs
   (`Power1 OFF`, `Power OFF`, `Power0 OFF`, `Power1 0`, `Power 0`, `Power0 0`, `pOwEr1 oFf`,
   `Power1 Close`, 4-space aligned `Power1    OFF` with zero unaligned loads, and `Power1 OFF` with `SRC_MQTT=1`),
   `wasOn`, `inverted`, all 5 normal policy modes `pos`, `energyOn`, and any `C3.Board` satisfying the entry assumptions.
-/
namespace TasmotaOff.Complete
open RV2Lean Machine.RiscV Tasmota TasmotaOff.Symbolic TasmotaOff.Gpio TasmotaOff.Drivers

-- Serialize large kernel reductions to bound peak memory during CI.
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

-- =========================================================================
-- Shared addresses and artifact-bound DROM tables
-- =========================================================================

def reqAddr : Nat := 0x3fca0000
def heapAddr : Nat := 0x3fca1000
def busHandle : Nat := gpio5BusHandle

/-- Stack pointer at `CmndPower` entry (`0x420016ba`) aligned so `SetDevicePower` calls
`XdrvXsnsCall(27)` and `XdrvCall(207)` at `spCall = 0x3fcc0de0` for BOTH `Power`/`Power1`
(`index0 = false`) and `Power0` (`index0 = true`). -/
def spCmd (index0 : Bool) : Nat := if index0 then 0x3fcc0e40 else 0x3fcc0e80

/-- 16-byte-aligned stack pointer at `ExecuteCommand` entry (`0x42006ef0`):
`0x3fcc1000` for `Power`/`Power1` and `0x3fcc0fc0` for `Power0`, reaching `CmndPower`
at `spCmd index0`. -/
def spExec (index0 : Bool) : Nat := spCmd index0 + 384

def unalignedStrcmp (pc : Nat) : Bool := pc == 0x4038ae74

def kStateTextStr : String :=
  "OFF|Off|FALSE|False|STOP|Stop|Celsius|DOWN|Close|ON|On|TRUE|True|START|Start|Fahrenheit|User|TOGGLE|Toggle|Admin|BLINK|Blink|BLINKOFF|BlinkOff|UP|Open|ALL"
def kStateNumberList : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 100, 100, 255]
def kTasmotaCommandsStr : String :=
  "|WifiNoSleep|Upgrade|Upload|OtaUrl|SerialLog|Restart|Backlog|Delay|Power|"
def kCommandSourceStr : String :=
  "I|MQTT|Restart|Button|Switch|Backlog|Serial|WebGui|WebCommand|WebConsole|PulseTimer|Timer|Rule|MaxPower|MaxEnergy|Overtemp|Light|Knx|Display|Wemo|Hue|Retry|Remote|Shutter|Thermostat|Chat|TCL|Berry|File|SSerial|UsbConsole|SO47|Sensor|Web|Telnet"

def strBytes (addr : Nat) (s : String) : List (Nat × SByte) :=
  bytesLit addr (s.toList.map Char.toNat ++ [0])

def frontDromBytes : List (Nat × SByte) :=
  strBytes 0x3c170158 kStateTextStr ++
  bytesLit 0x3c1701f4 kStateNumberList ++
  wordLit 0x3c170418 0x420016ba ++
  bytesLit 0x3c170598 (kTasmotaCommandsStr.toList.map Char.toNat) ++
  bytesLit 0x3c170a10 [0x01, 0x7f] ++
  strBytes 0x3c177e04 kCommandSourceStr ++
  wordLit 0x3c1e79c0 0 ++
  strBytes 0x3c1e80ac "SERIALSEND" ++
  bytesLit 0x3c1e80b8 [0x5f, 0x31, 0, 0] ++
  wordLit 0x3c1ffdb0 0x3f

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def sbytesToHex (xs : List (Nat × SByte)) : String :=
  String.ofList <| xs.flatMap fun (_, sb) =>
    match sb with
    | .lit b => [hexDigit (b.val / 16), hexDigit (b.val % 16)]
    | _ => ['?', '?']

/-- Verify that every front-end DROM segment in `frontDromBytes` matches the exact
artifact-bound DROM data in `TasmotaOff.drom` and `TasmotaOff.driverDrom`. -/
theorem frontDrom_match_artifact :
    (match TasmotaOff.driverDrom[0]?, TasmotaOff.driverDrom[1]?, TasmotaOff.driverDrom[3]?,
           TasmotaOff.drom[3]?, TasmotaOff.drom[4]?, TasmotaOff.drom[5]?,
           TasmotaOff.drom[6]?, TasmotaOff.drom[7]?, TasmotaOff.drom[8]? with
     | some sState, some sNum, some sSrc, some sCmd, some sFlag, some sEmpty, some sU1, some sSer, some sQ =>
       sState.region.base == 0x3c170158 && sState.hex == sbytesToHex (strBytes 0x3c170158 kStateTextStr) &&
       sNum.region.base == 0x3c1701f4 && sNum.hex == sbytesToHex (bytesLit 0x3c1701f4 kStateNumberList) &&
       sSrc.region.base == 0x3c177e04 && sSrc.hex == sbytesToHex (strBytes 0x3c177e04 kCommandSourceStr) &&
       sCmd.region.base == 0x3c170598 && sCmd.hex == sbytesToHex (bytesLit 0x3c170598 (kTasmotaCommandsStr.toList.map Char.toNat)) &&
       sFlag.region.base == 0x3c170a10 && sFlag.hex == sbytesToHex (bytesLit 0x3c170a10 [0x01, 0x7f]) &&
       sEmpty.region.base == 0x3c1e79c0 && sEmpty.hex == sbytesToHex (wordLit 0x3c1e79c0 0) &&
       sU1.region.base == 0x3c1e80b8 && sU1.hex == sbytesToHex (bytesLit 0x3c1e80b8 [0x5f, 0x31, 0, 0]) &&
       sSer.region.base == 0x3c1e80ac && sSer.hex == sbytesToHex (strBytes 0x3c1e80ac "SERIALSEND") &&
       sQ.region.base == 0x3c1ffdb0 && sQ.hex == sbytesToHex (wordLit 0x3c1ffdb0 0x3f)
     | _, _, _, _, _, _, _, _, _ => false) = true := by decide +kernel

-- =========================================================================
-- 1. Unified Complete System Step Relation (`tsStepWith` / `tsRunWith`) & Soundness
-- =========================================================================

def zeroServicePcs : List Nat := [
  0x420001ec, -- String::len (on empty SSO String)
  0x4200172a, -- Response_P
  0x4214f478, -- snprintf
  0x420b654a, -- String::invalidate
  0x42002040, -- AddLog
  0x420b7ef6, -- millis
  0x4038aaaa, -- free
  0x4201d26e, -- MqttPublishPowerState
  0x420016a6  -- ResponseClear
]

/-- The 20 modeled runtime, ROM, allocator, logging and MQTT service PCs.
ZERO driver (`Xdrv*`), ZERO sensor (`Xsns*`), and ZERO GPIO (`DigitalWrite`/`digitalWrite`/
`perimanGetPinBus`/`gpio_set_level`) addresses appear here. -/
def allServicePcs : List Nat :=
  [0x40000354, 0x40000374, 0x40000378, 0x400003f0, 0x40000408, 0x40000448, 0x40000830,
   0x4038aaa2, 0x4200068a, 0x4201110e, 0x420ad076] ++ zeroServicePcs

theorem allServicePcs_disjoint_fullCode :
    allServicePcs.all (fun pc => (TasmotaOff.fullCode pc).isNone) = true := by decide +kernel

def boardReadCStr (b : C3.Board) (p : Nat) : Nat → Option (List Nat)
  | 0 => none
  | k + 1 => do
    let by_ ← C3.byteAt b p
    if by_.val == 0 then some []
    else do
      let rest ← boardReadCStr b (p + 1) k
      return by_.val :: rest

def symReadCStr (m : MemTree) (p : Nat) : Nat → Option (List Nat)
  | 0 => none
  | k + 1 => do
    let .lit by_ ← m.get p | none
    if by_.val == 0 then some []
    else do
      let rest ← symReadCStr m (p + 1) k
      return by_.val :: rest

def boardWriteList : List (Nat × Nat) → C3.Board → Option C3.Board
  | [], b => some b
  | (a, v) :: rest, b => do
    let b' ← C3.store b a 1 v
    boardWriteList rest b'

def dramRangeOk (dst len : Nat) : Bool :=
  0x3fc80000 ≤ dst && dst + len ≤ 0x3fce0000

/-- Unified concrete step relation for TS-OFF over `TasmotaOff.fullCode` parameterized by
`unalignedOk` (`unalignedStrcmp` in general, or `noUnaligned` for 4-space aligned commands).
ZERO driver, sensor, or GPIO stubs. -/
def tsStepWith (unalignedOk : Nat → Bool) (b : C3.Board) : Option C3.Board := do
  let pc := b.cpu.pc
  if pc == 0x40000830 then lshrdi3Step b
  else if pc == 0x40000374 then
    guard (!b.cpu.halted && b.cpu.trap.isNone)
    let s ← boardReadCStr b (read b.cpu 10) 64
    return {b with cpu := {write b.cpu 10 s.length with pc := read b.cpu 1}}
  else if pc == 0x400003f0 then
    guard (!b.cpu.halted && b.cpu.trap.isNone)
    let dst := read b.cpu 10; let src := read b.cpu 11; let sz := read b.cpu 12
    let s ← boardReadCStr b src 64
    let take := if sz == 0 then [] else s.take (sz - 1) ++ [0]
    guard (dramRangeOk dst take.length)
    let b1 ← boardWriteList (take.zipIdx.map fun (v, i) => (dst + i, v)) b
    return {b1 with cpu := {write b1.cpu 10 s.length with pc := read b.cpu 1}}
  else if pc == 0x40000408 then
    guard (!b.cpu.halted && b.cpu.trap.isNone)
    let p := read b.cpu 10; let ch := read b.cpu 11 % 256
    let s ← boardReadCStr b p 64
    let lastIdx := (s.zipIdx.filter fun (v, _) => v == ch).foldl (fun _ (_, i) => some i) none
    let res := match lastIdx with | some i => p + i | none => 0
    return {b with cpu := {write b.cpu 10 res with pc := read b.cpu 1}}
  else if pc == 0x40000378 then
    guard (!b.cpu.halted && b.cpu.trap.isNone)
    let h := read b.cpu 10; let n := read b.cpu 11
    let hs ← boardReadCStr b h 64
    let ns ← boardReadCStr b n 64
    let found := (List.range (hs.length + 1)).find? fun i => (hs.drop i).take ns.length == ns
    let res := match found with | some i => h + i | none => 0
    return {b with cpu := {write b.cpu 10 res with pc := read b.cpu 1}}
  else if pc == 0x40000354 then
    guard (!b.cpu.halted && b.cpu.trap.isNone)
    let dst := read b.cpu 10; let val := read b.cpu 11; let len := read b.cpu 12
    guard (len ≤ 64 && dramRangeOk dst len)
    let b1 ← boardWriteList ((List.range len).map fun i => (dst + i, val)) b
    return {b1 with cpu := {write b1.cpu 10 dst with pc := read b.cpu 1}}
  else if pc == 0x40000448 then
    guard (!b.cpu.halted && b.cpu.trap.isNone)
    let v := read b.cpu 10; let dst := read b.cpu 11; let radix := read b.cpu 12
    guard (radix == 10 && v < 10 && dramRangeOk dst 2)
    let b1 ← boardWriteList [(dst, 48 + v), (dst + 1, 0)] b
    return {b1 with cpu := {write b1.cpu 10 dst with pc := read b.cpu 1}}
  else if pc == 0x4038aaa2 then
    guard (!b.cpu.halted && b.cpu.trap.isNone)
    return {b with cpu := {write b.cpu 10 heapAddr with pc := read b.cpu 1}}
  else if pc == 0x4200068a then
    guard (!b.cpu.halted && b.cpu.trap.isNone)
    return {b with cpu := {write b.cpu 10 0x3c1e79c0 with pc := read b.cpu 1}}
  else if pc == 0x4201110e then
    guard (!b.cpu.halted && b.cpu.trap.isNone)
    let buf := read b.cpu 10
    guard (dramRangeOk buf 2)
    let b1 ← boardWriteList [(buf, 88), (buf + 1, 0)] b
    return {b1 with cpu := {write b1.cpu 10 buf with pc := read b.cpu 1}}
  else if pc == 0x420ad076 then
    guard (!b.cpu.halted && b.cpu.trap.isNone)
    let dst := read b.cpu 10; let src := read b.cpu 11
    let s ← boardReadCStr b src 64
    guard (s.length ≤ 11 && dramRangeOk dst 16)
    let bytes := s ++ List.replicate (15 - s.length) 0 ++ [s.length]
    let b1 ← boardWriteList (bytes.zipIdx.map fun (v, i) => (dst + i, v)) b
    return {b1 with cpu := {write b1.cpu 10 dst with pc := read b.cpu 1}}
  else if zeroServicePcs.contains pc then
    guard (!b.cpu.halted && b.cpu.trap.isNone)
    return {b with cpu := {write b.cpu 10 0 with pc := read b.cpu 1}}
  else
    boardStep TasmotaOff.fullCode unalignedOk b

abbrev tsStep := tsStepWith unalignedStrcmp

def tsRunWith (unalignedOk : Nat → Bool) : Nat → C3.Board → Option C3.Board
  | 0, b => some b
  | n + 1, b => do tsRunWith unalignedOk n (← tsStepWith unalignedOk b)

abbrev tsRun := tsRunWith unalignedStrcmp

theorem tsRunWith_add (u : Nat → Bool) (m n : Nat) (b : C3.Board) :
    tsRunWith u (m + n) b = (tsRunWith u m b).bind (tsRunWith u n) := by
  induction m generalizing b with
  | zero => simp [tsRunWith]
  | succ m ih =>
    rw [Nat.succ_add]; simp only [tsRunWith, Option.bind_eq_bind]
    cases tsStepWith u b with | none => rfl | some c => exact ih c

private theorem of_guard_some {p : Prop} [Decidable p] {x : Unit}
    (h : (guard p : Option Unit) = some x) : p := by
  unfold guard at h; split at h <;> simp_all

private theorem mask_read (cpu : Machine.RiscV.State) (r : Reg) :
    mask (read cpu r) = read cpu r := by
  unfold Machine.RiscV.read
  split
  · simp [mask]
  · simp [mask, modulus]

private theorem boardStep_noUnaligned_to {u : Nat → Bool}
    (hu_spec : ∀ pc, u pc = true → pc = 0x4038ae74)
    {b b' : C3.Board}
    (h : boardStep TasmotaOff.fullCode noUnaligned b = some b') :
    boardStep TasmotaOff.fullCode u b = some b' := by
  simp only [boardStep, noUnaligned, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨img, hcode, hstep⟩ := h
  have hnotUnal : (u b.cpu.pc && (read b.cpu 10 % 4 != 0)) = false := by
    cases hu : (u b.cpu.pc && (read b.cpu 10 % 4 != 0)) with
    | false => rfl
    | true =>
      exfalso
      simp only [Bool.and_eq_true, bne_iff_ne] at hu
      obtain ⟨hupc, hmod⟩ := hu
      have hpc : b.cpu.pc = 0x4038ae74 := hu_spec _ hupc
      have hfc : TasmotaOff.fullCode 0x4038ae74 = some img := by rw [← hpc]; exact hcode
      have himg : ∃ c, TasmotaOff.fullCode 0x4038ae74 = some c ∧
          C3.fetch c.text (0x4038ae74 - c.base) = some (2, .lw 12 10 0) := by decide +kernel
      obtain ⟨c, hc, hfetch⟩ := himg
      rw [hc] at hfc; obtain rfl := Option.some.inj hfc
      simp only [C3.step, hpc, Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep
      obtain ⟨_, _, _, _, wi, hf, hexec⟩ := hstep
      rw [hfetch] at hf; obtain rfl := Option.some.inj hf
      have ha0 : addr b.cpu 10 0 = read b.cpu 10 := by
        unfold addr signed32 unsigned sext modulus
        have hlt : read b.cpu 10 < 2 ^ 32 := by
          unfold Machine.RiscV.read
          split
          · decide
          · exact Nat.mod_lt _ (by decide)
        simp only [Int.add_zero, Nat.mod_eq_of_lt hlt, Int.ofNat_eq_natCast]
        split
        · rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt hlt]
        · rw [Int.sub_emod_right, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt hlt]
      dsimp only at hexec
      unfold C3.execute C3.readMem at hexec
      dsimp only at hexec
      rw [ha0] at hexec
      cases hld : C3.load b (read b.cpu 10) 4 with
      | none => simp [hld] at hexec
      | some v =>
        unfold C3.load at hld
        cases hg : (guard (C3.mapped b (read b.cpu 10) 4 false = true) : Option Unit) with
        | none => simp [hg] at hld
        | some u0 =>
          have hmap := of_guard_some hg
          simp only [C3.mapped, Bool.and_eq_true, beq_iff_eq] at hmap
          exact hmod hmap.1
  simp only [boardStep, hcode, hnotUnal, Bool.false_eq_true, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_some]
  exact hstep

theorem boardStep_to_tsStepWith {u : Nat → Bool}
    (hu_spec : ∀ pc, u pc = true → pc = 0x4038ae74)
    {b b' : C3.Board}
    (h : boardStep TasmotaOff.fullCode noUnaligned b = some b') :
    tsStepWith u b = some b' := by
  have hcode : (TasmotaOff.fullCode b.cpu.pc).isSome = true := by
    simp only [boardStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨img, hc, _⟩ := h; simp [hc]
  have hnotSvc : ∀ p ∈ allServicePcs, b.cpu.pc ≠ p := by
    intro p hp heq
    have hnone := List.all_eq_true.mp allServicePcs_disjoint_fullCode p hp
    rw [heq] at hcode; rw [Option.isNone_iff_eq_none.mp hnone] at hcode; simp at hcode
  have hne : ∀ p ∈ allServicePcs, (b.cpu.pc == p) = false := fun p hp =>
    beq_false_of_ne (hnotSvc p hp)
  have hnotZero : zeroServicePcs.contains b.cpu.pc = false := by
    cases hz : zeroServicePcs.contains b.cpu.pc with
    | false => rfl
    | true => exact absurd rfl (hnotSvc b.cpu.pc (List.mem_append_right _ (List.elem_iff.mp hz)))
  unfold tsStepWith; dsimp only
  rw [hne 0x40000830 (by decide), hne 0x40000374 (by decide), hne 0x400003f0 (by decide),
      hne 0x40000408 (by decide), hne 0x40000378 (by decide), hne 0x40000354 (by decide),
      hne 0x40000448 (by decide), hne 0x4038aaa2 (by decide), hne 0x4200068a (by decide),
      hne 0x4201110e (by decide), hne 0x420ad076 (by decide), hnotZero]
  simpa using boardStep_noUnaligned_to hu_spec h

theorem boardRun_to_tsRunWith {u : Nat → Bool}
    (hu_spec : ∀ pc, u pc = true → pc = 0x4038ae74)
    {n : Nat} {b0 b1 : C3.Board}
    (h : boardRun TasmotaOff.fullCode noUnaligned n b0 = some b1) :
    tsRunWith u n b0 = some b1 := by
  induction n generalizing b0 with
  | zero => simp [boardRun] at h; subst h; rfl
  | succ n ih =>
    simp only [boardRun, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨bm, h1, h2⟩ := h
    simp [tsRunWith, boardStep_to_tsStepWith hu_spec h1, ih h2]

theorem tsStepWith_noUnaligned_to {u : Nat → Bool}
    (hu_spec : ∀ pc, u pc = true → pc = 0x4038ae74)
    {b b' : C3.Board}
    (h : tsStepWith noUnaligned b = some b') :
    tsStepWith u b = some b' := by
  unfold tsStepWith at h ⊢; dsimp only at h ⊢
  cases hc0 : (b.cpu.pc == 0x40000830) <;> simp only [hc0, ↓reduceIte, Bool.false_eq_true] at h ⊢
  · cases hc1 : (b.cpu.pc == 0x40000374) <;> simp only [hc1, ↓reduceIte, Bool.false_eq_true] at h ⊢
    · cases hc2 : (b.cpu.pc == 0x400003f0) <;> simp only [hc2, ↓reduceIte, Bool.false_eq_true] at h ⊢
      · cases hc3 : (b.cpu.pc == 0x40000408) <;> simp only [hc3, ↓reduceIte, Bool.false_eq_true] at h ⊢
        · cases hc4 : (b.cpu.pc == 0x40000378) <;> simp only [hc4, ↓reduceIte, Bool.false_eq_true] at h ⊢
          · cases hc5 : (b.cpu.pc == 0x40000354) <;> simp only [hc5, ↓reduceIte, Bool.false_eq_true] at h ⊢
            · cases hc6 : (b.cpu.pc == 0x40000448) <;> simp only [hc6, ↓reduceIte, Bool.false_eq_true] at h ⊢
              · cases hc7 : (b.cpu.pc == 0x4038aaa2) <;> simp only [hc7, ↓reduceIte, Bool.false_eq_true] at h ⊢
                · cases hc8 : (b.cpu.pc == 0x4200068a) <;> simp only [hc8, ↓reduceIte, Bool.false_eq_true] at h ⊢
                  · cases hc9 : (b.cpu.pc == 0x4201110e) <;> simp only [hc9, ↓reduceIte, Bool.false_eq_true] at h ⊢
                    · cases hc10 : (b.cpu.pc == 0x420ad076) <;> simp only [hc10, ↓reduceIte, Bool.false_eq_true] at h ⊢
                      · cases hc11 : zeroServicePcs.contains b.cpu.pc <;> simp only [hc11, ↓reduceIte, Bool.false_eq_true] at h ⊢
                        · exact boardStep_noUnaligned_to hu_spec h
                        · exact h
                      · exact h
                    · exact h
                  · exact h
                · exact h
              · exact h
            · exact h
          · exact h
        · exact h
      · exact h
    · exact h
  · exact h

theorem tsRunWith_noUnaligned_to {u : Nat → Bool}
    (hu_spec : ∀ pc, u pc = true → pc = 0x4038ae74)
    {n : Nat} {b0 b1 : C3.Board}
    (h : tsRunWith noUnaligned n b0 = some b1) :
    tsRunWith u n b0 = some b1 := by
  induction n generalizing b0 with
  | zero => simp [tsRunWith] at h; subst h; rfl
  | succ n ih =>
    simp only [tsRunWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨bm, h1, h2⟩ := h
    simp [tsRunWith, tsStepWith_noUnaligned_to hu_spec h1, ih h2]

private theorem c3store_preserves {b b' : C3.Board} {p n v : Nat}
    (h : C3.store b p n v = some b') :
    b'.regions = b.regions ∧ (∀ a, (C3.byteAt b a).isSome = true → (C3.byteAt b' a).isSome = true) := by
  unfold C3.store at h
  by_cases htx : (p == 0x60000000 && n == 4) = true
  · simp only [htx, ↓reduceIte, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun _ ha => ha⟩
  · have htxf : (p == 0x60000000 && n == 4) = false := Bool.eq_false_iff.mpr htx
    simp only [htxf, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    refine ⟨rfl, fun a ha => ?_⟩
    simp only [C3.byteAt, List.lookup_append] at ha ⊢
    cases ((List.range n).map fun i => (p + i, C3.tx (v / 256 ^ i))).lookup a with
    | some _ => rfl
    | none => simpa using ha

private theorem readMem_preserves {b b' : C3.Board} {w : Nat} {d a : Reg} {x : Int} {n : Nat} {f : Word → Word}
    (h : C3.readMem b w d a x n f = some b') :
    b'.regions = b.regions ∧ (∀ p, (C3.byteAt b p).isSome = true → (C3.byteAt b' p).isSome = true) := by
  unfold C3.readMem at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, rfl⟩ := h; exact ⟨rfl, fun _ ha => ha⟩

private theorem writeMem_preserves {b b' : C3.Board} {w : Nat} {a d : Reg} {x : Int} {n : Nat}
    (h : C3.writeMem b w a d x n = some b') :
    b'.regions = b.regions ∧ (∀ p, (C3.byteAt b p).isSome = true → (C3.byteAt b' p).isSome = true) := by
  unfold C3.writeMem at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨t, hst, rfl⟩ := h
  simpa [C3.byteAt] using c3store_preserves hst

private theorem boardStep_preserves {u : Nat → Bool} {b b' : C3.Board}
    (h : boardStep TasmotaOff.fullCode u b = some b') :
    b'.regions = b.regions ∧ (∀ a, (C3.byteAt b a).isSome = true → (C3.byteAt b' a).isSome = true) := by
  unfold boardStep at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨img, _, hbody⟩ := h
  split at hbody
  · simp only [Option.bind_eq_some_iff] at hbody
    obtain ⟨_, _, wi, _, hwr⟩ := hbody
    cases wi with
    | mk w ins =>
      cases ins <;> simp at hwr
      simp only [TasmotaOff.wordRead, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hwr
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hwr
      exact ⟨rfl, fun _ ha => ha⟩
  · simp only [C3.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hbody
    obtain ⟨_, _, _, _, wi, _, hex⟩ := hbody
    rcases wi with ⟨w, ins⟩
    cases ins <;> simp only [C3.execute] at hex
    all_goals first
      | exact readMem_preserves hex
      | exact writeMem_preserves hex
      | (simp only [Option.map_eq_some_iff] at hex; obtain ⟨_, _, rfl⟩ := hex; exact ⟨rfl, fun _ ha => ha⟩)

private theorem boardRun_preserves {u : Nat → Bool} {n : Nat} {b0 b1 : C3.Board}
    (h : boardRun TasmotaOff.fullCode u n b0 = some b1) :
    b1.regions = b0.regions ∧ (∀ a, (C3.byteAt b0 a).isSome = true → (C3.byteAt b1 a).isSome = true) := by
  induction n generalizing b0 with
  | zero => simp [boardRun] at h; subst h; exact ⟨rfl, fun _ ha => ha⟩
  | succ n ih =>
    simp only [boardRun, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨bm, h1, h2⟩ := h
    obtain ⟨hr1, hd1⟩ := boardStep_preserves h1
    obtain ⟨hr2, hd2⟩ := ih h2
    exact ⟨hr2.trans hr1, fun a ha => hd2 a (hd1 a ha)⟩

private theorem boardWriteList_preserves {xs : List (Nat × Nat)} {b0 b1 : C3.Board}
    (h : boardWriteList xs b0 = some b1) :
    b1.regions = b0.regions ∧ (∀ a, (C3.byteAt b0 a).isSome = true → (C3.byteAt b1 a).isSome = true) := by
  induction xs generalizing b0 with
  | nil => simp [boardWriteList] at h; subst h; exact ⟨rfl, fun _ ha => ha⟩
  | cons hd tl ih =>
    rcases hd with ⟨addr, val⟩
    simp only [boardWriteList, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨bm, hst, hrest⟩ := h
    obtain ⟨hr1, hd1⟩ := c3store_preserves hst
    obtain ⟨hr2, hd2⟩ := ih hrest
    exact ⟨hr2.trans hr1, fun a ha => hd2 a (hd1 a ha)⟩

/-- Symbolic counterpart of `tsStepWith`. -/
def symTsStepWith (unalignedOk : Nat → Bool) (st : SymState) : Option SymState := do
  let .lit pc := st.pc | none
  if pc == 0x40000830 then symLshrdi3 st
  else if pc == 0x40000374 then
    let .lit ra := st.rd 1 | none
    let .lit a0 := st.rd 10 | none
    let s ← symReadCStr st.mem (mask a0) 64
    return {st with pc := .lit (mask ra), regs := st.wr 10 (.lit s.length)}
  else if pc == 0x400003f0 then
    let .lit ra := st.rd 1 | none
    let .lit dst := st.rd 10 | none
    let .lit src := st.rd 11 | none
    let .lit sz := st.rd 12 | none
    let s ← symReadCStr st.mem (mask src) 64
    let take := if mask sz == 0 then [] else s.take (mask sz - 1) ++ [0]
    guard (dramRangeOk (mask dst) take.length)
    let upd := bytesLit (mask dst) take
    return {st with pc := .lit (mask ra), regs := st.wr 10 (.lit s.length),
                    mem := st.mem.putList upd, dirty := st.dirty.putList upd}
  else if pc == 0x40000408 then
    let .lit ra := st.rd 1 | none
    let .lit p := st.rd 10 | none
    let .lit ch := st.rd 11 | none
    let s ← symReadCStr st.mem (mask p) 64
    let c := mask ch % 256
    let lastIdx := (s.zipIdx.filter fun (v, _) => v == c).foldl (fun _ (_, i) => some i) none
    let res := match lastIdx with | some i => mask p + i | none => 0
    return {st with pc := .lit (mask ra), regs := st.wr 10 (.lit res)}
  else if pc == 0x40000378 then
    let .lit ra := st.rd 1 | none
    let .lit h := st.rd 10 | none
    let .lit n := st.rd 11 | none
    let hs ← symReadCStr st.mem (mask h) 64
    let ns ← symReadCStr st.mem (mask n) 64
    let found := (List.range (hs.length + 1)).find? fun i => (hs.drop i).take ns.length == ns
    let res := match found with | some i => mask h + i | none => 0
    return {st with pc := .lit (mask ra), regs := st.wr 10 (.lit res)}
  else if pc == 0x40000354 then
    let .lit ra := st.rd 1 | none
    let .lit dst := st.rd 10 | none
    let .lit val := st.rd 11 | none
    let .lit len := st.rd 12 | none
    let d := mask dst; let l := mask len
    guard (l ≤ 64 && dramRangeOk d l)
    let upd := (List.range l).map fun i => (d + i, SByte.lit (C3.tx (mask val)))
    return {st with pc := .lit (mask ra), regs := st.wr 10 (.lit d),
                    mem := st.mem.putList upd, dirty := st.dirty.putList upd}
  else if pc == 0x40000448 then
    let .lit ra := st.rd 1 | none
    let .lit v := st.rd 10 | none
    let .lit dst := st.rd 11 | none
    let .lit radix := st.rd 12 | none
    let d := mask dst; let mv := mask v
    guard (mask radix == 10 && mv < 10 && dramRangeOk d 2)
    let upd := bytesLit d [48 + mv, 0]
    return {st with pc := .lit (mask ra), regs := st.wr 10 (.lit d),
                    mem := st.mem.putList upd, dirty := st.dirty.putList upd}
  else if pc == 0x4038aaa2 then
    let .lit ra := st.rd 1 | none
    return {st with pc := .lit (mask ra), regs := st.wr 10 (.lit heapAddr)}
  else if pc == 0x4200068a then
    let .lit ra := st.rd 1 | none
    return {st with pc := .lit (mask ra), regs := st.wr 10 (.lit 0x3c1e79c0)}
  else if pc == 0x4201110e then
    let .lit ra := st.rd 1 | none
    let .lit buf := st.rd 10 | none
    let d := mask buf
    guard (dramRangeOk d 2)
    let upd := bytesLit d [88, 0]
    return {st with pc := .lit (mask ra), regs := st.wr 10 (.lit d),
                    mem := st.mem.putList upd, dirty := st.dirty.putList upd}
  else if pc == 0x420ad076 then
    let .lit ra := st.rd 1 | none
    let .lit dst := st.rd 10 | none
    let .lit src := st.rd 11 | none
    let d := mask dst
    let s ← symReadCStr st.mem (mask src) 64
    guard (s.length ≤ 11 && dramRangeOk d 16)
    let bytes := s ++ List.replicate (15 - s.length) 0 ++ [s.length]
    let upd := bytesLit d bytes
    return {st with pc := .lit (mask ra), regs := st.wr 10 (.lit d),
                    mem := st.mem.putList upd, dirty := st.dirty.putList upd}
  else if zeroServicePcs.contains pc then
    let .lit ra := st.rd 1 | none
    return {st with pc := .lit (mask ra), regs := st.wr 10 (.lit 0)}
  else
    symStep TasmotaOff.fullCode tsPerm unalignedOk st

abbrev symTsStep := symTsStepWith unalignedStrcmp

def symTsRunWith (u : Nat → Bool) : Nat → SymState → Option SymState
  | 0, st => some st
  | n + 1, st => do symTsRunWith u n (← symTsStepWith u st)

abbrev symTsRun := symTsRunWith unalignedStrcmp

private theorem readCStr_sound {env : Nat → Nat} {b0 b : C3.Board} {st : SymState}
    (hm : Matches env b0 b st) :
    ∀ (k p : Nat) (s : List Nat),
      symReadCStr st.mem p k = some s → boardReadCStr b p k = some s := by
  intro k
  induction k with
  | zero => intro p s h; simp [symReadCStr] at h
  | succ k ih =>
    intro p s h
    simp only [symReadCStr, Option.bind_eq_bind] at h
    cases hget : st.mem.get p with
    | none => rw [hget] at h; simp at h
    | some sb =>
      rw [hget] at h
      simp only [Option.bind_some] at h
      cases sb with
      | unk | sym _ _ => simp at h
      | lit by_ =>
        obtain ⟨byB, hba, hok⟩ := hm.mem p _ hget
        simp only [SByte.ok] at hok; subst hok
        simp only [boardReadCStr, hba, Option.bind_eq_bind, Option.bind_some]
        by_cases hz : (byB.val == 0) = true
        · simp only [hz, ↓reduceIte] at h ⊢; exact h
        · have hzf : (byB.val == 0) = false := Bool.eq_false_iff.mpr hz
          simp only [hzf, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h ⊢
          obtain ⟨rest, hrest, hseq⟩ := h
          exact ⟨rest, ih (p + 1) rest hrest, hseq⟩

private theorem writeList_sound {env : Nat → Nat} {b0 : C3.Board} (hperm : PermOk b0 tsPerm) :
    ∀ (xs : List (Nat × Nat)) (b : C3.Board) (st : SymState),
      Matches env b0 b st →
      (∀ p ∈ xs, 0x3fc80000 ≤ p.1 ∧ p.1 + 1 ≤ 0x3fce0000) →
      let upd := xs.map fun (a, v) => (a, SByte.lit (C3.tx v))
      ∃ b1, boardWriteList xs b = some b1 ∧
        b1.cpu = b.cpu ∧ b1.regions = b0.regions ∧ b1.io = b0.io ∧
        Matches env b0 b1 {st with mem := st.mem.putList upd, dirty := st.dirty.putList upd} := by
  intro xs
  induction xs with
  | nil =>
    intro b st hm _
    exact ⟨b, rfl, rfl, hm.regions, hm.io, hm⟩
  | cons hd tl ih =>
    intro b st hm hdom
    rcases hd with ⟨addr, val⟩
    have hhd := hdom (addr, val) (List.mem_cons_self ..)
    have htl : ∀ p ∈ tl, 0x3fc80000 ≤ p.1 ∧ p.1 + 1 ≤ 0x3fce0000 :=
      fun p hp => hdom p (List.mem_cons_of_mem _ hp)
    have hp1 : tsPerm addr 1 true = true := by
      simp only [tsPerm, Nat.mod_one]; simp; omega
    obtain ⟨_, hmap0⟩ := hperm _ _ _ hp1
    have hmapB : C3.mapped b addr 1 true = true := by
      simp only [C3.mapped, hm.regions] at hmap0 ⊢; exact hmap0
    let b' : C3.Board := {b with writes := [(addr, C3.tx val)] ++ b.writes}
    have hst1 : C3.store b addr 1 val = some b' := by
      have hr1 : List.range 1 = [0] := rfl
      simp [C3.store, hmapB, guard, hr1, b']
    let st' : SymState := {st with mem := st.mem.put addr (.lit (C3.tx val)),
                                   dirty := st.dirty.put addr (.lit (C3.tx val))}
    have hm' : Matches env b0 b' st' := by
      refine ⟨hm.halted, hm.trap, hm.pc, hm.regs, hm.regions, hm.io, ?_, ?_, hm.trace, ?_⟩
      · intro a sb hlu
        simp only [st', MemTree.get_put] at hlu
        by_cases ha : (a == addr) = true
        · simp only [ha, ↓reduceIte, Option.some.injEq] at hlu; subst hlu
          exact ⟨C3.tx val, by simp [b', C3.byteAt, List.lookup, ha], rfl⟩
        · have haf : (a == addr) = false := Bool.eq_false_iff.mpr ha
          simp only [haf, Bool.false_eq_true, ↓reduceIte] at hlu
          obtain ⟨by_, hba, hok⟩ := hm.mem a sb hlu
          exact ⟨by_, by simp only [b', C3.byteAt, List.lookup_append, List.lookup, haf] at hba ⊢; exact hba, hok⟩
      · intro a hnone
        simp only [st', MemTree.get_put] at hnone
        by_cases ha : (a == addr) = true
        · simp [ha] at hnone
        · have haf : (a == addr) = false := Bool.eq_false_iff.mpr ha
          simp only [haf, Bool.false_eq_true, ↓reduceIte] at hnone
          simpa [b', C3.byteAt, List.lookup_append, List.lookup, haf] using hm.frame a hnone
      · intro a sb hlu
        simp only [st', MemTree.get_put] at hlu ⊢
        by_cases ha : (a == addr) = true
        · simp only [ha, ↓reduceIte] at hlu ⊢; exact hlu
        · have haf : (a == addr) = false := Bool.eq_false_iff.mpr ha
          simp only [haf, Bool.false_eq_true, ↓reduceIte] at hlu ⊢
          exact hm.dirtyMem a sb hlu
    obtain ⟨b1, hwl, hcpu, hreg, hio, hm1⟩ := ih b' st' hm' htl
    exact ⟨b1, by simp [boardWriteList, hst1, hwl], hcpu, hreg, hio, hm1⟩

private theorem regRet_matches {env : Nat → Nat} {b0 b : C3.Board} {st : SymState}
    (hm : Matches env b0 b st) {ra ret : Nat} (hra : st.rd 1 = .lit ra) :
    Matches env b0 {b with cpu := {write b.cpu 10 ret with pc := read b.cpu 1}}
      {st with pc := .lit (mask ra), regs := st.wr 10 (.lit ret)} := by
  have hbra : read b.cpu 1 = mask ra := by have := hm.regs 1; rw [hra] at this; exact this
  refine ⟨by unfold Machine.RiscV.write; simp [hm.halted],
          by unfold Machine.RiscV.write; simp [hm.trap],
          by simp [SPC.ok, hbra], ?_, hm.regions, hm.io, hm.mem, hm.frame, hm.trace, hm.dirtyMem⟩
  intro r; unfold SymState.rd SymState.wr
  by_cases hr0 : r = 0
  · subst hr0; simp [SVal.ok, Machine.RiscV.read, mask]
  · simp only [hr0, ↓reduceIte]
    have h10ne0 : (10 : Reg) ≠ 0 := by decide
    simp only [h10ne0, ↓reduceIte, RegTree.get_set]
    by_cases hr10 : (10 : Reg) = r
    · subst hr10
      simp only [↓reduceIte, SVal.ok, Machine.RiscV.read, Machine.RiscV.write, h10ne0, mask, modulus,
        Nat.mod_mod]
    · have hne : r ≠ 10 := Ne.symm hr10
      simp only [hr10, ↓reduceIte]
      have := hm.regs r
      simpa [SymState.rd, hr0, Machine.RiscV.read, Machine.RiscV.write, hne] using this

private theorem zipIdx_dom {dst : Nat} {xs : List Nat} (hok : dramRangeOk dst xs.length = true) :
    ∀ p ∈ (xs.zipIdx.map fun (v, i) => (dst + i, v)), 0x3fc80000 ≤ p.1 ∧ p.1 + 1 ≤ 0x3fce0000 := by
  simp only [dramRangeOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  intro p hp
  simp only [List.mem_map] at hp
  obtain ⟨⟨v, i⟩, hmem, rfl⟩ := hp
  have hi : i < xs.length := by have := List.mem_zipIdx hmem; omega
  omega

private theorem bytesLit_eq_map (dst : Nat) (xs : List Nat) :
    bytesLit dst xs = (xs.zipIdx.map fun (v, i) => (dst + i, v)).map fun (a, v) => (a, SByte.lit (C3.tx v)) := by
  simp [bytesLit, List.map_map, Function.comp_def]

theorem symTsStepWith_sound {u : Nat → Bool} {env : Nat → Nat} {b0 b : C3.Board} {st st' : SymState}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hm : Matches env b0 b st) (hs : symTsStepWith u st = some st') :
    ∃ b', tsStepWith u b = some b' ∧ Matches env b0 b' st' := by
  unfold symTsStepWith at hs
  cases hpc : st.pc with
  | sym _ => simp [hpc] at hs
  | lit pc =>
    rw [hpc] at hs
    have hbpc : b.cpu.pc = pc := by have := hm.pc; rw [hpc] at this; exact this
    simp only [Option.bind_eq_bind] at hs
    by_cases h0 : (pc == 0x40000830) = true
    · simp only [h0, ↓reduceIte] at hs
      have hts : tsStepWith u b = lshrdi3Step b := by unfold tsStepWith; simp [hbpc, h0]
      rw [hts]
      have hpcEq : pc = 0x40000830 := eq_of_beq h0
      subst hpcEq
      unfold symLshrdi3 at hs
      rw [hpc] at hs
      simp only [beq_self_eq_true, Option.bind_eq_bind] at hs
      cases ha0 : st.rd 10 <;> simp [ha0] at hs
      cases ha1 : st.rd 11 <;> simp [ha1] at hs
      cases ha2 : st.rd 12 <;> simp [ha2] at hs
      cases hra : st.rd 1 <;> simp [hra] at hs
      rename_i v0 v1 v2 vra
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at hs
      obtain ⟨_, _, _, hg, rfl⟩ := hs
      obtain ⟨⟨hv0, hv1⟩, hv2⟩ := of_guard_some hg
      have hba0 : read b.cpu 10 = 0x3fffff := by have := hm.regs 10; rw [ha0] at this; rw [this, hv0]
      have hba1 : read b.cpu 11 = 0 := by have := hm.regs 11; rw [ha1] at this; rw [this, hv1]
      have hba2 : read b.cpu 12 = 5 := by have := hm.regs 12; rw [ha2] at this; rw [this, hv2]
      have hbra : read b.cpu 1 = mask vra := by have := hm.regs 1; rw [hra] at this; exact this
      refine ⟨{b with cpu := {write (write b.cpu 10 0x1ffff) 11 0 with pc := read b.cpu 1}}, ?_, ?_⟩
      · simp [lshrdi3Step, hm.halted, hm.trap, hbpc, hba0, hba1, hba2, guard]
      · refine ⟨by unfold Machine.RiscV.write; simp [hm.halted],
                by unfold Machine.RiscV.write; simp [hm.trap],
                by simp [SPC.ok, hbra], ?_, hm.regions, hm.io, hm.mem, hm.frame, hm.trace, hm.dirtyMem⟩
        intro r; unfold SymState.rd SymState.wr
        by_cases hr0 : r = 0
        · subst hr0; simp [SVal.ok, Machine.RiscV.read, mask]
        · simp only [hr0, ↓reduceIte]
          have h10ne0 : (10 : Reg) ≠ 0 := by decide
          have h11ne0 : (11 : Reg) ≠ 0 := by decide
          simp only [h10ne0, h11ne0, ↓reduceIte, RegTree.get_set]
          by_cases hr11 : (11 : Reg) = r
          · subst hr11; simp [SVal.ok, Machine.RiscV.read, Machine.RiscV.write, mask]
          · have hne11 : r ≠ 11 := Ne.symm hr11
            simp only [hr11, ↓reduceIte]
            by_cases hr10 : (10 : Reg) = r
            · subst hr10; simp [SVal.ok, Machine.RiscV.read, Machine.RiscV.write, hne11, mask]
            · have hne10 : r ≠ 10 := Ne.symm hr10
              simp only [hr10, ↓reduceIte]
              have := hm.regs r
              simpa [SymState.rd, hr0, Machine.RiscV.read, Machine.RiscV.write, hne11, hne10] using this
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hs
      by_cases h1 : (pc == 0x40000374) = true
      · simp only [h1, ↓reduceIte] at hs
        cases hra : st.rd 1 <;> simp [hra] at hs
        cases ha0 : st.rd 10 <;> simp [ha0] at hs
        rename_i vra va0
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at hs
        obtain ⟨s, hcs, rfl⟩ := hs
        have hba0 : read b.cpu 10 = mask va0 := by have := hm.regs 10; rw [ha0] at this; exact this
        have hbs := readCStr_sound hm 64 (mask va0) s hcs
        refine ⟨_, ?_, regRet_matches hm hra⟩
        unfold tsStepWith; simp [hbpc, h0, h1, hm.halted, hm.trap, guard, hba0, hbs]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hs
        by_cases h2 : (pc == 0x400003f0) = true
        · simp only [h2, ↓reduceIte] at hs
          cases hra : st.rd 1 <;> simp [hra] at hs
          cases hdst : st.rd 10 <;> simp [hdst] at hs
          cases hsrc : st.rd 11 <;> simp [hsrc] at hs
          cases hsz : st.rd 12 <;> simp [hsz] at hs
          rename_i vra vdst vsrc vsz
          simp only [Option.bind_eq_some_iff, Option.some.injEq] at hs
          obtain ⟨s, hcs, _, hg, rfl⟩ := hs
          have hdom := of_guard_some hg
          have hbdst : read b.cpu 10 = mask vdst := by have := hm.regs 10; rw [hdst] at this; exact this
          have hbsrc : read b.cpu 11 = mask vsrc := by have := hm.regs 11; rw [hsrc] at this; exact this
          have hbsz : read b.cpu 12 = mask vsz := by have := hm.regs 12; rw [hsz] at this; exact this
          have hbs := readCStr_sound hm 64 (mask vsrc) s hcs
          let take := if mask vsz = 0 then [] else s.take (mask vsz - 1) ++ [0]
          obtain ⟨b1, hwl, hcpu1, _, _, hm1⟩ := writeList_sound hperm
            (take.zipIdx.map fun (v, i) => (mask vdst + i, v)) b st hm (zipIdx_dom hdom)
          rw [← bytesLit_eq_map] at hm1
          have hm1' := regRet_matches hm1 (ret := s.length) (ra := vra) hra
          rw [hcpu1] at hm1'
          refine ⟨_, ?_, by simpa [SymState.wr, take] using hm1'⟩
          unfold tsStepWith; simp [hbpc, h0, h1, h2, hm.halted, hm.trap, guard, hbdst, hbsrc, hbsz, hbs, hdom, take, hwl, hcpu1]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hs
          by_cases h3 : (pc == 0x40000408) = true
          · simp only [h3, ↓reduceIte] at hs
            cases hra : st.rd 1 <;> simp [hra] at hs
            cases hp : st.rd 10 <;> simp [hp] at hs
            cases hch : st.rd 11 <;> simp [hch] at hs
            rename_i vra vp vch
            simp only [Option.bind_eq_some_iff, Option.some.injEq] at hs
            obtain ⟨s, hcs, rfl⟩ := hs
            have hbp : read b.cpu 10 = mask vp := by have := hm.regs 10; rw [hp] at this; exact this
            have hbch : read b.cpu 11 = mask vch := by have := hm.regs 11; rw [hch] at this; exact this
            have hbs := readCStr_sound hm 64 (mask vp) s hcs
            refine ⟨_, ?_, regRet_matches hm hra⟩
            unfold tsStepWith; simp [hbpc, h0, h1, h2, h3, hm.halted, hm.trap, guard, hbp, hbch, hbs]
          · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hs
            by_cases h4 : (pc == 0x40000378) = true
            · simp only [h4, ↓reduceIte] at hs
              cases hra : st.rd 1 <;> simp [hra] at hs
              cases hh : st.rd 10 <;> simp [hh] at hs
              cases hn : st.rd 11 <;> simp [hn] at hs
              rename_i vra vh vn
              simp only [Option.bind_eq_some_iff, Option.some.injEq] at hs
              obtain ⟨hstr, hcs1, nstr, hcs2, rfl⟩ := hs
              have hbh : read b.cpu 10 = mask vh := by have := hm.regs 10; rw [hh] at this; exact this
              have hbn : read b.cpu 11 = mask vn := by have := hm.regs 11; rw [hn] at this; exact this
              have hbs1 := readCStr_sound hm 64 (mask vh) hstr hcs1
              have hbs2 := readCStr_sound hm 64 (mask vn) nstr hcs2
              refine ⟨_, ?_, regRet_matches hm hra⟩
              unfold tsStepWith; simp [hbpc, h0, h1, h2, h3, h4, hm.halted, hm.trap, guard, hbh, hbn, hbs1, hbs2]
            · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hs
              by_cases h5 : (pc == 0x40000354) = true
              · simp only [h5, ↓reduceIte] at hs
                cases hra : st.rd 1 <;> simp [hra] at hs
                cases hdst : st.rd 10 <;> simp [hdst] at hs
                cases hval : st.rd 11 <;> simp [hval] at hs
                cases hlen : st.rd 12 <;> simp [hlen] at hs
                rename_i vra vdst vval vlen
                simp only [Option.bind_eq_some_iff, Option.some.injEq] at hs
                obtain ⟨_, hg, rfl⟩ := hs
                obtain ⟨hl64, hdom⟩ := of_guard_some hg
                have hbdst : read b.cpu 10 = mask vdst := by have := hm.regs 10; rw [hdst] at this; exact this
                have hbval : read b.cpu 11 = mask vval := by have := hm.regs 11; rw [hval] at this; exact this
                have hblen : read b.cpu 12 = mask vlen := by have := hm.regs 12; rw [hlen] at this; exact this
                have hxsDom : ∀ p ∈ ((List.range (mask vlen)).map fun i => (mask vdst + i, mask vval)),
                    0x3fc80000 ≤ p.1 ∧ p.1 + 1 ≤ 0x3fce0000 := by
                  simp only [dramRangeOk, Bool.and_eq_true, decide_eq_true_eq] at hdom
                  intro p hp; simp only [List.mem_map, List.mem_range] at hp
                  obtain ⟨i, hi, rfl⟩ := hp; omega
                obtain ⟨b1, hwl, hcpu1, _, _, hm1⟩ := writeList_sound hperm
                  ((List.range (mask vlen)).map fun i => (mask vdst + i, mask vval)) b st hm hxsDom
                have hmapEq : (((List.range (mask vlen)).map fun i => (mask vdst + i, mask vval)).map
                    fun (a, v) => (a, SByte.lit (C3.tx v))) =
                    ((List.range (mask vlen)).map fun i => (mask vdst + i, SByte.lit (C3.tx (mask vval)))) := by
                  simp [List.map_map, Function.comp_def]
                rw [hmapEq] at hm1
                have hm1' := regRet_matches hm1 (ret := mask vdst) (ra := vra) hra
                rw [hcpu1] at hm1'
                refine ⟨_, ?_, hm1'⟩
                unfold tsStepWith; simp [hbpc, h0, h1, h2, h3, h4, h5, hm.halted, hm.trap, guard, hbdst, hbval, hblen, hl64, hdom, hwl, hcpu1]
              · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hs
                by_cases h6 : (pc == 0x40000448) = true
                · simp only [h6, ↓reduceIte] at hs
                  cases hra : st.rd 1 <;> simp [hra] at hs
                  cases hv : st.rd 10 <;> simp [hv] at hs
                  cases hdst : st.rd 11 <;> simp [hdst] at hs
                  cases hrad : st.rd 12 <;> simp [hrad] at hs
                  rename_i vra vv vdst vrad
                  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hs
                  obtain ⟨_, hg, rfl⟩ := hs
                  obtain ⟨⟨hrad10, hv10⟩, hdom⟩ := of_guard_some hg
                  have hbv : read b.cpu 10 = mask vv := by have := hm.regs 10; rw [hv] at this; exact this
                  have hbdst : read b.cpu 11 = mask vdst := by have := hm.regs 11; rw [hdst] at this; exact this
                  have hbrad : read b.cpu 12 = mask vrad := by have := hm.regs 12; rw [hrad] at this; exact this
                  have hxsDom : ∀ p ∈ [(mask vdst, 48 + mask vv), (mask vdst + 1, 0)],
                      0x3fc80000 ≤ p.1 ∧ p.1 + 1 ≤ 0x3fce0000 := by
                    simp only [dramRangeOk, Bool.and_eq_true, decide_eq_true_eq] at hdom
                    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                    rcases hp with rfl | rfl <;> omega
                  obtain ⟨b1, hwl, hcpu1, _, _, hm1⟩ := writeList_sound hperm
                    [(mask vdst, 48 + mask vv), (mask vdst + 1, 0)] b st hm hxsDom
                  have hupdEq : ([(mask vdst, 48 + mask vv), (mask vdst + 1, 0)].map
                      fun (a, v) => (a, SByte.lit (C3.tx v))) = bytesLit (mask vdst) [48 + mask vv, 0] := by
                    simp [bytesLit, List.zipIdx]
                  rw [hupdEq] at hm1
                  have hm1' := regRet_matches hm1 (ret := mask vdst) (ra := vra) hra
                  rw [hcpu1] at hm1'
                  refine ⟨_, ?_, hm1'⟩
                  unfold tsStepWith; simp [hbpc, h0, h1, h2, h3, h4, h5, h6, hm.halted, hm.trap, guard, hbv, hbdst, hbrad, hrad10, hv10, hdom, hwl, hcpu1]
                · simp only [h6, Bool.false_eq_true, ↓reduceIte] at hs
                  by_cases h7 : (pc == 0x4038aaa2) = true
                  · simp only [h7, ↓reduceIte] at hs
                    cases hra : st.rd 1 <;> simp [hra] at hs
                    subst hs
                    refine ⟨_, ?_, regRet_matches hm hra⟩
                    unfold tsStepWith; simp [hbpc, h0, h1, h2, h3, h4, h5, h6, h7, hm.halted, hm.trap, guard]
                  · simp only [h7, Bool.false_eq_true, ↓reduceIte] at hs
                    by_cases h8 : (pc == 0x4200068a) = true
                    · simp only [h8, ↓reduceIte] at hs
                      cases hra : st.rd 1 <;> simp [hra] at hs
                      subst hs
                      refine ⟨_, ?_, regRet_matches hm hra⟩
                      unfold tsStepWith; simp [hbpc, h0, h1, h2, h3, h4, h5, h6, h7, h8, hm.halted, hm.trap, guard]
                    · simp only [h8, Bool.false_eq_true, ↓reduceIte] at hs
                      by_cases h9 : (pc == 0x4201110e) = true
                      · simp only [h9, ↓reduceIte] at hs
                        cases hra : st.rd 1 <;> simp [hra] at hs
                        cases hbuf : st.rd 10 <;> simp [hbuf] at hs
                        rename_i vra vbuf
                        simp only [Option.bind_eq_some_iff, Option.some.injEq] at hs
                        obtain ⟨_, hg, rfl⟩ := hs
                        have hdom := of_guard_some hg
                        have hbbuf : read b.cpu 10 = mask vbuf := by have := hm.regs 10; rw [hbuf] at this; exact this
                        have hxsDom : ∀ p ∈ [(mask vbuf, 88), (mask vbuf + 1, 0)],
                            0x3fc80000 ≤ p.1 ∧ p.1 + 1 ≤ 0x3fce0000 := by
                          simp only [dramRangeOk, Bool.and_eq_true, decide_eq_true_eq] at hdom
                          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                          rcases hp with rfl | rfl <;> omega
                        obtain ⟨b1, hwl, hcpu1, _, _, hm1⟩ := writeList_sound hperm
                          [(mask vbuf, 88), (mask vbuf + 1, 0)] b st hm hxsDom
                        have hupdEq : ([(mask vbuf, 88), (mask vbuf + 1, 0)].map
                            fun (a, v) => (a, SByte.lit (C3.tx v))) = bytesLit (mask vbuf) [88, 0] := by
                          simp [bytesLit, List.zipIdx]
                        rw [hupdEq] at hm1
                        have hm1' := regRet_matches hm1 (ret := mask vbuf) (ra := vra) hra
                        rw [hcpu1] at hm1'
                        refine ⟨_, ?_, hm1'⟩
                        unfold tsStepWith; simp [hbpc, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hm.halted, hm.trap, guard, hbbuf, hdom, hwl, hcpu1]
                      · simp only [h9, Bool.false_eq_true, ↓reduceIte] at hs
                        by_cases h10 : (pc == 0x420ad076) = true
                        · simp only [h10, ↓reduceIte] at hs
                          cases hra : st.rd 1 <;> simp [hra] at hs
                          cases hdst : st.rd 10 <;> simp [hdst] at hs
                          cases hsrc : st.rd 11 <;> simp [hsrc] at hs
                          rename_i vra vdst vsrc
                          simp only [Option.bind_eq_some_iff, Option.some.injEq] at hs
                          obtain ⟨s, hcs, _, hg, rfl⟩ := hs
                          obtain ⟨hl11, hdom⟩ := of_guard_some hg
                          have hbdst : read b.cpu 10 = mask vdst := by have := hm.regs 10; rw [hdst] at this; exact this
                          have hbsrc : read b.cpu 11 = mask vsrc := by have := hm.regs 11; rw [hsrc] at this; exact this
                          have hbs := readCStr_sound hm 64 (mask vsrc) s hcs
                          let bytes := s ++ List.replicate (15 - s.length) 0 ++ [s.length]
                          have hlen16 : bytes.length = 16 := by
                            simp only [bytes, List.length_append, List.length_replicate, List.length_singleton]
                            omega
                          have hdom' : dramRangeOk (mask vdst) bytes.length = true := by rw [hlen16]; exact hdom
                          obtain ⟨b1, hwl, hcpu1, _, _, hm1⟩ := writeList_sound hperm
                            (bytes.zipIdx.map fun (v, i) => (mask vdst + i, v)) b st hm (zipIdx_dom hdom')
                          rw [← bytesLit_eq_map] at hm1
                          have hm1' := regRet_matches hm1 (ret := mask vdst) (ra := vra) hra
                          rw [hcpu1] at hm1'
                          refine ⟨_, ?_, by simpa [SymState.wr, bytes, List.append_assoc] using hm1'⟩
                          simp only [bytes, List.append_assoc] at hwl
                          unfold tsStepWith; simp [hbpc, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm.halted, hm.trap, guard, hbdst, hbsrc, hbs, hl11, hdom, hwl, hcpu1]
                        · simp only [h10, Bool.false_eq_true, ↓reduceIte] at hs
                          by_cases h11 : zeroServicePcs.contains pc = true
                          · simp only [h11, ↓reduceIte] at hs
                            cases hra : st.rd 1 <;> simp [hra] at hs
                            subst hs
                            refine ⟨_, ?_, regRet_matches hm hra⟩
                            unfold tsStepWith
                            simp only [hbpc, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
                              Bool.false_eq_true, ↓reduceIte, hm.halted, hm.trap, Bool.not_false,
                              Option.isNone_none, Bool.and_self, guard, Option.bind_eq_bind,
                              Option.bind_some, Option.pure_def]
                          · simp only [h11, Bool.false_eq_true, ↓reduceIte] at hs
                            obtain ⟨b', hstep, hm'⟩ := symStep_sound hperm heven hm hs
                            refine ⟨b', ?_, hm'⟩
                            unfold tsStepWith
                            simp only [hbpc, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
                              Bool.false_eq_true, ↓reduceIte, hstep]

theorem symTsRunWith_sound {u : Nat → Bool} {env : Nat → Nat} {b0 b : C3.Board} {st st' : SymState} {n : Nat}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hm : Matches env b0 b st) (hs : symTsRunWith u n st = some st') :
    ∃ b', tsRunWith u n b = some b' ∧ Matches env b0 b' st' := by
  induction n generalizing b st with
  | zero => simp [symTsRunWith] at hs; subst hs; exact ⟨b, rfl, hm⟩
  | succ n ih =>
    simp only [symTsRunWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨mid, h1, h2⟩ := hs
    obtain ⟨bm, hbm, hmm⟩ := symTsStepWith_sound hperm heven hm h1
    obtain ⟨bf, hbf, hmf⟩ := ih hmm h2
    exact ⟨bf, by simp [tsRunWith, hbm, hbf], hmf⟩

-- =========================================================================
-- 2. Stage A: Complete Compiled CmndPower OFF with ZERO Driver/Sensor/GPIO Stubs
-- =========================================================================

/-- All five non-always-on `Settings->poweronstate` policies (`0, 1, 2, 3, 5`).
Policy `4` (`POWER_ALL_ALWAYS_ON`) is proved separately in `cmndPower_alwaysOn_override`. -/
inductive NormalPos where
  | pos0 | pos1 | pos2 | pos3 | pos5
  deriving DecidableEq, Repr

def NormalPos.val : NormalPos → Nat
  | .pos0 => 0 | .pos1 => 1 | .pos2 => 2 | .pos3 => 3 | .pos5 => 5

/-- Callee-saved register file for 0-argument functions (`CmndPower(void)`). -/
def initCalleeRegs0 (sp0 : Nat) : RegTree SVal :=
  RegTree.ofFn fun r =>
    match r.val with
    | 0 => .lit 0 | 1 => .sym 1 | 2 => .lit sp0 | 3 => .lit gpVal
    | 8 => .sym 8 | 9 => .sym 9
    | 18 => .sym 18 | 19 => .sym 19 | 20 => .sym 20 | 21 => .sym 21
    | 22 => .sym 22 | 23 => .sym 23 | 24 => .sym 24 | 25 => .sym 25
    | 26 => .sym 26 | 27 => .sym 27
    | _ => .unk

def cmndBaseMem (index0 wasOn inverted : Bool) (pos powerlock : Nat) : List (Nat × SByte) :=
  unkRegion (spCall - 400) (spCmd index0 - (spCall - 400)) ++
  athomGpioPinBytes ++
  wordLit perimanPin5Type 1 ++ wordLit perimanPin5Bus busHandle ++
  wordLit gpioContextPtr gpioHalDevPtr ++ wordLit gpioHalDevPtr gpioRegBase ++
  halfLit 0x3fc8fa36 7 ++ wordLit 0x3fc8fa38 (if index0 then 0 else 1) ++ wordLit 0x3fc8fa40 0 ++
  wordLit 0x3fc9ba48 settings ++ wordLit 0x3fc9b9c8 0x20 ++
  wordLit 0x3fc9b9e8 0 ++ wordLit 0x3fc9ba54 0 ++
  wordLit (globalBase + 8) 0 ++ wordLit (globalBase + 0x8c) 0 ++ wordLit (globalBase + 0xa8) 0 ++
  wordLit (globalBase + 0xb4) (if wasOn then 1 else 0) ++
  wordLit (globalBase + 0xbc) (if inverted then 1 else 0) ++
  wordLit (globalBase + 0xc0) 0 ++ wordLit (globalBase + 0xd0) 0 ++
  byteLit (globalBase + 0x1a6) 0 ++ byteLit (globalBase + 0x1b1) 1 ++ wordLit (globalBase + 0x1b9) 0 ++
  wordLit (settings + 0x10) 0 ++ wordLit (settings + 0x2f8) 0 ++
  wordLit (settings + 0x2fc) 0 ++ wordLit (settings + 0x398) pos ++ wordLit (settings + 0x3a0) 0 ++
  halfLit (settings + 0x57c) 0 ++
  wordLit (settings + 0xef8) 0 ++ wordLit (settings + 0xf9c) powerlock ++
  wordLit 0x3c1e79c0 0 ++ wordLit 0x3c1ffdb0 0x3f

def cmndInit (index0 wasOn inverted : Bool) (pos powerlock : Nat) : SymState :=
  { pc := .lit 0x420016ba
    regs := initCalleeRegs0 (spCmd index0)
    mem := MemTree.ofList (cmndBaseMem index0 wasOn inverted pos powerlock)
    dirty := .empty }

def afterCallback (st : SymState) (retPc : Nat) : SymState :=
  { pc := .lit retPc
    regs := RegTree.ofFn fun r =>
      match r.val with
      | 0 => .lit 0
      | 2 => .lit spCall | 3 => st.rd 3
      | 8 => st.rd 8 | 9 => st.rd 9
      | 10 => .lit 0
      | 18 => st.rd 18 | 19 => st.rd 19 | 20 => st.rd 20 | 21 => st.rd 21
      | 22 => st.rd 22 | 23 => st.rd 23 | 24 => st.rd 24 | 25 => st.rd 25
      | 26 => st.rd 26 | 27 => st.rd 27
      | _ => .unk
    mem := st.mem.putList (unkRegion (spCall - 400) 400)
    dirty := .empty }

def spLitEq (v : SVal) (expected : Nat) : Bool :=
  match v with
  | .lit x => mask x == mask expected
  | _ => false

private theorem spLitEq_ok {env : Nat → Nat} {b0 b : C3.Board} {st : SymState} {r : Reg} {expected : Nat}
    (hm : Matches env b0 b st) (h : spLitEq (st.rd r) expected = true) :
    read b.cpu r = mask expected := by
  have hr := hm.regs r
  cases hval : st.rd r with
  | unk | sym _ => simp [spLitEq, hval] at h
  | lit x =>
    rw [hval] at hr h; simp only [spLitEq, beq_iff_eq] at h
    simpa [SVal.ok, h] using hr

def atCallback (target retPc ev : Nat) (st : SymState) : Bool :=
  st.pc == .lit target &&
  st.rd 1 == .lit retPc &&
  spLitEq (st.rd 2) spCall &&
  st.rd 3 == .lit gpVal &&
  st.rd 10 == .lit ev

def cmndPhase1DirtyOk (index0 : Bool) (a : Nat) : Bool :=
  (spCall - 32 ≤ a && a < spCmd index0) ||
  (0x3fc8fa38 ≤ a && a < 0x3fc8fa3c) ||
  (globalBase + 8 ≤ a && a < globalBase + 12) ||
  (globalBase + 0xb4 ≤ a && a < globalBase + 0xb8) ||
  (globalBase + 0xc4 ≤ a && a < globalBase + 0xc8) ||
  (a == globalBase + 0x1a6) ||
  (a == globalBase + 0x1b9)

def cmndDirtyOk (index0 : Bool) (targetReg a : Nat) : Bool :=
  (spCall - 400 ≤ a && a < spCmd index0) ||
  (targetReg ≤ a && a < targetReg + 4) ||
  (globalBase ≤ a && a < globalBase + 0x1c0) ||
  (0x3fc8fa34 ≤ a && a < 0x3fc8fa50)

def cmndCompleteDirtyOk (index0 energyOn : Bool) (targetReg a : Nat) : Bool :=
  cmndDirtyOk index0 targetReg a ||
  xdrv27DirtyOk spDrv energyOn a ||
  (spCall - 400 ≤ a && a < spCall)

def cmndThreePhaseCheck (p1 p5 : Nat) (index0 : Bool) (targetReg expPwr : Nat)
    (init : SymState) : Bool :=
  match symTsRunWith noUnaligned p1 init with
  | none => false
  | some st1 =>
    decide (st1.gpio = some []) && atCallback 0x4200df72 0x4200e82c 27 st1 &&
    st1.mem.all (fun a _ =>
      !(spDrv - 400 ≤ a && a < spCall - 400) &&
      !(systemEventsAddr ≤ a && a < systemEventsAddr + 4) && a != energySteadyCounterAddr) &&
    st1.dirty.all (fun a _ => cmndPhase1DirtyOk index0 a) &&
    match symTsRunWith noUnaligned 4 (afterCallback st1 0x4200e82c) with
    | none => false
    | some st3 =>
      decide (st3.gpio = some []) && atCallback 0x4207ae66 0x4200e83c 207 st3 &&
      st3.dirty.all (fun a _ => 0x3fc8fa34 ≤ a && a < 0x3fc8fa50) &&
      match symTsRunWith noUnaligned p5 (afterCallback st3 0x4200e83c) with
      | none => false
      | some st5 =>
        decide (st5.gpio = some [.store targetReg 4 0x20]) && st5.pc == .sym 1 &&
        spLitEq (st5.rd 2) (spCmd index0) &&
        st5.rd 3 == .lit gpVal &&
        st5.rd 8 == .sym 8 && st5.rd 9 == .sym 9 &&
        st5.rd 18 == .sym 18 && st5.rd 19 == .sym 19 &&
        st5.rd 20 == .sym 20 && st5.rd 21 == .sym 21 &&
        st5.rd 22 == .sym 22 && st5.rd 23 == .sym 23 &&
        st5.rd 24 == .sym 24 && st5.rd 25 == .sym 25 &&
        st5.rd 26 == .sym 26 && st5.rd 27 == .sym 27 &&
        st5.mem.get targetReg == some (.lit (C3.tx 0x20)) &&
        st5.mem.get (targetReg + 1) == some (.lit (C3.tx 0)) &&
        st5.mem.get (targetReg + 2) == some (.lit (C3.tx 0)) &&
        st5.mem.get (targetReg + 3) == some (.lit (C3.tx 0)) &&
        st5.mem.get (globalBase + 0xb4) == some (.lit (C3.tx expPwr)) &&
        st5.mem.get (globalBase + 0xb5) == some (.lit (C3.tx 0)) &&
        st5.mem.get (globalBase + 0xb6) == some (.lit (C3.tx 0)) &&
        st5.mem.get (globalBase + 0xb7) == some (.lit (C3.tx 0)) &&
        st5.dirty.all fun a _ => cmndDirtyOk index0 targetReg a

private theorem phase1_disjoint_xdrv (index0 energyOn : Bool) :
    (MemTree.ofList (xdrvMem spDrv energyOn)).all (fun a v =>
      (v == .unk) || !cmndPhase1DirtyOk index0 a) = true := by
  apply MemTree.all_ofList
  cases index0 <;> cases energyOn <;> decide +kernel

private theorem phase1_disjoint_xsns (index0 energyOn : Bool) :
    (MemTree.ofList (xsnsMem spDrv energyOn)).all (fun a v =>
      (v == .unk) || !cmndPhase1DirtyOk index0 a) = true := by
  apply MemTree.all_ofList
  cases index0 <;> cases energyOn <;> decide +kernel

private theorem phase1_disjoint_xdrv207 (index0 energyOn : Bool) :
    (MemTree.ofList (xdrvMem spCall energyOn)).all (fun a v =>
      (v == .unk) ||
      (!cmndPhase1DirtyOk index0 a && !xdrv27DirtyOk spDrv energyOn a &&
       !(0x3fc8fa34 ≤ a && a < 0x3fc8fa50))) = true := by
  apply MemTree.all_ofList
  cases index0 <;> cases energyOn <;> decide +kernel

private theorem phase1_subset_cmndDirty (index0 : Bool) (targetReg a : Nat)
    (h : cmndDirtyOk index0 targetReg a = false) : cmndPhase1DirtyOk index0 a = false := by
  simp only [cmndDirtyOk, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  simp only [cmndPhase1DirtyOk, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne]
  simp only [spCall, spCmd, globalBase] at h ⊢
  cases index0 <;> omega

private theorem unkRegion_lookup (base n a : Nat) :
    ((unkRegion base n).reverse.lookup a).isSome = true ↔ (base ≤ a ∧ a < base + n) := by
  unfold unkRegion
  have hmem : ∀ (xs : List (Nat × SByte)), (xs.lookup a).isSome = true ↔ ∃ v, (a, v) ∈ xs := by
    intro xs; induction xs with
    | nil => simp [List.lookup]
    | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      simp only [List.lookup, List.mem_cons, Prod.mk.injEq]
      by_cases h : (a == k) = true
      · have := eq_of_beq h; subst this; simp
      · have hne : a ≠ k := fun heq => h (by simp [heq])
        simp [h, hne, ih]
  rw [hmem]
  constructor
  · rintro ⟨v, hv⟩
    rw [List.mem_reverse, List.mem_map] at hv
    obtain ⟨i, hi, heq⟩ := hv; rw [List.mem_range] at hi
    obtain ⟨rfl, _⟩ := Prod.mk.inj heq; omega
  · intro h
    refine ⟨.unk, List.mem_reverse.mpr (List.mem_map.mpr ⟨a - base, List.mem_range.mpr (by omega), ?_⟩)⟩
    exact Prod.ext (by omega) rfl

private theorem unkRegion_val (base n a : Nat) (sb : SByte)
    (h : (unkRegion base n).reverse.lookup a = some sb) : sb = .unk := by
  have hm : (a, sb) ∈ (unkRegion base n).reverse := by
    have : ∀ (xs : List (Nat × SByte)), xs.lookup a = some sb → (a, sb) ∈ xs := by
      intro xs; induction xs with
      | nil => simp [List.lookup]
      | cons hd tl ih =>
        rcases hd with ⟨k, v⟩; simp only [List.lookup]
        by_cases h : (a == k) = true
        · have := eq_of_beq h; subst this; simp only [h, Option.some.injEq]
          rintro rfl; exact List.mem_cons_self ..
        · have hf := Bool.eq_false_iff.mpr h; simp only [hf]
          intro htl; exact List.mem_cons_of_mem _ (ih htl)
    exact this _ h
  rw [List.mem_reverse] at hm
  simp only [unkRegion, List.mem_map] at hm
  obtain ⟨_, _, heq⟩ := hm
  exact (Prod.mk.inj heq).2.symm

private def isCalleeReg (r : Reg) : Bool :=
  ([8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List Reg).contains r

private theorem isCalleeReg_mem {r : Reg} (h : isCalleeReg r = true) :
    r ∈ ([8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List Reg) :=
  List.elem_iff.mp h

private theorem isCalleeReg_ne1 {r : Reg} (h : isCalleeReg r = true) : r.val ≠ 1 := by
  have hm := isCalleeReg_mem h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem initCalleeRegs0_callee (sp0 : Nat) {r : Reg} (h : isCalleeReg r = true) :
    (initCalleeRegs0 sp0).get r = .sym r.val := by
  have hm := isCalleeReg_mem h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem initCalleeRegs1_callee (sp0 a0 : Nat) {r : Reg} (h : isCalleeReg r = true) :
    (initCalleeRegs1 sp0 a0).get r = .sym r.val := by
  have hm := isCalleeReg_mem h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem afterCallback_callee (st : SymState) (retPc : Nat) {r : Reg} (h : isCalleeReg r = true) :
    (afterCallback st retPc).rd r = st.rd r := by
  have hm := isCalleeReg_mem h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem initCalleeRegs1_nonCallee (sp0 a0 : Nat) {r : Reg}
    (h0 : r ≠ 0) (h1 : r ≠ 1) (h2 : r ≠ 2) (h3 : r ≠ 3) (h10 : r ≠ 10)
    (hc : isCalleeReg r = false) :
    (initCalleeRegs1 sp0 a0).get r = .unk := by
  rcases r with ⟨rv, hrv⟩
  simp only [initCalleeRegs1, RegTree.get_ofFn]
  split
  all_goals first | rfl | exact absurd rfl h0 | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h10 | (exfalso; simp [isCalleeReg] at hc)

private theorem initCalleeRegs0_nonCallee (sp0 : Nat) {r : Reg}
    (h0 : r ≠ 0) (h1 : r ≠ 1) (h2 : r ≠ 2) (h3 : r ≠ 3)
    (hc : isCalleeReg r = false) :
    (initCalleeRegs0 sp0).get r = .unk := by
  rcases r with ⟨rv, hrv⟩
  simp only [initCalleeRegs0, RegTree.get_ofFn]
  split
  all_goals first | rfl | exact absurd rfl h0 | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | (exfalso; simp [isCalleeReg] at hc)

private theorem afterCallback_nonCallee (st : SymState) (retPc : Nat) {r : Reg}
    (h0 : r ≠ 0) (h2 : r ≠ 2) (h3 : r ≠ 3) (h10 : r ≠ 10)
    (hc : isCalleeReg r = false) :
    (afterCallback st retPc).rd r = .unk := by
  rcases r with ⟨rv, hrv⟩
  simp only [SymState.rd, h0, ↓reduceIte, afterCallback, RegTree.get_ofFn]
  split
  all_goals first | rfl | exact absurd rfl h0 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h10 | (exfalso; simp [isCalleeReg] at hc)

/-- Reusable soundness theorem splicing ANY kernel-checked 3-phase `CmndPower` execution with
the REAL compiled `xdrvXsnsCall27_compiled` (all 41 `Xdrv` + all 48 enabled `Xsns`) AND
`xdrvCall207_compiled` (all 41 `Xdrv`) into ONE unbroken `tsRunWith u` on any `C3.Board` satisfying the entry assumptions. -/
theorem cmnd_of_threePhase {u : Nat → Bool}
    (hu_spec : ∀ pc, u pc = true → pc = 0x4038ae74)
    {p1 p5 : Nat} {index0 energyOn : Bool} {targetReg expPwr : Nat} {init : SymState}
    (htgt : targetReg = gpioW1TC ∨ targetReg = gpioW1TS)
    (hexp : expPwr < 256)
    (hcheck : cmndThreePhaseCheck p1 p5 index0 targetReg expPwr init = true)
    {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hinit : Matches env b0 b0 init)
    (hstack : ∀ a, spDrv - 400 ≤ a → a < spCall → ∃ by_, C3.byteAt b0 a = some by_)
    (hxdrv27 : ∀ a sb, (MemTree.ofList (xdrvMem spDrv energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_)
    (hxsns27 : ∀ a sb, (MemTree.ofList (xsnsMem spDrv energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_)
    (hxdrv207 : ∀ a sb, (MemTree.ofList (xdrvMem spCall energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_) :
    let otherReg := if targetReg == gpioW1TS then gpioW1TC else gpioW1TS
    let totalSteps := p1 + xdrvXsns27Steps energyOn + 4 + xdrv207Steps energyOn + p5
    ∃ b5, tsRunWith u totalSteps b0 = some b5 ∧
      b5.cpu.halted = false ∧ b5.cpu.trap = none ∧
      b5.cpu.pc = mask (env 1) ∧
      read b5.cpu 2 = mask (spCmd index0) ∧
      read b5.cpu 3 = mask gpVal ∧
      (∀ r ∈ ([8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List Reg),
        read b5.cpu r = mask (env r.val)) ∧
      gpioTrace b5 = gpioTrace b0 ++ [.store targetReg 4 0x20] ∧
      C3.load b5 targetReg 4 = some 0x20 ∧
      C3.load b5 (globalBase + 0xb4) 4 = some expPwr ∧
      (∀ i < 4, C3.byteAt b5 (otherReg + i) = C3.byteAt b0 (otherReg + i)) ∧
      (∀ a, cmndCompleteDirtyOk index0 energyOn targetReg a = false →
        C3.byteAt b5 a = C3.byteAt b0 a) := by
  dsimp only
  unfold cmndThreePhaseCheck at hcheck
  cases hrun1 : symTsRunWith noUnaligned p1 init with
  | none => rw [hrun1] at hcheck; simp at hcheck
  | some st1 =>
    rw [hrun1] at hcheck
    simp only [Bool.and_eq_true] at hcheck
    obtain ⟨⟨⟨⟨hgpio1, hat1⟩, hst1NoDrv⟩, hdirty1⟩, hrest1⟩ := hcheck
    cases hrun3 : symTsRunWith noUnaligned 4 (afterCallback st1 0x4200e82c) with
    | none => rw [hrun3] at hrest1; simp at hrest1
    | some st3 =>
      rw [hrun3] at hrest1
      simp only [Bool.and_eq_true] at hrest1
      obtain ⟨⟨⟨hgpio3, hat3⟩, hdirty3⟩, hrest3⟩ := hrest1
      cases hrun5 : symTsRunWith noUnaligned p5 (afterCallback st3 0x4200e83c) with
      | none => rw [hrun5] at hrest3; simp at hrest3
      | some st5 =>
        rw [hrun5] at hrest3
        -- 1. Phase 1 (`CmndPower` -> `XdrvXsnsCall(27)`)
        obtain ⟨b1, hts1_0, hm1⟩ := symTsRunWith_sound hperm heven hinit hrun1
        have hts1 : tsRunWith u p1 b0 = some b1 := tsRunWith_noUnaligned_to hu_spec hts1_0
        have hdef1 : ∀ a, (C3.byteAt b0 a).isSome = true → (C3.byteAt b1 a).isSome = true := by
          intro a ha
          cases hlu : st1.dirty.get a with
          | some sb => obtain ⟨_, hby, _⟩ := hm1.mem a sb (hm1.dirtyMem a sb hlu); simp [hby]
          | none => rw [hm1.frame a hlu]; exact ha
        have hframe1 : ∀ a, cmndPhase1DirtyOk index0 a = false →
            C3.byteAt b1 a = C3.byteAt b0 a := by
          intro a hna; apply hm1.frame
          cases hlu : st1.dirty.get a with
          | none => rfl
          | some sb => have := MemTree.all_get hdirty1 hlu; rw [hna] at this; contradiction
        have hperm1 : PermOk b1 tsPerm := by
          intro p n w hp; obtain ⟨hne, hm_⟩ := hperm p n w hp
          exact ⟨hne, by simp only [C3.mapped, hm1.regions]; exact hm_⟩
        simp only [atCallback, Bool.and_eq_true, beq_iff_eq] at hat1
        obtain ⟨⟨⟨⟨hpc1, hra1⟩, hsp1⟩, hgp1⟩, ha0_1⟩ := hat1
        have hstackB1 : ∀ a, spDrv - 400 ≤ a → a < spCall → ∃ by_, C3.byteAt b1 a = some by_ := by
          intro a hlo hhi
          obtain ⟨by0, hby0⟩ := hstack a hlo hhi
          have his := hdef1 a (by simp [hby0])
          cases hba : C3.byteAt b1 a with
          | none => simp [hba] at his
          | some by1 => exact ⟨by1, rfl⟩
        -- 2. Phase 2: COMPILED `XdrvXsnsCall(27)` (all 41 `Xdrv` + all 48 enabled `Xsns`)
        let envD : Nat → Nat := fun id => if id == 1 then 0x4200e82c else read b1.cpu ⟨id % 32, Nat.mod_lt _ (by decide)⟩
        have hevenD : SymEven envD := by simp [SymEven, envD, mask, modulus]
        have hregsD : ∀ r : Reg, ((initCalleeRegs1 spCall 27).get r).ok envD (read b1.cpu r) := by
          intro r
          by_cases h0 : r = 0
          · subst h0; simp [initCalleeRegs1, RegTree.get_ofFn, SVal.ok, Machine.RiscV.read, mask]
          by_cases h1 : r = 1
          · subst h1; change SVal.ok envD (read b1.cpu 1) (.sym 1)
            have := hm1.regs 1; rw [hra1] at this; simpa [envD, SVal.ok] using this
          by_cases h2 : r = 2
          · subst h2; change SVal.ok envD (read b1.cpu 2) (.lit spCall)
            exact spLitEq_ok hm1 hsp1
          by_cases h3 : r = 3
          · subst h3; change SVal.ok envD (read b1.cpu 3) (.lit gpVal)
            have := hm1.regs 3; rw [hgp1] at this; exact this
          by_cases h10 : r = 10
          · subst h10; change SVal.ok envD (read b1.cpu 10) (.lit 27)
            have := hm1.regs 10; rw [ha0_1] at this; exact this
          cases hc : isCalleeReg r with
          | true =>
            rw [initCalleeRegs1_callee _ _ hc]
            have hne1 := isCalleeReg_ne1 hc
            have hmod : (⟨r.val % 32, Nat.mod_lt _ (by decide)⟩ : Reg) = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
            simpa [envD, SVal.ok, hne1, hmod] using (mask_read b1.cpu r).symm
          | false =>
            rw [initCalleeRegs1_nonCallee _ _ h0 h1 h2 h3 h10 hc]; trivial
        have hxdrv1 : ∀ a sb, (MemTree.ofList (xdrvMem spDrv energyOn)).get a = some sb →
            ∃ by_, C3.byteAt b1 a = some by_ ∧ sb.ok envD by_ := by
          intro a sb hget
          have hdisj := MemTree.all_get (phase1_disjoint_xdrv index0 energyOn) hget
          obtain ⟨by0, hby0, hok0⟩ := hxdrv27 a sb hget
          cases sb with
          | unk =>
            have his := hdef1 a (by simp [hby0])
            cases hba : C3.byteAt b1 a with
            | none => simp [hba] at his
            | some by1 => exact ⟨by1, rfl, trivial⟩
          | lit x =>
            simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, reduceCtorEq, false_or] at hdisj
            exact ⟨by0, by rw [hframe1 a hdisj]; exact hby0, hok0⟩
          | sym _ _ =>
            have hnosym : (MemTree.ofList (xdrvMem spDrv energyOn)).all
                (fun _ v => match v with | .sym _ _ => false | _ => true) = true := by
              apply MemTree.all_ofList; cases energyOn <;> decide +kernel
            have := MemTree.all_get hnosym hget; simp at this
        have hxsns1 : ∀ a sb, (MemTree.ofList (xsnsMem spDrv energyOn)).get a = some sb →
            ∃ by_, C3.byteAt b1 a = some by_ ∧ sb.ok envD by_ := by
          intro a sb hget
          have hdisj := MemTree.all_get (phase1_disjoint_xsns index0 energyOn) hget
          obtain ⟨by0, hby0, hok0⟩ := hxsns27 a sb hget
          cases sb with
          | unk =>
            have his := hdef1 a (by simp [hby0])
            cases hba : C3.byteAt b1 a with
            | none => simp [hba] at his
            | some by1 => exact ⟨by1, rfl, trivial⟩
          | lit x =>
            simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, reduceCtorEq, false_or] at hdisj
            exact ⟨by0, by rw [hframe1 a hdisj]; exact hby0, hok0⟩
          | sym _ _ =>
            have hnosym : (MemTree.ofList (xsnsMem spDrv energyOn)).all
                (fun _ v => match v with | .sym _ _ => false | _ => true) = true := by
              apply MemTree.all_ofList; cases energyOn <;> decide +kernel
            have := MemTree.all_get hnosym hget; simp at this
        obtain ⟨b2, hbr2, hh2, ht2, hpc2, hr2_2, hr3_2, hr10_2, htrace2, hcal2, hframe2, _⟩ :=
          xdrvXsnsCall27_compiled energyOn hperm1 hevenD hm1.halted hm1.trap
            (by have := hm1.pc; rw [hpc1] at this; exact this)
            hregsD (fun a hlo hhi => hstackB1 a (by omega) hhi) hxdrv1 hxsns1
        have hts2 : tsRunWith u (xdrvXsns27Steps energyOn) b1 = some b2 :=
          boardRun_to_tsRunWith hu_spec hbr2
        obtain ⟨hreg2_, hdef2⟩ := boardRun_preserves hbr2
        have hreg2 : b2.regions = b0.regions := hreg2_.trans hm1.regions
        have hperm2 : PermOk b2 tsPerm := by
          intro p n w hp; obtain ⟨hne, hm_⟩ := hperm p n w hp
          exact ⟨hne, by simp only [C3.mapped, hreg2]; exact hm_⟩
        have hstackB2 : ∀ a, spDrv - 400 ≤ a → a < spCall → ∃ by_, C3.byteAt b2 a = some by_ := by
          intro a hlo hhi
          obtain ⟨by1, hby1⟩ := hstackB1 a hlo hhi
          have his := hdef2 a (by simp [hby1])
          cases hba : C3.byteAt b2 a with
          | none => simp [hba] at his
          | some by2 => exact ⟨by2, rfl⟩
        -- 3. Phase 3 (4 steps: `0x4200e82c` -> `XdrvCall(207)`)
        have hinit3 : Matches env b2 b2 (afterCallback st1 0x4200e82c) := by
          apply Matches.init hh2 ht2 (by simpa [SPC.ok, afterCallback, envD, mask, modulus] using hpc2)
          · intro r
            by_cases h0 : r = 0
            · subst h0; simp [SymState.rd, SVal.ok, Machine.RiscV.read, mask]
            by_cases h2 : r = 2
            · subst h2; change SVal.ok env (read b2.cpu 2) (.lit spCall); exact hr2_2
            by_cases h3 : r = 3
            · subst h3; change SVal.ok env (read b2.cpu 3) (st1.rd 3); rw [hgp1]; exact hr3_2
            by_cases h10 : r = 10
            · subst h10; change SVal.ok env (read b2.cpu 10) (.lit 0); simpa [SVal.ok, mask, modulus] using hr10_2
            cases hc : isCalleeReg r with
            | true =>
              rw [afterCallback_callee _ _ hc]
              have hne1 := isCalleeReg_ne1 hc
              have hmod : (⟨r.val % 32, Nat.mod_lt _ (by decide)⟩ : Reg) = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
              have heq : read b2.cpu r = read b1.cpu r := by
                have h := hcal2 r (isCalleeReg_mem hc)
                simpa [envD, hne1, hmod, mask_read] using h
              rw [heq]; exact hm1.regs r
            | false =>
              rw [afterCallback_nonCallee _ _ h0 h2 h3 h10 hc]; trivial
          · intro a sb hget
            simp only [afterCallback, MemTree.get_putList] at hget
            cases hlu : (unkRegion (spCall - 400) 400).reverse.lookup a with
            | some sb' =>
              rw [hlu] at hget; simp only [Option.orElse_some, Option.some.injEq] at hget; subst hget
              have hunk := unkRegion_val _ _ _ _ hlu; subst hunk
              have ha := (unkRegion_lookup (spCall - 400) 400 a).mp (by simp [hlu])
              obtain ⟨by2, hby2⟩ := hstackB2 a (by simp only [spDrv, spCall] at ha ⊢; omega) (by simp only [spCall] at ha ⊢; omega)
              exact ⟨by2, hby2, trivial⟩
            | none =>
              rw [hlu] at hget; simp only [Option.orElse_none] at hget
              have hnaStack : ¬(spCall - 400 ≤ a ∧ a < spCall) := by
                intro h; have := (unkRegion_lookup (spCall - 400) 400 a).mpr (by simp only [spCall] at h ⊢; omega); simp [hlu] at this
              have hnoGlb := MemTree.all_get hst1NoDrv hget
              simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hnoGlb
              have hnaP : ¬(spDrv ≤ a ∧ a < spCall) := by simp only [spDrv, spCall] at hnaStack ⊢; omega
              have hnaLow : ¬(spDrv - 400 ≤ a ∧ a < spCall - 400) := by
                have := hnoGlb.1.1; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at this; omega
              have hnaD : xdrv27DirtyOk spDrv energyOn a = false := by
                unfold xdrv27DirtyOk
                have h1 : (spDrv - 400 ≤ a && a < spDrv) = false := by
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                  simp only [spDrv, spCall] at hnaStack hnaLow ⊢; omega
                have h2 : (systemEventsAddr ≤ a && a < systemEventsAddr + 4) = false := hnoGlb.1.2
                have h3 : (a == energySteadyCounterAddr) = false := beq_false_of_ne hnoGlb.2
                simp only [h1, h2, h3, Bool.or_false, Bool.and_false]
              obtain ⟨by1, hby1, hok1⟩ := hm1.mem a sb hget
              exact ⟨by1, by rw [hframe2 a hnaD hnaP]; exact hby1, hok1⟩
          · rfl
        obtain ⟨b3, hts3_0, hm3⟩ := symTsRunWith_sound hperm2 heven hinit3 hrun3
        have hts3 : tsRunWith u 4 b2 = some b3 := tsRunWith_noUnaligned_to hu_spec hts3_0
        have hdef3 : ∀ a, (C3.byteAt b2 a).isSome = true → (C3.byteAt b3 a).isSome = true := by
          intro a ha
          cases hlu : st3.dirty.get a with
          | some sb => obtain ⟨_, hby, _⟩ := hm3.mem a sb (hm3.dirtyMem a sb hlu); simp [hby]
          | none => rw [hm3.frame a hlu]; exact ha
        have hframe3 : ∀ a, ¬(0x3fc8fa34 ≤ a ∧ a < 0x3fc8fa50) → C3.byteAt b3 a = C3.byteAt b2 a := by
          intro a hna; apply hm3.frame
          cases hlu : st3.dirty.get a with
          | none => rfl
          | some sb =>
            have h := MemTree.all_get hdirty3 hlu
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h hna
        have hperm3 : PermOk b3 tsPerm := by
          intro p n w hp; obtain ⟨hne, hm_⟩ := hperm2 p n w hp
          exact ⟨hne, by simp only [C3.mapped, hm3.regions]; exact hm_⟩
        simp only [atCallback, Bool.and_eq_true, beq_iff_eq] at hat3
        obtain ⟨⟨⟨⟨hpc3, hra3⟩, hsp3⟩, hgp3⟩, ha0_3⟩ := hat3
        -- 4. Phase 4: COMPILED `XdrvCall(207)` (all 41 `Xdrv` drivers)
        let envD2 : Nat → Nat := fun id => if id == 1 then 0x4200e83c else read b3.cpu ⟨id % 32, Nat.mod_lt _ (by decide)⟩
        have hevenD2 : SymEven envD2 := by simp [SymEven, envD2, mask, modulus]
        have hinit4 : Matches envD2 b3 b3 (xdrvInit spCall 207 energyOn) := by
          apply Matches.init hm3.halted hm3.trap (by have := hm3.pc; rw [hpc3] at this; exact this)
          · intro r
            by_cases h0 : r = 0
            · subst h0; simp [SymState.rd, SVal.ok, Machine.RiscV.read, mask]
            by_cases h1 : r = 1
            · subst h1; change SVal.ok envD2 (read b3.cpu 1) (.sym 1)
              have := hm3.regs 1; rw [hra3] at this; simpa [envD2, SVal.ok] using this
            by_cases h2 : r = 2
            · subst h2; change SVal.ok envD2 (read b3.cpu 2) (.lit spCall)
              exact spLitEq_ok hm3 hsp3
            by_cases h3 : r = 3
            · subst h3; change SVal.ok envD2 (read b3.cpu 3) (.lit gpVal)
              have := hm3.regs 3; rw [hgp3] at this; exact this
            by_cases h10 : r = 10
            · subst h10; change SVal.ok envD2 (read b3.cpu 10) (.lit 207)
              have := hm3.regs 10; rw [ha0_3] at this; exact this
            cases hc : isCalleeReg r with
            | true =>
              simp only [SymState.rd, h0, ↓reduceIte, xdrvInit]
              rw [initCalleeRegs1_callee _ _ hc]
              have hne1 := isCalleeReg_ne1 hc
              have hmod : (⟨r.val % 32, Nat.mod_lt _ (by decide)⟩ : Reg) = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
              simpa [envD2, SVal.ok, hne1, hmod] using (mask_read b3.cpu r).symm
            | false =>
              simp only [SymState.rd, h0, ↓reduceIte, xdrvInit]
              rw [initCalleeRegs1_nonCallee _ _ h0 h1 h2 h3 h10 hc]; trivial
          · intro a sb hget
            dsimp only [xdrvInit] at hget
            have hdisj := MemTree.all_get (phase1_disjoint_xdrv207 index0 energyOn) hget
            obtain ⟨by0, hby0, hok0⟩ := hxdrv207 a sb hget
            cases sb with
            | unk =>
              have his := hdef3 a (hdef2 a (hdef1 a (by simp [hby0])))
              cases hba : C3.byteAt b3 a with
              | none => simp [hba] at his
              | some by3 => exact ⟨by3, rfl, trivial⟩
            | lit x =>
              simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                beq_iff_eq, reduceCtorEq, false_or] at hdisj
              have hnaM3 : ¬(0x3fc8fa34 ≤ a ∧ a < 0x3fc8fa50) := by
                have := hdisj.2; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at this; omega
              have hnaP : ¬(spDrv ≤ a ∧ a < spCall) := by
                have hall : (MemTree.ofList (xdrvMem spCall energyOn)).all
                    (fun k v => (v == .unk) || !(spDrv ≤ k && k < spCall)) = true := by
                  apply MemTree.all_ofList; cases energyOn <;> decide +kernel
                have hv := MemTree.all_get hall hget
                simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, reduceCtorEq, false_or,
                  Bool.and_eq_false_iff, decide_eq_false_iff_not] at hv
                omega
              exact ⟨by0, by rw [hframe3 a hnaM3, hframe2 a hdisj.1.2 hnaP, hframe1 a hdisj.1.1]; exact hby0, hok0⟩
            | sym _ _ =>
              have hnosym : (MemTree.ofList (xdrvMem spCall energyOn)).all
                  (fun _ v => match v with | .sym _ _ => false | _ => true) = true := by
                apply MemTree.all_ofList; cases energyOn <;> decide +kernel
              have := MemTree.all_get hnosym hget; simp at this
          · rfl
        obtain ⟨b4, hbr4, hh4, ht4, hpc4, hr2_4, hr3_4, hr10_4, htrace4, hcal4, hframe4⟩ :=
          xdrvCall207_compiled energyOn hperm3 hevenD2 hinit4
        have hts4 : tsRunWith u (xdrv207Steps energyOn) b3 = some b4 :=
          boardRun_to_tsRunWith hu_spec hbr4
        obtain ⟨hreg4_, hdef4⟩ := boardRun_preserves hbr4
        have hreg4 : b4.regions = b0.regions := by rw [hreg4_, hm3.regions, hreg2]
        have hperm4 : PermOk b4 tsPerm := by
          intro p n w hp; obtain ⟨hne, hm_⟩ := hperm p n w hp
          exact ⟨hne, by simp only [C3.mapped, hreg4]; exact hm_⟩
        -- 5. Phase 5: compiled `DigitalWrite` -> `PinUsed` -> `Pin` -> `digitalWrite` -> `gpio_set_level` -> MMIO -> return
        have hinit5 : Matches env b4 b4 (afterCallback st3 0x4200e83c) := by
          apply Matches.init hh4 ht4 (by simpa [SPC.ok, afterCallback, envD2, mask, modulus] using hpc4)
          · intro r
            by_cases h0 : r = 0
            · subst h0; simp [SymState.rd, SVal.ok, Machine.RiscV.read, mask]
            by_cases h2 : r = 2
            · subst h2; change SVal.ok env (read b4.cpu 2) (.lit spCall); exact hr2_4
            by_cases h3 : r = 3
            · subst h3; change SVal.ok env (read b4.cpu 3) (st3.rd 3); rw [hgp3]; exact hr3_4
            by_cases h10 : r = 10
            · subst h10; change SVal.ok env (read b4.cpu 10) (.lit 0); simpa [SVal.ok, mask, modulus] using hr10_4
            cases hc : isCalleeReg r with
            | true =>
              rw [afterCallback_callee _ _ hc]
              have hne1 := isCalleeReg_ne1 hc
              have hmod : (⟨r.val % 32, Nat.mod_lt _ (by decide)⟩ : Reg) = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
              have heq : read b4.cpu r = read b3.cpu r := by
                have h := hcal4 r (isCalleeReg_mem hc)
                simpa [envD2, hne1, hmod, mask_read] using h
              rw [heq]; exact hm3.regs r
            | false =>
              rw [afterCallback_nonCallee _ _ h0 h2 h3 h10 hc]; trivial
          · intro a sb hget
            simp only [afterCallback, MemTree.get_putList] at hget
            cases hlu : (unkRegion (spCall - 400) 400).reverse.lookup a with
            | some sb' =>
              rw [hlu] at hget; simp only [Option.orElse_some, Option.some.injEq] at hget; subst hget
              have hunk := unkRegion_val _ _ _ _ hlu; subst hunk
              have ha := (unkRegion_lookup (spCall - 400) 400 a).mp (by simp [hlu])
              obtain ⟨by2, hby2⟩ := hstackB2 a (by simp only [spDrv, spCall] at ha ⊢; omega) (by simp only [spCall] at ha ⊢; omega)
              have his := hdef4 a (hdef3 a (by simp [hby2]))
              cases hba : C3.byteAt b4 a with
              | none => simp [hba] at his
              | some by4 => exact ⟨by4, rfl, trivial⟩
            | none =>
              rw [hlu] at hget; simp only [Option.orElse_none] at hget
              have hnaStack : ¬(spCall - 400 ≤ a ∧ a < spCall) := by
                intro h; have := (unkRegion_lookup (spCall - 400) 400 a).mpr (by simp only [spCall] at h ⊢; omega); simp [hlu] at this
              obtain ⟨by3, hby3, hok3⟩ := hm3.mem a sb hget
              exact ⟨by3, by rw [hframe4 a hnaStack]; exact hby3, hok3⟩
          · rfl
        obtain ⟨b5, hts5_0, hm5⟩ := symTsRunWith_sound hperm4 heven hinit5 hrun5
        have hts5 : tsRunWith u p5 b4 = some b5 := tsRunWith_noUnaligned_to hu_spec hts5_0
        -- Compose all 5 phases via tsRunWith_add
        have hrunAll : tsRunWith u (p1 + xdrvXsns27Steps energyOn + 4 + xdrv207Steps energyOn + p5) b0 = some b5 := by
          rw [tsRunWith_add, tsRunWith_add, tsRunWith_add, tsRunWith_add, hts1]
          dsimp only [Option.bind]; rw [hts2]
          dsimp only [Option.bind]; rw [hts3]
          dsimp only [Option.bind]; rw [hts4]
          dsimp only [Option.bind]; exact hts5
        simp only [Bool.and_eq_true, beq_iff_eq] at hrest3
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgpio5, hpc5⟩, hr2_5⟩, hr3_5⟩, hr8_5⟩, hr9_5⟩, hr18_5⟩, hr19_5⟩,
          hr20_5⟩, hr21_5⟩, hr22_5⟩, hr23_5⟩, hr24_5⟩, hr25_5⟩, hr26_5⟩, hr27_5⟩,
          hmT0⟩, hmT1⟩, hmT2⟩, hmT3⟩, hmP0⟩, hmP1⟩, hmP2⟩, hmP3⟩, hdirty5⟩ := hrest3
        have hframeAll : ∀ a, cmndCompleteDirtyOk index0 energyOn targetReg a = false →
            C3.byteAt b5 a = C3.byteAt b0 a := by
          intro a hna
          simp only [cmndCompleteDirtyOk, Bool.or_eq_false_iff] at hna
          obtain ⟨⟨hnaC, hnaD⟩, hnaS4⟩ := hna
          have hnaS4' : ¬(spCall - 400 ≤ a ∧ a < spCall) := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnaS4; omega
          have hnaP : ¬(spDrv ≤ a ∧ a < spCall) := by simp only [spDrv, spCall] at hnaS4' ⊢; omega
          have hnaM3 : ¬(0x3fc8fa34 ≤ a ∧ a < 0x3fc8fa50) := by
            simp only [cmndDirtyOk, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnaC; omega
          have hna1 : cmndPhase1DirtyOk index0 a = false := phase1_subset_cmndDirty index0 targetReg a hnaC
          have hframe5 : C3.byteAt b5 a = C3.byteAt b4 a := by
            apply hm5.frame
            cases hlu : st5.dirty.get a with
            | none => rfl
            | some sb => have := MemTree.all_get hdirty5 hlu; rw [hnaC] at this; contradiction
          rw [hframe5, hframe4 a hnaS4', hframe3 a hnaM3, hframe2 a hnaD hnaP, hframe1 a hna1]
        have htargetMap : C3.mapped b4 targetReg 4 false = true := by
          have hp4 : tsPerm targetReg 4 true = true := by rcases htgt with rfl | rfl <;> decide
          have hmw := (hperm4 _ _ _ hp4).2
          simp only [C3.mapped, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.not_true,
            Bool.not_false, true_or, and_true] at hmw ⊢
          obtain ⟨hmod, d, hd, hbounds, _⟩ := hmw; exact ⟨hmod, d, hd, hbounds⟩
        have hpwrMap : C3.mapped b4 (globalBase + 0xb4) 4 false = true :=
          (hperm4 (globalBase + 0xb4) 4 false (by decide)).2
        have htrace : gpioTrace b5 = gpioTrace b0 ++ [.store targetReg 4 0x20] := by
          rw [hm5.trace _ (of_decide_eq_true hgpio5), htrace4,
            hm3.trace _ (of_decide_eq_true hgpio3), htrace2, hm1.trace _ (of_decide_eq_true hgpio1)]
          simp
        refine ⟨b5, hrunAll, hm5.halted, hm5.trap, ?_, ?_, ?_, ?_, htrace, ?_, ?_, ?_, hframeAll⟩
        · have := hm5.pc; rw [hpc5] at this; exact this
        · exact spLitEq_ok hm5 hr2_5
        · have := hm5.regs 3; rw [hr3_5] at this; exact this
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · have := hm5.regs 8; rw [hr8_5] at this; exact this
          · have := hm5.regs 9; rw [hr9_5] at this; exact this
          · have := hm5.regs 18; rw [hr18_5] at this; exact this
          · have := hm5.regs 19; rw [hr19_5] at this; exact this
          · have := hm5.regs 20; rw [hr20_5] at this; exact this
          · have := hm5.regs 21; rw [hr21_5] at this; exact this
          · have := hm5.regs 22; rw [hr22_5] at this; exact this
          · have := hm5.regs 23; rw [hr23_5] at this; exact this
          · have := hm5.regs 24; rw [hr24_5] at this; exact this
          · have := hm5.regs 25; rw [hr25_5] at this; exact this
          · have := hm5.regs 26; rw [hr26_5] at this; exact this
          · have := hm5.regs 27; rw [hr27_5] at this; exact this
        · have hld := hm5.loadWord htargetMap hmT0 hmT1 hmT2 hmT3
          have h32 : (C3.tx 32).val = 32 := rfl
          have h0 : (C3.tx 0).val = 0 := rfl
          simpa [h32, h0] using hld
        · have hld := hm5.loadWord hpwrMap hmP0 hmP1 hmP2 hmP3
          have hp : (C3.tx expPwr).val = expPwr := Nat.mod_eq_of_lt hexp
          have h0 : (C3.tx 0).val = 0 := rfl
          simpa [hp, h0] using hld
        · intro i hi
          apply hframeAll
          have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases htgt with rfl | rfl <;> rcases hi4 with rfl | rfl | rfl | rfl <;>
            cases index0 <;> cases energyOn <;> decide

-- Step-count formulas for Stage A (normal OFF across all 5 non-always-on policies)
def offP1 (index0 wasOn : Bool) : Nat :=
  if index0 then 98 else if wasOn then 200 else 151

def offP5 (index0 inverted : Bool) (pos : NormalPos) : Nat :=
  (if index0 then 397 else if pos == .pos5 then 450 else 446) - (if inverted then 1 else 0)

def cmndOffSteps (index0 wasOn inverted : Bool) (pos : NormalPos) (energyOn : Bool) : Nat :=
  offP1 index0 wasOn + xdrvXsns27Steps energyOn + 4 + xdrv207Steps energyOn + offP5 index0 inverted pos

theorem cmndPower_off_check (index0 wasOn inverted : Bool) (pos : NormalPos) :
    cmndThreePhaseCheck (offP1 index0 wasOn) (offP5 index0 inverted pos) index0
      (if inverted then gpioW1TS else gpioW1TC) 0
      (cmndInit index0 wasOn inverted pos.val 0) = true := by
  cases index0 <;> cases wasOn <;> cases inverted <;> cases pos <;> decide +kernel

/-- **Stage A Main Theorem**: Complete compiled `CmndPower` OFF execution on the Athom V3
`PG03V3-US16A-TAS` profile over ALL `index0` (`Power`/`Power1` and `Power0`), BOTH initial
states (`wasOn = false` and `wasOn = true`), BOTH inversion modes (`inverted = false` and
`inverted = true`), ALL 5 non-always-on policy modes (`pos ∈ {0, 1, 2, 3, 5}`), BOTH energy
driver states (`energyOn = false` and `energyOn = true`), and any `C3.Board` satisfying the entry assumptions, with ZERO
driver, sensor, or GPIO stubs! -/
theorem cmndPower_off_complete {u : Nat → Bool}
    (hu_spec : ∀ pc, u pc = true → pc = 0x4038ae74)
    (index0 wasOn inverted : Bool) (pos : NormalPos) (energyOn : Bool)
    {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hinit : Matches env b0 b0 (cmndInit index0 wasOn inverted pos.val 0))
    (hstack : ∀ a, spDrv - 400 ≤ a → a < spCall → ∃ by_, C3.byteAt b0 a = some by_)
    (hxdrv27 : ∀ a sb, (MemTree.ofList (xdrvMem spDrv energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_)
    (hxsns27 : ∀ a sb, (MemTree.ofList (xsnsMem spDrv energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_)
    (hxdrv207 : ∀ a sb, (MemTree.ofList (xdrvMem spCall energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_) :
    let targetReg := if inverted then gpioW1TS else gpioW1TC
    let otherReg := if inverted then gpioW1TC else gpioW1TS
    ∃ b1, tsRunWith u (cmndOffSteps index0 wasOn inverted pos energyOn) b0 = some b1 ∧
      b1.cpu.halted = false ∧ b1.cpu.trap = none ∧
      b1.cpu.pc = mask (env 1) ∧
      read b1.cpu 2 = mask (spCmd index0) ∧
      read b1.cpu 3 = mask gpVal ∧
      (∀ r ∈ ([8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List Reg),
        read b1.cpu r = mask (env r.val)) ∧
      gpioTrace b1 = gpioTrace b0 ++ [.store targetReg 4 0x20] ∧
      C3.load b1 targetReg 4 = some 0x20 ∧
      C3.load b1 (globalBase + 0xb4) 4 = some 0 ∧
      (∀ i < 4, C3.byteAt b1 (otherReg + i) = C3.byteAt b0 (otherReg + i)) ∧
      (∀ a, cmndCompleteDirtyOk index0 energyOn targetReg a = false →
        C3.byteAt b1 a = C3.byteAt b0 a) := by
  have htgt : (if inverted then gpioW1TS else gpioW1TC) = gpioW1TC ∨
      (if inverted then gpioW1TS else gpioW1TC) = gpioW1TS := by
    cases inverted <;> simp
  have hres := cmnd_of_threePhase hu_spec htgt (by omega)
    (cmndPower_off_check index0 wasOn inverted pos)
    hperm heven hinit hstack hxdrv27 hxsns27 hxdrv207
  cases inverted <;> simpa [cmndOffSteps, gpioW1TS, gpioW1TC] using hres

-- =========================================================================
-- 3. Stage B: Override Contrasts (POWER_ALL_ALWAYS_ON and Settings->powerlock)
-- =========================================================================

def alwaysOnP1 (index0 wasOn : Bool) : Nat :=
  if index0 then 105 else if wasOn then 207 else 158

def alwaysOnP5 (index0 inverted : Bool) : Nat :=
  (if index0 then 396 else 449) + (if inverted then 1 else 0)

def alwaysOnSteps (index0 wasOn inverted energyOn : Bool) : Nat :=
  alwaysOnP1 index0 wasOn + xdrvXsns27Steps energyOn + 4 + xdrv207Steps energyOn + alwaysOnP5 index0 inverted

theorem cmndPower_alwaysOn_check (index0 wasOn inverted : Bool) :
    cmndThreePhaseCheck (alwaysOnP1 index0 wasOn) (alwaysOnP5 index0 inverted) index0
      (if inverted then gpioW1TC else gpioW1TS) 1
      (cmndInit index0 wasOn inverted 4 0) = true := by
  cases index0 <;> cases wasOn <;> cases inverted <;> decide +kernel

/-- **Stage B.1 Override Contrast**: `Settings->poweronstate = 4` (`POWER_ALL_ALWAYS_ON`)
overrides an OFF command to ON: `TasmotaGlobal.power` becomes `1`, and compiled `digitalWrite`
writes `0x20` to the **ON** MMIO register (`W1TS` if `!inverted`, `W1TC` if `inverted`),
running all 41 compiled drivers and all 48 enabled compiled sensors. -/
theorem cmndPower_alwaysOn_override (index0 wasOn inverted energyOn : Bool)
    {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hinit : Matches env b0 b0 (cmndInit index0 wasOn inverted 4 0))
    (hstack : ∀ a, spDrv - 400 ≤ a → a < spCall → ∃ by_, C3.byteAt b0 a = some by_)
    (hxdrv27 : ∀ a sb, (MemTree.ofList (xdrvMem spDrv energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_)
    (hxsns27 : ∀ a sb, (MemTree.ofList (xsnsMem spDrv energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_)
    (hxdrv207 : ∀ a sb, (MemTree.ofList (xdrvMem spCall energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_) :
    let activeReg := if inverted then gpioW1TC else gpioW1TS
    let inactiveReg := if inverted then gpioW1TS else gpioW1TC
    ∃ b1, tsRun (alwaysOnSteps index0 wasOn inverted energyOn) b0 = some b1 ∧
      b1.cpu.pc = mask (env 1) ∧
      gpioTrace b1 = gpioTrace b0 ++ [.store activeReg 4 0x20] ∧
      C3.load b1 activeReg 4 = some 0x20 ∧
      C3.load b1 (globalBase + 0xb4) 4 = some 1 ∧
      (∀ i < 4, C3.byteAt b1 (inactiveReg + i) = C3.byteAt b0 (inactiveReg + i)) := by
  have htgt : (if inverted then gpioW1TC else gpioW1TS) = gpioW1TC ∨
      (if inverted then gpioW1TC else gpioW1TS) = gpioW1TS := by
    cases inverted <;> simp
  obtain ⟨b1, hrun, _, _, hpc, _, _, _, htrace, hld, hpwr, hoth, _⟩ :=
    cmnd_of_threePhase (fun _ h => eq_of_beq h) htgt (by omega)
      (cmndPower_alwaysOn_check index0 wasOn inverted)
      hperm heven hinit hstack hxdrv27 hxsns27 hxdrv207
  refine ⟨b1, hrun, hpc, htrace, hld, hpwr, ?_⟩
  cases inverted <;> simpa [gpioW1TS, gpioW1TC] using hoth

def powerLockP1PostOk (wasOn : Bool) (st : SymState) : Bool :=
  decide (st.gpio = some []) && st.pc == .sym 1 &&
  st.rd 2 == .lit (spCmd false) &&
  st.rd 3 == .lit gpVal &&
  st.mem.get (globalBase + 0xb4) == some (.lit (C3.tx (if wasOn then 1 else 0))) &&
  st.mem.get (globalBase + 0xb5) == some (.lit (C3.tx 0)) &&
  st.mem.get (globalBase + 0xb6) == some (.lit (C3.tx 0)) &&
  st.mem.get (globalBase + 0xb7) == some (.lit (C3.tx 0)) &&
  st.dirty.all fun a _ =>
    !(gpioW1TS ≤ a && a < gpioW1TS + 4) && !(gpioW1TC ≤ a && a < gpioW1TC + 4)

theorem cmndPower_powerLock_power1_check (wasOn inverted : Bool) :
    (symTsRunWith noUnaligned 119 (cmndInit false wasOn inverted 3 1)).map
      (powerLockP1PostOk wasOn) = some true := by
  cases wasOn <;> cases inverted <;> decide +kernel

/-- **Stage B.2 Override Contrast**: `Settings->powerlock = 1` blocks `Power1 OFF`
(`ExecuteCommandPower` logs via `AddLog` and returns early), performing **ZERO writes to
BOTH `GPIO_OUT_W1TS_REG` and `GPIO_OUT_W1TC_REG`** and preserving `TasmotaGlobal.power`. -/
theorem cmndPower_powerLock_override_power1 (wasOn inverted : Bool)
    {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hinit : Matches env b0 b0 (cmndInit false wasOn inverted 3 1)) :
    ∃ b1, tsRun 119 b0 = some b1 ∧
      b1.cpu.pc = mask (env 1) ∧
      gpioTrace b1 = gpioTrace b0 ∧
      C3.load b1 (globalBase + 0xb4) 4 = some (if wasOn then 1 else 0) ∧
      (∀ i < 4, C3.byteAt b1 (gpioW1TS + i) = C3.byteAt b0 (gpioW1TS + i) ∧
                C3.byteAt b1 (gpioW1TC + i) = C3.byteAt b0 (gpioW1TC + i)) := by
  have hcheck := cmndPower_powerLock_power1_check wasOn inverted
  rw [Option.map_eq_some_iff] at hcheck
  obtain ⟨st1, hrun, hok⟩ := hcheck
  obtain ⟨b1, hts0, hm1⟩ := symTsRunWith_sound hperm heven hinit hrun
  have hts : tsRun 119 b0 = some b1 := tsRunWith_noUnaligned_to (fun _ h => eq_of_beq h) hts0
  simp only [powerLockP1PostOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hgpio, hpc⟩, _⟩, _⟩, hp0⟩, hp1⟩, hp2⟩, hp3⟩, hdirty⟩ := hok
  have hpwrMap : C3.mapped b0 (globalBase + 0xb4) 4 false = true :=
    (hperm (globalBase + 0xb4) 4 false (by decide)).2
  refine ⟨b1, hts, by have := hm1.pc; rw [hpc] at this; exact this,
    by simpa using hm1.trace _ (of_decide_eq_true hgpio), ?_, fun i hi => ⟨?_, ?_⟩⟩
  · have hld := hm1.loadWord hpwrMap hp0 hp1 hp2 hp3
    have h0 : (C3.tx 0).val = 0 := rfl
    have h1 : (C3.tx 1).val = 1 := rfl
    cases wasOn <;> simpa [h0, h1] using hld
  · apply hm1.frame
    cases hlu : st1.dirty.get (gpioW1TS + i) with
    | none => rfl
    | some sb =>
      have hall := MemTree.all_get hdirty hlu
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hall; omega
  · apply hm1.frame
    cases hlu : st1.dirty.get (gpioW1TC + i) with
    | none => rfl
    | some sb =>
      have hall := MemTree.all_get hdirty hlu
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hall; omega

theorem cmndPower_powerLock_power0_check (inverted : Bool) :
    cmndThreePhaseCheck 99 (if inverted then 397 else 396) true
      (if inverted then gpioW1TC else gpioW1TS) 1
      (cmndInit true true inverted 3 1) = true := by
  cases inverted <;> decide +kernel

/-- **Stage B.3 Override Contrast**: `Settings->powerlock = 1` on `Power0 OFF` when initially
ON preserves `TasmotaGlobal.power = 1` and re-asserts the **ON** MMIO register (`W1TS` if
`!inverted`, `W1TC` if `inverted`) instead of turning OFF. -/
theorem cmndPower_powerLock_override_power0 (inverted energyOn : Bool)
    {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hinit : Matches env b0 b0 (cmndInit true true inverted 3 1))
    (hstack : ∀ a, spDrv - 400 ≤ a → a < spCall → ∃ by_, C3.byteAt b0 a = some by_)
    (hxdrv27 : ∀ a sb, (MemTree.ofList (xdrvMem spDrv energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_)
    (hxsns27 : ∀ a sb, (MemTree.ofList (xsnsMem spDrv energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_)
    (hxdrv207 : ∀ a sb, (MemTree.ofList (xdrvMem spCall energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_) :
    let activeReg := if inverted then gpioW1TC else gpioW1TS
    let inactiveReg := if inverted then gpioW1TS else gpioW1TC
    let steps := 99 + xdrvXsns27Steps energyOn + 4 + xdrv207Steps energyOn + (if inverted then 397 else 396)
    ∃ b1, tsRun steps b0 = some b1 ∧
      b1.cpu.pc = mask (env 1) ∧
      gpioTrace b1 = gpioTrace b0 ++ [.store activeReg 4 0x20] ∧
      C3.load b1 activeReg 4 = some 0x20 ∧
      C3.load b1 (globalBase + 0xb4) 4 = some 1 ∧
      (∀ i < 4, C3.byteAt b1 (inactiveReg + i) = C3.byteAt b0 (inactiveReg + i)) := by
  have htgt : (if inverted then gpioW1TC else gpioW1TS) = gpioW1TC ∨
      (if inverted then gpioW1TC else gpioW1TS) = gpioW1TS := by
    cases inverted <;> simp
  obtain ⟨b1, hrun, _, _, hpc, _, _, _, htrace, hld, hpwr, hoth, _⟩ :=
    cmnd_of_threePhase (fun _ h => eq_of_beq h) htgt (by omega)
      (cmndPower_powerLock_power0_check inverted)
      hperm heven hinit hstack hxdrv27 hxsns27 hxdrv207
  refine ⟨b1, hrun, hpc, htrace, hld, hpwr, ?_⟩
  cases inverted <;> simpa [gpioW1TS, gpioW1TC] using hoth

-- =========================================================================
-- 4. Stage C: Case-insensitive parser cases and representative sources
-- =========================================================================

def caseChar (upper : Bool) (lo : Nat) : Nat := if upper then lo - 32 else lo

def powerCaseBytes (c0 c1 c2 c3 c4 : Bool) : List Nat :=
  [caseChar c0 112, caseChar c1 111, caseChar c2 119, caseChar c3 101, caseChar c4 114, 0]

def offCaseBytes (c0 c1 c2 : Bool) : List Nat :=
  [caseChar c0 111, caseChar c1 102, caseChar c2 102, 0]

def bNat (b : Bool) : Nat := if b then 1 else 0

def strcasecmpPowerInit (c0 c1 c2 c3 c4 : Bool) : SymState :=
  { pc := .lit 0x4214d1d2
    regs := initCalleeRegs sp reqAddr (reqAddr + 16) 0
    mem := MemTree.ofList (bytesLit reqAddr (powerCaseBytes c0 c1 c2 c3 c4) ++
                           bytesLit (reqAddr + 16) [80, 111, 119, 101, 114, 0])
    dirty := .empty }

def strcasecmpPowerSteps (c0 c1 c2 c3 c4 : Bool) : Nat :=
  64 + bNat c0 + bNat c1 + bNat c2 + bNat c3 + bNat c4

theorem strcasecmp_power_all_32_check (c0 c1 c2 c3 c4 : Bool) :
    (symRun TasmotaOff.fullCode tsPerm noUnaligned (strcasecmpPowerSteps c0 c1 c2 c3 c4)
      (strcasecmpPowerInit c0 c1 c2 c3 c4)).map
      (fun st => st.pc == .sym 1 && st.rd 10 == .lit 0 && st.dirty == .empty) = some true := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> decide +kernel

/-- **Stage C.1**: Compiled `strcasecmp` (`0x4214d1d2`) returns `0` (exact match) on ALL 32
ASCII case combinations of `"Power"` vs `"Power"` with memory preserved on any `C3.Board` satisfying the entry assumptions. -/
theorem strcasecmp_power_all_32_cases (c0 c1 c2 c3 c4 : Bool)
    {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hinit : Matches env b0 b0 (strcasecmpPowerInit c0 c1 c2 c3 c4)) :
    ∃ b1, boardRun TasmotaOff.fullCode noUnaligned (strcasecmpPowerSteps c0 c1 c2 c3 c4) b0 = some b1 ∧
      b1.cpu.pc = mask (env 1) ∧ read b1.cpu 10 = 0 ∧
      (∀ a, C3.byteAt b1 a = C3.byteAt b0 a) := by
  have hcheck := strcasecmp_power_all_32_check c0 c1 c2 c3 c4
  rw [Option.map_eq_some_iff] at hcheck
  obtain ⟨st1, hrun, hok⟩ := hcheck
  obtain ⟨b1, hbrun, hm1⟩ := symRun_sound hperm heven hinit hrun
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hpc, hr10⟩, hdirty⟩ := hok
  refine ⟨b1, hbrun, by have := hm1.pc; rw [hpc] at this; exact this,
    by have := hm1.regs 10; rw [hr10] at this; simpa [SVal.ok, mask, modulus] using this,
    fun a => hm1.frame a (by simp [hdirty, MemTree.get, MemTree.getAux])⟩

def getStateInit (tokBytes : List Nat) : SymState :=
  { pc := .lit 0x42001532
    regs := initCalleeRegs1 sp reqAddr
    mem := MemTree.ofList (unkRegion (sp - 128) 128 ++ bytesLit reqAddr tokBytes ++
                           strBytes 0x3c170158 kStateTextStr ++ bytesLit 0x3c1701f4 kStateNumberList)
    dirty := .empty }

def offStateSteps (c0 c1 c2 : Bool) : Nat :=
  152 + bNat c0 + bNat c1 + bNat c2

theorem getStateNumber_off_all_8_check (c0 c1 c2 : Bool) :
    (symRun TasmotaOff.fullCode tsPerm noUnaligned (offStateSteps c0 c1 c2)
      (getStateInit (offCaseBytes c0 c1 c2))).map
      (fun st => st.pc == .sym 1 && st.rd 10 == .lit 0 &&
        st.dirty.all fun a _ => sp - 128 ≤ a && a < sp) = some true := by
  cases c0 <;> cases c1 <;> cases c2 <;> decide +kernel

/-- **Stage C.2**: Compiled `GetStateNumber` (`0x42001532`) returns `0` (`POWER_OFF`) on ALL 8
ASCII case variants of `"OFF"` with non-stack memory preserved on any `C3.Board` satisfying the entry assumptions. -/
theorem getStateNumber_off_all_8_cases (c0 c1 c2 : Bool)
    {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hinit : Matches env b0 b0 (getStateInit (offCaseBytes c0 c1 c2))) :
    ∃ b1, boardRun TasmotaOff.fullCode noUnaligned (offStateSteps c0 c1 c2) b0 = some b1 ∧
      b1.cpu.pc = mask (env 1) ∧ read b1.cpu 10 = 0 ∧
      (∀ a, ¬(sp - 128 ≤ a ∧ a < sp) → C3.byteAt b1 a = C3.byteAt b0 a) := by
  have hcheck := getStateNumber_off_all_8_check c0 c1 c2
  rw [Option.map_eq_some_iff] at hcheck
  obtain ⟨st1, hrun, hok⟩ := hcheck
  obtain ⟨b1, hbrun, hm1⟩ := symRun_sound hperm heven hinit hrun
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hpc, hr10⟩, hdirty⟩ := hok
  refine ⟨b1, hbrun, by have := hm1.pc; rw [hpc] at this; exact this,
    by have := hm1.regs 10; rw [hr10] at this; simpa [SVal.ok, mask, modulus] using this, ?_⟩
  intro a hns; apply hm1.frame
  cases hlu : st1.dirty.get a with
  | none => rfl
  | some sb =>
    have := MemTree.all_get hdirty hlu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact absurd this hns

/-- All 9 state-0 (`POWER_OFF`) synonyms in TS-D's `kStateText` table (`0x3c170158`). -/
inductive State0Synonym where
  | sOFF | sOff | sFALSE | sFalse | sSTOP | sStop | sCelsius | sDOWN | sClose
  deriving DecidableEq, Repr

def State0Synonym.text : State0Synonym → String
  | .sOFF => "OFF" | .sOff => "Off" | .sFALSE => "FALSE" | .sFalse => "False"
  | .sSTOP => "STOP" | .sStop => "Stop" | .sCelsius => "Celsius" | .sDOWN => "DOWN"
  | .sClose => "Close"

def State0Synonym.steps : State0Synonym → Nat
  | .sOFF => 155 | .sOff => 153 | .sFALSE => 313 | .sFalse => 309
  | .sSTOP => 444 | .sStop => 441 | .sCelsius => 629 | .sDOWN => 672 | .sClose => 762

theorem getStateNumber_all_9_synonyms_check (syn : State0Synonym) :
    (symRun TasmotaOff.fullCode tsPerm noUnaligned syn.steps
      (getStateInit (syn.text.toList.map Char.toNat ++ [0]))).map
      (fun st => st.pc == .sym 1 && st.rd 10 == .lit 0 &&
        st.dirty.all fun a _ => sp - 128 ≤ a && a < sp) = some true := by
  cases syn <;> decide +kernel

/-- **Stage C.3**: Compiled `GetStateNumber` (`0x42001532`) returns `0` (`POWER_OFF`) on ALL 9
state-0 synonyms in `kStateText` (`OFF`, `Off`, `FALSE`, `False`, `STOP`, `Stop`, `Celsius`,
`DOWN`, `Close`) with non-stack memory preserved on any `C3.Board` satisfying the entry assumptions. -/
theorem getStateNumber_all_9_synonyms (syn : State0Synonym)
    {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hinit : Matches env b0 b0 (getStateInit (syn.text.toList.map Char.toNat ++ [0]))) :
    ∃ b1, boardRun TasmotaOff.fullCode noUnaligned syn.steps b0 = some b1 ∧
      b1.cpu.pc = mask (env 1) ∧ read b1.cpu 10 = 0 ∧
      (∀ a, ¬(sp - 128 ≤ a ∧ a < sp) → C3.byteAt b1 a = C3.byteAt b0 a) := by
  have hcheck := getStateNumber_all_9_synonyms_check syn
  rw [Option.map_eq_some_iff] at hcheck
  obtain ⟨st1, hrun, hok⟩ := hcheck
  obtain ⟨b1, hbrun, hm1⟩ := symRun_sound hperm heven hinit hrun
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hpc, hr10⟩, hdirty⟩ := hok
  refine ⟨b1, hbrun, by have := hm1.pc; rw [hpc] at this; exact this,
    by have := hm1.regs 10; rw [hr10] at this; simpa [SVal.ok, mask, modulus] using this, ?_⟩
  intro a hns; apply hm1.frame
  cases hlu : st1.dirty.get a with
  | none => rfl
  | some sb =>
    have := MemTree.all_get hdirty hlu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact absurd this hns

inductive SourceSample where
  | mqtt | serial | webConsole | telnet
  deriving DecidableEq, Repr

def SourceSample.id : SourceSample → Nat
  | .mqtt => 1 | .serial => 6 | .webConsole => 9 | .telnet => 34

def SourceSample.steps : SourceSample → Nat
  | .mqtt => 97 | .serial => 425 | .webConsole => 683 | .telnet => 2200

def showSourceInit (src : Nat) : SymState :=
  { pc := .lit 0x4207b252
    regs := initCalleeRegs1 sp src
    mem := MemTree.ofList (unkRegion (sp - 128) 128 ++ strBytes 0x3c177e04 kCommandSourceStr)
    dirty := .empty }

theorem showSource_boundary_check (src : SourceSample) :
    (symTsRunWith noUnaligned src.steps (showSourceInit src.id)).map
      (fun st => st.pc == .sym 1 && st.rd 2 == .lit sp &&
        st.dirty.all fun a _ => sp - 128 ≤ a && a < sp) = some true := by
  cases src <;> decide +kernel

/-- **Stage C.4**: Compiled `ShowSource` (`0x4207b252`, `GetTextIndexed` over `kCommandSource`)
returns with all non-stack bytes preserved across boundary and representative
command sources (`SRC_MQTT = 1`, `SRC_SERIAL = 6`, `SRC_WEBCONSOLE = 9`, `SRC_TELNET = 34`). -/
theorem showSource_boundary_sources (src : SourceSample)
    {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hinit : Matches env b0 b0 (showSourceInit src.id)) :
    ∃ b1, tsRun src.steps b0 = some b1 ∧
      b1.cpu.pc = mask (env 1) ∧ read b1.cpu 2 = mask sp ∧
      (∀ a, ¬(sp - 128 ≤ a ∧ a < sp) → C3.byteAt b1 a = C3.byteAt b0 a) := by
  have hcheck := showSource_boundary_check src
  rw [Option.map_eq_some_iff] at hcheck
  obtain ⟨st1, hrun, hok⟩ := hcheck
  obtain ⟨b1, hts0, hm1⟩ := symTsRunWith_sound hperm heven hinit hrun
  have hts : tsRun src.steps b0 = some b1 := tsRunWith_noUnaligned_to (fun _ h => eq_of_beq h) hts0
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hpc, hr2⟩, hdirty⟩ := hok
  refine ⟨b1, hts, by have := hm1.pc; rw [hpc] at this; exact this,
    by have := hm1.regs 2; rw [hr2] at this; exact this, ?_⟩
  intro a hns; apply hm1.frame
  cases hlu : st1.dirty.get a with
  | none => rfl
  | some sb =>
    have := MemTree.all_get hdirty hlu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact absurd this hns

-- =========================================================================
-- 5. Stage D: Complete Unbroken ExecuteCommand -> CmndPower -> Drivers -> MMIO -> Return
-- =========================================================================

/-- Admitted local OFF commands routed end-to-end from `ExecuteCommand` (`0x42006ef0`)
through `CmndPower` -> all 41 compiled drivers + 48 enabled compiled sensors -> compiled
GPIO MMIO -> compiled `ResponseData`/`ResponseLength` -> caller return. -/
inductive OffCmd where
  | power1_OFF     -- "Power1 OFF", src = 0
  | power_OFF      -- "Power OFF",  src = 0 (omitted index -> Relay1)
  | power0_OFF     -- "Power0 OFF", src = 0 (all relays -> Relay1)
  | power1_0       -- "Power1 0",   src = 0 (numeric payload)
  | power_0        -- "Power 0",    src = 0 (omitted index + numeric)
  | power0_0       -- "Power0 0",   src = 0 (all relays + numeric)
  | power1_mixed   -- "pOwEr1 oFf", src = 0 (mixed ASCII case)
  | power1_Close   -- "Power1 Close", src = 0 (last state-0 synonym in kStateText)
  | power1_aligned -- "Power1    OFF", src = 0 (4-space aligned: ZERO unaligned loads!)
  | power1_mqtt    -- "Power1 OFF", src = 1 (SRC_MQTT via compiled ShowSource)
  deriving DecidableEq, Repr

def OffCmd.text : OffCmd → String
  | .power1_OFF => "Power1 OFF"
  | .power_OFF => "Power OFF"
  | .power0_OFF => "Power0 OFF"
  | .power1_0 => "Power1 0"
  | .power_0 => "Power 0"
  | .power0_0 => "Power0 0"
  | .power1_mixed => "pOwEr1 oFf"
  | .power1_Close => "Power1 Close"
  | .power1_aligned => "Power1    OFF"
  | .power1_mqtt => "Power1 OFF"

def OffCmd.src : OffCmd → Nat
  | .power1_mqtt => 1
  | _ => 0

def OffCmd.index0 : OffCmd → Bool
  | .power0_OFF | .power0_0 => true
  | _ => false

def OffCmd.frontSteps : OffCmd → Nat
  | .power1_OFF => 1871
  | .power_OFF => 1780
  | .power0_OFF => 1882
  | .power1_0 => 3758
  | .power_0 => 3667
  | .power0_0 => 3769
  | .power1_mixed => 1868
  | .power1_Close => 2483
  | .power1_aligned => 1910
  | .power1_mqtt => 1970

def frontMem (cmd : OffCmd) : List (Nat × SByte) :=
  let sp0 := spExec cmd.index0
  bytesLit (sp0 - 768) (List.replicate 768 0) ++
  bytesLit reqAddr (cmd.text.toList.map Char.toNat ++ [0, 0, 0, 0]) ++
  bytesLit heapAddr (List.replicate 64 0) ++
  bytesLit 0x3fc8fa34 (List.replicate 28 0xff) ++
  wordLit 0x3fc9ba48 settings ++
  wordLit (globalBase + 8) 0 ++ wordLit (globalBase + 0x8c) 0 ++
  byteLit (globalBase + 0x181) 0 ++ byteLit (globalBase + 0x182) 0 ++
  byteLit (globalBase + 0x1a6) 0 ++ byteLit (globalBase + 0x1b1) 1 ++
  bytesLit (globalBase + 0x1c0) (List.replicate 15 0 ++ [0x80]) ++
  wordLit (settings + 0x10) 0 ++ wordLit (settings + 0x2f8) 0 ++
  wordLit (settings + 0x2fc) 0 ++ wordLit (settings + 0x3a0) 0 ++
  wordLit (settings + 0xef8) 0 ++ wordLit (settings + 0xf9c) 0 ++
  frontDromBytes

def frontInit (cmd : OffCmd) : SymState :=
  { pc := .lit 0x42006ef0
    regs := initCalleeRegs (spExec cmd.index0) reqAddr cmd.src 0
    mem := MemTree.ofList (frontMem cmd)
    dirty := .empty }

def clobberGlobalAddrs : List Nat :=
  [globalBase + 8, globalBase + 9, globalBase + 10, globalBase + 11,
   globalBase + 0x8c, globalBase + 0x8d, globalBase + 0x8e, globalBase + 0x8f,
   globalBase + 0x181, globalBase + 0x182, globalBase + 0x1a6, globalBase + 0x1b1]

def afterCmnd (index0 : Bool) (st : SymState) : SymState :=
  let sp0 := spExec index0
  { pc := .lit 0x4200151c
    regs := RegTree.ofFn fun r =>
      match r.val with
      | 0 => .lit 0 | 2 => st.rd 2 | 3 => st.rd 3 | 8 => st.rd 8 | 9 => st.rd 9
      | 18 => st.rd 18 | 19 => st.rd 19 | 20 => st.rd 20 | 21 => st.rd 21
      | 22 => st.rd 22 | 23 => st.rd 23 | 24 => st.rd 24 | 25 => st.rd 25
      | 26 => st.rd 26 | 27 => st.rd 27
      | _ => .unk
    mem := MemTree.putList
             (MemTree.putList
               (st.mem.putList (unkRegion (sp0 - 768) (spCmd index0 - (sp0 - 768))))
               (unkRegion 0x3fc8fa34 28))
             (clobberGlobalAddrs.map (·, .unk))
    dirty := .empty }

def frontDirtyOk (index0 : Bool) (a : Nat) : Bool :=
  let sp0 := spExec index0
  (sp0 - 768 ≤ a && a < sp0) ||
  (heapAddr ≤ a && a < heapAddr + 64) ||
  (0x3fc8fa34 ≤ a && a < 0x3fc8fa50) ||
  (globalBase + 0x8c ≤ a && a < globalBase + 0x90) ||
  (globalBase + 0x181 ≤ a && a < globalBase + 0x183)

def frontUnwindCheck (u : Nat → Bool) (cmd : OffCmd) : Bool :=
  let idx0 := cmd.index0
  match symTsRunWith u cmd.frontSteps (frontInit cmd) with
  | none => false
  | some stF =>
    decide (stF.gpio = some []) && stF.pc == .lit 0x420016ba &&
    stF.rd 1 == .lit 0x4200151c &&
    stF.rd 2 == .lit (spCmd idx0) &&
    stF.rd 3 == .lit gpVal &&
    stF.mem.get 0x3fc8fa36 == some (.lit (C3.tx 7)) &&
    stF.mem.get 0x3fc8fa37 == some (.lit (C3.tx 0)) &&
    stF.mem.get 0x3fc8fa38 == some (.lit (C3.tx (if idx0 then 0 else 1))) &&
    stF.mem.get 0x3fc8fa39 == some (.lit (C3.tx 0)) &&
    stF.mem.get 0x3fc8fa3a == some (.lit (C3.tx 0)) &&
    stF.mem.get 0x3fc8fa3b == some (.lit (C3.tx 0)) &&
    stF.mem.get 0x3fc8fa40 == some (.lit (C3.tx 0)) &&
    stF.mem.get 0x3fc8fa41 == some (.lit (C3.tx 0)) &&
    stF.mem.get 0x3fc8fa42 == some (.lit (C3.tx 0)) &&
    stF.mem.get 0x3fc8fa43 == some (.lit (C3.tx 0)) &&
    stF.mem.get (globalBase + 0x8c) == some (.lit (C3.tx 0)) &&
    stF.mem.get (globalBase + 0x8d) == some (.lit (C3.tx 0)) &&
    stF.mem.get (globalBase + 0x8e) == some (.lit (C3.tx 0)) &&
    stF.mem.get (globalBase + 0x8f) == some (.lit (C3.tx 0)) &&
    stF.dirty.all (fun a _ => frontDirtyOk idx0 a) &&
    stF.mem.all (fun a _ =>
      !(spDrv - 400 ≤ a && a < spExec idx0 - 768) &&
      (!(globalBase ≤ a && a < globalBase + 0x1c0) || clobberGlobalAddrs.contains a) &&
      !(gpioW1TS ≤ a && a < gpioW1TS + 4) && !(gpioW1TC ≤ a && a < gpioW1TC + 4) &&
      !(systemEventsAddr ≤ a && a < systemEventsAddr + 4) && a != energySteadyCounterAddr) &&
    match symTsRunWith u 94 (afterCmnd idx0 stF) with
    | none => false
    | some stU =>
      decide (stU.gpio = some []) && stU.pc == .sym 1 &&
      stU.rd 2 == .lit (spExec idx0) &&
      stU.rd 3 == .lit gpVal &&
      stU.rd 8 == .sym 8 && stU.rd 9 == .sym 9 &&
      stU.rd 18 == .sym 18 && stU.rd 19 == .sym 19 &&
      stU.rd 20 == .sym 20 && stU.rd 21 == .sym 21 &&
      stU.rd 22 == .sym 22 && stU.rd 23 == .sym 23 &&
      stU.rd 24 == .sym 24 && stU.rd 25 == .sym 25 &&
      stU.rd 26 == .sym 26 && stU.rd 27 == .sym 27 &&
      stU.dirty.all fun a _ =>
        !(gpioW1TS ≤ a && a < gpioW1TS + 4) && !(gpioW1TC ≤ a && a < gpioW1TC + 4) &&
        !(globalBase + 0xb4 ≤ a && a < globalBase + 0xb8)

theorem frontUnwind_all_10_check (cmd : OffCmd) :
    frontUnwindCheck unalignedStrcmp cmd = true := by
  cases cmd <;> decide +kernel

theorem frontUnwind_aligned_noUnaligned_check :
    frontUnwindCheck noUnaligned .power1_aligned = true := by
  decide +kernel

def completeOffSteps (cmd : OffCmd) (wasOn inverted : Bool) (pos : NormalPos) (energyOn : Bool) : Nat :=
  cmd.frontSteps + cmndOffSteps cmd.index0 wasOn inverted pos energyOn + 94

private theorem tsStepWith_preserves {u : Nat → Bool} {b b' : C3.Board}
    (h : tsStepWith u b = some b') :
    b'.regions = b.regions ∧ (∀ a, (C3.byteAt b a).isSome = true → (C3.byteAt b' a).isSome = true) := by
  unfold tsStepWith at h
  by_cases h0 : (b.cpu.pc == 0x40000830) = true
  · simp only [h0, ↓reduceIte, lshrdi3Step, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact ⟨rfl, fun _ ha => ha⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h1 : (b.cpu.pc == 0x40000374) = true
    · simp only [h1, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, _, _, _, rfl⟩ := h; exact ⟨rfl, fun _ ha => ha⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : (b.cpu.pc == 0x400003f0) = true
      · simp only [h2, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at h
        obtain ⟨_, _, _, _, _, _, b1, hwl, rfl⟩ := h; simpa [C3.byteAt] using boardWriteList_preserves hwl
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h3 : (b.cpu.pc == 0x40000408) = true
        · simp only [h3, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq] at h
          obtain ⟨_, _, _, _, rfl⟩ := h; exact ⟨rfl, fun _ ha => ha⟩
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h4 : (b.cpu.pc == 0x40000378) = true
          · simp only [h4, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.pure_def, Option.some.injEq] at h
            obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact ⟨rfl, fun _ ha => ha⟩
          · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
            by_cases h5 : (b.cpu.pc == 0x40000354) = true
            · simp only [h5, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
                Option.pure_def, Option.some.injEq] at h
              obtain ⟨_, _, _, _, b1, hwl, rfl⟩ := h; simpa [C3.byteAt] using boardWriteList_preserves hwl
            · simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
              by_cases h6 : (b.cpu.pc == 0x40000448) = true
              · simp only [h6, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
                  Option.pure_def, Option.some.injEq] at h
                obtain ⟨_, _, _, _, b1, hwl, rfl⟩ := h; simpa [C3.byteAt] using boardWriteList_preserves hwl
              · simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
                by_cases h7 : (b.cpu.pc == 0x4038aaa2) = true
                · simp only [h7, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
                    Option.pure_def, Option.some.injEq] at h
                  obtain ⟨_, _, rfl⟩ := h; exact ⟨rfl, fun _ ha => ha⟩
                · simp only [h7, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases h8 : (b.cpu.pc == 0x4200068a) = true
                  · simp only [h8, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
                      Option.pure_def, Option.some.injEq] at h
                    obtain ⟨_, _, rfl⟩ := h; exact ⟨rfl, fun _ ha => ha⟩
                  · simp only [h8, Bool.false_eq_true, ↓reduceIte] at h
                    by_cases h9 : (b.cpu.pc == 0x4201110e) = true
                    · simp only [h9, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
                        Option.pure_def, Option.some.injEq] at h
                      obtain ⟨_, _, _, _, b1, hwl, rfl⟩ := h; simpa [C3.byteAt] using boardWriteList_preserves hwl
                    · simp only [h9, Bool.false_eq_true, ↓reduceIte] at h
                      by_cases h10 : (b.cpu.pc == 0x420ad076) = true
                      · simp only [h10, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
                          Option.pure_def, Option.some.injEq] at h
                        obtain ⟨_, _, _, _, _, _, b1, hwl, rfl⟩ := h; simpa [C3.byteAt] using boardWriteList_preserves hwl
                      · simp only [h10, Bool.false_eq_true, ↓reduceIte] at h
                        by_cases h11 : zeroServicePcs.contains b.cpu.pc = true
                        · simp only [h11, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
                            Option.pure_def, Option.some.injEq] at h
                          obtain ⟨_, _, rfl⟩ := h; exact ⟨rfl, fun _ ha => ha⟩
                        · simp only [h11, Bool.false_eq_true, ↓reduceIte] at h
                          exact boardStep_preserves h

private theorem tsRunWith_preserves {u : Nat → Bool} {n : Nat} {b0 b1 : C3.Board}
    (h : tsRunWith u n b0 = some b1) :
    b1.regions = b0.regions ∧ (∀ a, (C3.byteAt b0 a).isSome = true → (C3.byteAt b1 a).isSome = true) := by
  induction n generalizing b0 with
  | zero => simp [tsRunWith] at h; subst h; exact ⟨rfl, fun _ ha => ha⟩
  | succ n ih =>
    simp only [tsRunWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨bm, h1, h2⟩ := h
    obtain ⟨hr1, hd1⟩ := tsStepWith_preserves h1
    obtain ⟨hr2, hd2⟩ := ih h2
    exact ⟨hr2.trans hr1, fun a ha => hd2 a (hd1 a ha)⟩

private theorem frontDirty_disjoint_cmnd (index0 wasOn inverted : Bool) (pos : NormalPos) :
    (MemTree.ofList (cmndBaseMem index0 wasOn inverted pos.val 0)).all (fun a v =>
      (v == .unk) ||
      (0x3fc8fa34 ≤ a && a < 0x3fc8fa50) ||
      (globalBase + 0x8c ≤ a && a < globalBase + 0x90) ||
      !frontDirtyOk index0 a) = true := by
  apply MemTree.all_ofList
  cases index0 <;> cases wasOn <;> cases inverted <;> cases pos <;> decide +kernel

private theorem frontDirty_disjoint_xdrv (index0 energyOn : Bool) :
    (MemTree.ofList (xdrvMem spDrv energyOn)).all (fun a v =>
      (v == .unk) || !frontDirtyOk index0 a) = true := by
  apply MemTree.all_ofList
  cases index0 <;> cases energyOn <;> decide +kernel

private theorem frontDirty_disjoint_xsns (index0 energyOn : Bool) :
    (MemTree.ofList (xsnsMem spDrv energyOn)).all (fun a v =>
      (v == .unk) || !frontDirtyOk index0 a) = true := by
  apply MemTree.all_ofList
  cases index0 <;> cases energyOn <;> decide +kernel

private theorem frontDirty_disjoint_xdrv207 (index0 energyOn : Bool) :
    (MemTree.ofList (xdrvMem spCall energyOn)).all (fun a v =>
      (v == .unk) || !frontDirtyOk index0 a) = true := by
  apply MemTree.all_ofList
  cases index0 <;> cases energyOn <;> decide +kernel

private theorem afterCmnd_callee (index0 : Bool) (st : SymState) {r : Reg} (h : isCalleeReg r = true) :
    (afterCmnd index0 st).rd r = st.rd r := by
  have hm := isCalleeReg_mem h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem afterCmnd_nonCallee (index0 : Bool) (st : SymState) {r : Reg}
    (h0 : r ≠ 0) (h2 : r ≠ 2) (h3 : r ≠ 3)
    (hc : isCalleeReg r = false) :
    (afterCmnd index0 st).rd r = .unk := by
  rcases r with ⟨rv, hrv⟩
  simp only [SymState.rd, h0, ↓reduceIte, afterCmnd, RegTree.get_ofFn]
  split
  all_goals first | rfl | exact absurd rfl h0 | exact absurd rfl h2 | exact absurd rfl h3 | (exfalso; simp [isCalleeReg] at hc)

private theorem cmndBaseMem_unk_bounds (index0 wasOn inverted : Bool) (pos : NormalPos) :
    (MemTree.ofList (cmndBaseMem index0 wasOn inverted pos.val 0)).all
      (fun k v => !(v == .unk) || (spDrv - 400 ≤ k && k < spExec index0)) = true := by
  apply MemTree.all_ofList
  cases index0 <;> cases wasOn <;> cases inverted <;> cases pos <;> decide +kernel

private theorem cmndBaseMem_noSym (index0 wasOn inverted : Bool) (pos : NormalPos) :
    (MemTree.ofList (cmndBaseMem index0 wasOn inverted pos.val 0)).all
      (fun _ v => match v with | .sym _ _ => false | _ => true) = true := by
  apply MemTree.all_ofList
  cases index0 <;> cases wasOn <;> cases inverted <;> cases pos <;> decide +kernel

private theorem cmndBaseMem_mbox_cases (index0 wasOn inverted : Bool) (pos : NormalPos) :
    (MemTree.ofList (cmndBaseMem index0 wasOn inverted pos.val 0)).all
      (fun k v => !((0x3fc8fa34 ≤ k && k < 0x3fc8fa50) || (globalBase + 0x8c ≤ k && k < globalBase + 0x90)) ||
        (k == 0x3fc8fa36 && v == .lit (C3.tx 7)) ||
        (k == 0x3fc8fa37 && v == .lit (C3.tx 0)) ||
        (k == 0x3fc8fa38 && v == .lit (C3.tx (if index0 then 0 else 1))) ||
        (k == 0x3fc8fa39 && v == .lit (C3.tx 0)) ||
        (k == 0x3fc8fa3a && v == .lit (C3.tx 0)) ||
        (k == 0x3fc8fa3b && v == .lit (C3.tx 0)) ||
        (k == 0x3fc8fa40 && v == .lit (C3.tx 0)) ||
        (k == 0x3fc8fa41 && v == .lit (C3.tx 0)) ||
        (k == 0x3fc8fa42 && v == .lit (C3.tx 0)) ||
        (k == 0x3fc8fa43 && v == .lit (C3.tx 0)) ||
        (k == globalBase + 0x8c && v == .lit (C3.tx 0)) ||
        (k == globalBase + 0x8d && v == .lit (C3.tx 0)) ||
        (k == globalBase + 0x8e && v == .lit (C3.tx 0)) ||
        (k == globalBase + 0x8f && v == .lit (C3.tx 0))) = true := by
  apply MemTree.all_ofList
  cases index0 <;> cases wasOn <;> cases inverted <;> cases pos <;> decide +kernel

private theorem frontDirtyOk_mmio_false (index0 inverted : Bool) (i : Nat) (hi : i < 4) :
    frontDirtyOk index0 ((if inverted then gpioW1TC else gpioW1TS) + i) = false := by
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl <;> cases inverted <;> cases index0 <;> decide

private theorem c3load4_eq {b1 b2 : C3.Board} (hreg : b1.regions = b2.regions) {p : Nat}
    (heq : ∀ i < 4, C3.byteAt b1 (p + i) = C3.byteAt b2 (p + i)) :
    C3.load b1 p 4 = C3.load b2 p 4 := by
  have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
  have hbytes : (List.range 4).mapM (fun i => Option.map (fun x => x.val * 256 ^ i) (C3.byteAt b1 (p + i))) =
      (List.range 4).mapM (fun i => Option.map (fun x => x.val * 256 ^ i) (C3.byteAt b2 (p + i))) := by
    rw [hr4]
    simp only [List.mapM_cons, List.mapM_nil, heq 0 (by omega), heq 1 (by omega),
      heq 2 (by omega), heq 3 (by omega)]
  unfold C3.load
  simp only [C3.mapped, hreg]
  rw [hbytes]
  rfl

private theorem calleeRegs_of_matches {env : Nat → Nat} {b0 b : C3.Board} {st : SymState}
    (hm : Matches env b0 b st)
    (h8 : st.rd 8 = .sym 8) (h9 : st.rd 9 = .sym 9)
    (h18 : st.rd 18 = .sym 18) (h19 : st.rd 19 = .sym 19)
    (h20 : st.rd 20 = .sym 20) (h21 : st.rd 21 = .sym 21)
    (h22 : st.rd 22 = .sym 22) (h23 : st.rd 23 = .sym 23)
    (h24 : st.rd 24 = .sym 24) (h25 : st.rd 25 = .sym 25)
    (h26 : st.rd 26 = .sym 26) (h27 : st.rd 27 = .sym 27) :
    ∀ r ∈ ([8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List Reg),
      read b.cpu r = mask (env r.val) := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := hm.regs 8; rw [h8] at this; exact this
  · have := hm.regs 9; rw [h9] at this; exact this
  · have := hm.regs 18; rw [h18] at this; exact this
  · have := hm.regs 19; rw [h19] at this; exact this
  · have := hm.regs 20; rw [h20] at this; exact this
  · have := hm.regs 21; rw [h21] at this; exact this
  · have := hm.regs 22; rw [h22] at this; exact this
  · have := hm.regs 23; rw [h23] at this; exact this
  · have := hm.regs 24; rw [h24] at this; exact this
  · have := hm.regs 25; rw [h25] at this; exact this
  · have := hm.regs 26; rw [h26] at this; exact this
  · have := hm.regs 27; rw [h27] at this; exact this

private theorem ite_pick {α : Type} (b : Bool) (x y : α) {P : α → Prop} (hx : P x) (hy : P y) :
    P (if b then x else y) := by cases b <;> assumption

private theorem executeCommand_of_check {u : Nat → Bool}
    (hu_spec : ∀ pc, u pc = true → pc = 0x4038ae74)
    (cmd : OffCmd) (wasOn inverted : Bool) (pos : NormalPos) (energyOn : Bool)
    (hfu : frontUnwindCheck u cmd = true)
    {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hfront : Matches env b0 b0 (frontInit cmd))
    (hcmndMem : ∀ a sb, (MemTree.ofList (cmndBaseMem cmd.index0 wasOn inverted pos.val 0)).get a = some sb →
      ¬(0x3fc8fa34 ≤ a ∧ a < 0x3fc8fa50) →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_)
    (hstack : ∀ a, spDrv - 400 ≤ a → a < spExec cmd.index0 → ∃ by_, C3.byteAt b0 a = some by_)
    (hxdrv27 : ∀ a sb, (MemTree.ofList (xdrvMem spDrv energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_)
    (hxsns27 : ∀ a sb, (MemTree.ofList (xsnsMem spDrv energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_)
    (hxdrv207 : ∀ a sb, (MemTree.ofList (xdrvMem spCall energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_) :
    let targetReg := if inverted then gpioW1TS else gpioW1TC
    let otherReg := if inverted then gpioW1TC else gpioW1TS
    ∃ b1, tsRunWith u (completeOffSteps cmd wasOn inverted pos energyOn) b0 = some b1 ∧
      b1.cpu.halted = false ∧ b1.cpu.trap = none ∧
      b1.cpu.pc = mask (env 1) ∧
      read b1.cpu 2 = mask (spExec cmd.index0) ∧
      read b1.cpu 3 = mask gpVal ∧
      (∀ r ∈ ([8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List Reg),
        read b1.cpu r = mask (env r.val)) ∧
      gpioTrace b1 = gpioTrace b0 ++ [.store targetReg 4 0x20] ∧
      C3.load b1 targetReg 4 = some 0x20 ∧
      C3.load b1 (globalBase + 0xb4) 4 = some 0 ∧
      (∀ i < 4, C3.byteAt b1 (otherReg + i) = C3.byteAt b0 (otherReg + i)) := by
  dsimp only
  unfold frontUnwindCheck at hfu
  cases hrunF : symTsRunWith u cmd.frontSteps (frontInit cmd) with
  | none => rw [hrunF] at hfu; simp at hfu
  | some stF =>
    rw [hrunF] at hfu
    simp only [Bool.and_eq_true] at hfu
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgpioF, hpcF⟩, hraF⟩, hspF⟩, hgpF⟩, hm36⟩, hm37⟩, hm38⟩, hm39⟩, hm3a⟩, hm3b⟩,
      hm40⟩, hm41⟩, hm42⟩, hm43⟩, hg8c⟩, hg8d⟩, hg8e⟩, hg8f⟩, hdirtyF⟩, hmemFno⟩, hrestF⟩ := hfu
    cases hrunU : symTsRunWith u 94 (afterCmnd cmd.index0 stF) with
    | none => rw [hrunU] at hrestF; simp at hrestF
    | some stU =>
      rw [hrunU] at hrestF
      -- 1. Front-end (`ExecuteCommand` -> `CmndPower`)
      obtain ⟨bF, htsF, hmF⟩ := symTsRunWith_sound hperm heven hfront hrunF
      have hframeF : ∀ a, frontDirtyOk cmd.index0 a = false → C3.byteAt bF a = C3.byteAt b0 a := by
        intro a hna; apply hmF.frame
        cases hlu : stF.dirty.get a with
        | none => rfl
        | some sb => have := MemTree.all_get hdirtyF hlu; rw [hna] at this; contradiction
      have hpermF : PermOk bF tsPerm := by
        intro p n w hp; obtain ⟨hne, hm_⟩ := hperm p n w hp
        exact ⟨hne, by simp only [C3.mapped, hmF.regions]; exact hm_⟩
      -- Helper: any stack byte in [spDrv - 400, spExec) is defined on bF
      have hstackBF : ∀ a, spDrv - 400 ≤ a → a < spExec cmd.index0 → ∃ by_, C3.byteAt bF a = some by_ := by
        intro a hlo hhi
        cases hlu : stF.dirty.get a with
        | some sb => obtain ⟨by_, hby, _⟩ := hmF.mem a sb (hmF.dirtyMem a sb hlu); exact ⟨by_, hby⟩
        | none => obtain ⟨by0, hby0⟩ := hstack a hlo hhi; exact ⟨by0, by rw [hmF.frame a hlu]; exact hby0⟩
      -- 2. Middle (`cmndPower_off_complete` with ALL 41 Xdrv + ALL 48 Xsns + compiled GPIO MMIO!)
      let envC : Nat → Nat := fun id => if id == 1 then 0x4200151c else read bF.cpu ⟨id % 32, Nat.mod_lt _ (by decide)⟩
      have hevenC : SymEven envC := by simp [SymEven, envC, mask, modulus]
      have hinitC : Matches envC bF bF (cmndInit cmd.index0 wasOn inverted pos.val 0) := by
        apply Matches.init hmF.halted hmF.trap (by have := hmF.pc; rw [eq_of_beq hpcF] at this; exact this)
        · intro r
          by_cases h0 : r = 0
          · subst h0; simp [SymState.rd, SVal.ok, Machine.RiscV.read, mask]
          by_cases h1 : r = 1
          · subst h1; change SVal.ok envC (read bF.cpu 1) (.sym 1)
            have := hmF.regs 1; rw [eq_of_beq hraF] at this; simpa [envC, SVal.ok] using this
          by_cases h2 : r = 2
          · subst h2; change SVal.ok envC (read bF.cpu 2) (.lit (spCmd cmd.index0))
            have := hmF.regs 2; rw [eq_of_beq hspF] at this; exact this
          by_cases h3 : r = 3
          · subst h3; change SVal.ok envC (read bF.cpu 3) (.lit gpVal)
            have := hmF.regs 3; rw [eq_of_beq hgpF] at this; exact this
          cases hc : isCalleeReg r with
          | true =>
            simp only [SymState.rd, h0, ↓reduceIte, cmndInit]
            rw [initCalleeRegs0_callee _ hc]
            have hne1 := isCalleeReg_ne1 hc
            have hmod : (⟨r.val % 32, Nat.mod_lt _ (by decide)⟩ : Reg) = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
            simpa [envC, SVal.ok, hne1, hmod] using (mask_read bF.cpu r).symm
          | false =>
            simp only [SymState.rd, h0, ↓reduceIte, cmndInit]
            rw [initCalleeRegs0_nonCallee _ h0 h1 h2 h3 hc]; trivial
        · intro a sb hget
          dsimp only [cmndInit] at hget
          have hdisj := MemTree.all_get (frontDirty_disjoint_cmnd cmd.index0 wasOn inverted pos) hget
          cases sb with
          | unk =>
            have haBounds : spDrv - 400 ≤ a ∧ a < spExec cmd.index0 := by
              have := MemTree.all_get (cmndBaseMem_unk_bounds cmd.index0 wasOn inverted pos) hget
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
              exact this.resolve_left (by decide)
            obtain ⟨byF, hbyF⟩ := hstackBF a haBounds.1 haBounds.2
            exact ⟨byF, hbyF, trivial⟩
          | sym _ _ =>
            have := MemTree.all_get (cmndBaseMem_noSym cmd.index0 wasOn inverted pos) hget; simp at this
          | lit x =>
            simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, reduceCtorEq, false_or] at hdisj
            rcases hdisj with (hmbox | hg8cRange) | hnaF
            · have hcomb : ((0x3fc8fa34 ≤ a && a < 0x3fc8fa50) || (globalBase + 0x8c ≤ a && a < globalBase + 0x90)) = true := by
                simp [hmbox]
              have hv := MemTree.all_get (cmndBaseMem_mbox_cases cmd.index0 wasOn inverted pos) hget
              rw [hcomb] at hv
              simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
                beq_iff_eq, SByte.lit.injEq] at hv
              rcases hv with (((((((((((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
              · exact hmF.mem _ _ (eq_of_beq hm36)
              · exact hmF.mem _ _ (eq_of_beq hm37)
              · exact hmF.mem _ _ (eq_of_beq hm38)
              · exact hmF.mem _ _ (eq_of_beq hm39)
              · exact hmF.mem _ _ (eq_of_beq hm3a)
              · exact hmF.mem _ _ (eq_of_beq hm3b)
              · exact hmF.mem _ _ (eq_of_beq hm40)
              · exact hmF.mem _ _ (eq_of_beq hm41)
              · exact hmF.mem _ _ (eq_of_beq hm42)
              · exact hmF.mem _ _ (eq_of_beq hm43)
              · exact hmF.mem _ _ (eq_of_beq hg8c)
              · exact hmF.mem _ _ (eq_of_beq hg8d)
              · exact hmF.mem _ _ (eq_of_beq hg8e)
              · exact hmF.mem _ _ (eq_of_beq hg8f)
            · have hcomb : ((0x3fc8fa34 ≤ a && a < 0x3fc8fa50) || (globalBase + 0x8c ≤ a && a < globalBase + 0x90)) = true := by
                simp [hg8cRange]
              have hv := MemTree.all_get (cmndBaseMem_mbox_cases cmd.index0 wasOn inverted pos) hget
              rw [hcomb] at hv
              simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
                beq_iff_eq, SByte.lit.injEq] at hv
              rcases hv with (((((((((((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
              · exact hmF.mem _ _ (eq_of_beq hm36)
              · exact hmF.mem _ _ (eq_of_beq hm37)
              · exact hmF.mem _ _ (eq_of_beq hm38)
              · exact hmF.mem _ _ (eq_of_beq hm39)
              · exact hmF.mem _ _ (eq_of_beq hm3a)
              · exact hmF.mem _ _ (eq_of_beq hm3b)
              · exact hmF.mem _ _ (eq_of_beq hm40)
              · exact hmF.mem _ _ (eq_of_beq hm41)
              · exact hmF.mem _ _ (eq_of_beq hm42)
              · exact hmF.mem _ _ (eq_of_beq hm43)
              · exact hmF.mem _ _ (eq_of_beq hg8c)
              · exact hmF.mem _ _ (eq_of_beq hg8d)
              · exact hmF.mem _ _ (eq_of_beq hg8e)
              · exact hmF.mem _ _ (eq_of_beq hg8f)
            · have hnaMbox : ¬(0x3fc8fa34 ≤ a ∧ a < 0x3fc8fa50) := by
                intro h; have : frontDirtyOk cmd.index0 a = true := by
                  unfold frontDirtyOk; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                  exact Or.inl (Or.inl (Or.inr h))
                rw [this] at hnaF; exact Bool.noConfusion hnaF
              obtain ⟨by0, hby0, hok0⟩ := hcmndMem a (.lit x) hget hnaMbox
              exact ⟨by0, by rw [hframeF a hnaF]; exact hby0, hok0⟩
        · rfl
      -- Transfer driver/sensor mem assumptions from b0 to bF
      have hdefF := (tsRunWith_preserves htsF).2
      have hxdrv27F : ∀ a sb, (MemTree.ofList (xdrvMem spDrv energyOn)).get a = some sb →
          ∃ by_, C3.byteAt bF a = some by_ ∧ sb.ok envC by_ := by
        intro a sb hget
        have hdisj := MemTree.all_get (frontDirty_disjoint_xdrv cmd.index0 energyOn) hget
        obtain ⟨by0, hby0, hok0⟩ := hxdrv27 a sb hget
        cases sb with
        | unk =>
          have his := hdefF a (by simp [hby0])
          cases hba : C3.byteAt bF a with
          | none => simp [hba] at his
          | some byF => exact ⟨byF, rfl, trivial⟩
        | lit x =>
          simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, reduceCtorEq, false_or] at hdisj
          exact ⟨by0, by rw [hframeF a hdisj]; exact hby0, hok0⟩
        | sym _ _ =>
          have hnosym : (MemTree.ofList (xdrvMem spDrv energyOn)).all
              (fun _ v => match v with | .sym _ _ => false | _ => true) = true := by
            apply MemTree.all_ofList; cases energyOn <;> decide +kernel
          have := MemTree.all_get hnosym hget; simp at this
      have hxsns27F : ∀ a sb, (MemTree.ofList (xsnsMem spDrv energyOn)).get a = some sb →
          ∃ by_, C3.byteAt bF a = some by_ ∧ sb.ok envC by_ := by
        intro a sb hget
        have hdisj := MemTree.all_get (frontDirty_disjoint_xsns cmd.index0 energyOn) hget
        obtain ⟨by0, hby0, hok0⟩ := hxsns27 a sb hget
        cases sb with
        | unk =>
          have his := hdefF a (by simp [hby0])
          cases hba : C3.byteAt bF a with
          | none => simp [hba] at his
          | some byF => exact ⟨byF, rfl, trivial⟩
        | lit x =>
          simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, reduceCtorEq, false_or] at hdisj
          exact ⟨by0, by rw [hframeF a hdisj]; exact hby0, hok0⟩
        | sym _ _ =>
          have hnosym : (MemTree.ofList (xsnsMem spDrv energyOn)).all
              (fun _ v => match v with | .sym _ _ => false | _ => true) = true := by
            apply MemTree.all_ofList; cases energyOn <;> decide +kernel
          have := MemTree.all_get hnosym hget; simp at this
      have hxdrv207F : ∀ a sb, (MemTree.ofList (xdrvMem spCall energyOn)).get a = some sb →
          ∃ by_, C3.byteAt bF a = some by_ ∧ sb.ok envC by_ := by
        intro a sb hget
        have hdisj := MemTree.all_get (frontDirty_disjoint_xdrv207 cmd.index0 energyOn) hget
        obtain ⟨by0, hby0, hok0⟩ := hxdrv207 a sb hget
        cases sb with
        | unk =>
          have his := hdefF a (by simp [hby0])
          cases hba : C3.byteAt bF a with
          | none => simp [hba] at his
          | some byF => exact ⟨byF, rfl, trivial⟩
        | lit x =>
          simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, reduceCtorEq, false_or] at hdisj
          exact ⟨by0, by rw [hframeF a hdisj]; exact hby0, hok0⟩
        | sym _ _ =>
          have hnosym : (MemTree.ofList (xdrvMem spCall energyOn)).all
              (fun _ v => match v with | .sym _ _ => false | _ => true) = true := by
            apply MemTree.all_ofList; cases energyOn <;> decide +kernel
          have := MemTree.all_get hnosym hget; simp at this
      obtain ⟨bC, htsC, hhC, htC, hpcC, hr2C, hr3C, hcalC, htraceC, hldTgtC, hldPwrC, hothC, hframeC⟩ :=
        cmndPower_off_complete hu_spec cmd.index0 wasOn inverted pos energyOn hpermF hevenC hinitC
          (fun a hlo hhi => hstackBF a hlo (by
            simp only [spExec, spCmd, spCall] at hhi ⊢
            cases cmd.index0 <;> simp only [↓reduceIte, Bool.false_eq_true] at hhi ⊢ <;> omega))
          hxdrv27F hxsns27F hxdrv207F
      obtain ⟨hregC_, hdefC⟩ := tsRunWith_preserves htsC
      have hregC : bC.regions = b0.regions := hregC_.trans hmF.regions
      have hpermC : PermOk bC tsPerm := by
        intro p n w hp; obtain ⟨hne, hm_⟩ := hperm p n w hp
        exact ⟨hne, by simp only [C3.mapped, hregC]; exact hm_⟩
      -- 3. Unwind (`0x4200151c` -> compiled `ResponseData`/`ResponseLength` -> caller return `mask (env 1)`)
      have hinitU : Matches env bC bC (afterCmnd cmd.index0 stF) := by
        apply Matches.init hhC htC (by simpa [SPC.ok, afterCmnd, envC, mask, modulus] using hpcC)
        · intro r
          by_cases h0 : r = 0
          · subst h0; simp [SymState.rd, SVal.ok, Machine.RiscV.read, mask]
          by_cases h2 : r = 2
          · subst h2; change SVal.ok env (read bC.cpu 2) (stF.rd 2); rw [eq_of_beq hspF]; exact hr2C
          by_cases h3 : r = 3
          · subst h3; change SVal.ok env (read bC.cpu 3) (stF.rd 3); rw [eq_of_beq hgpF]; exact hr3C
          cases hc : isCalleeReg r with
          | true =>
            rw [afterCmnd_callee _ _ hc]
            have hne1 := isCalleeReg_ne1 hc
            have hmod : (⟨r.val % 32, Nat.mod_lt _ (by decide)⟩ : Reg) = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
            have heq : read bC.cpu r = read bF.cpu r := by
              have h := hcalC r (isCalleeReg_mem hc)
              simpa [envC, hne1, hmod, mask_read] using h
            rw [heq]; exact hmF.regs r
          | false =>
            rw [afterCmnd_nonCallee _ _ h0 h2 h3 hc]; trivial
        · intro a sb hget
          simp only [afterCmnd, MemTree.get_putList] at hget
          cases hlu0 : (clobberGlobalAddrs.map (·, SByte.unk)).reverse.lookup a with
          | some sb0 =>
            rw [hlu0] at hget; simp only [Option.orElse_some, Option.some.injEq] at hget; subst hget
            have hmemG : (a, sb0) ∈ (clobberGlobalAddrs.map (·, SByte.unk)).reverse := by
              have : ∀ (xs : List (Nat × SByte)), xs.lookup a = some sb0 → (a, sb0) ∈ xs := by
                intro xs; induction xs with
                | nil => simp [List.lookup]
                | cons hd tl ih =>
                  rcases hd with ⟨k, v⟩; simp only [List.lookup]
                  by_cases h : (a == k) = true
                  · have := eq_of_beq h; subst this; simp only [h, Option.some.injEq]
                    rintro rfl; exact List.mem_cons_self ..
                  · have hf := Bool.eq_false_iff.mpr h; simp only [hf]
                    intro htl; exact List.mem_cons_of_mem _ (ih htl)
              exact this _ hlu0
            rw [List.mem_reverse, List.mem_map] at hmemG
            obtain ⟨k, hk, hkeq⟩ := hmemG
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkeq
            have hdef0 : (C3.byteAt b0 k).isSome = true := by
              have hall : clobberGlobalAddrs.all (fun p => ((MemTree.ofList (frontMem cmd)).get p).isSome) = true := by
                cases cmd <;> decide +kernel
              have h := List.all_eq_true.mp hall k hk
              cases hg : (MemTree.ofList (frontMem cmd)).get k with
              | none => simp [hg] at h
              | some s0 => obtain ⟨by0, hby0, _⟩ := hfront.mem k s0 (by dsimp only [frontInit]; exact hg); simp [hby0]
            have hdefC_ := hdefC k ((tsRunWith_preserves htsF).2 k hdef0)
            cases hba : C3.byteAt bC k with
            | none => simp [hba] at hdefC_
            | some byC => exact ⟨byC, rfl, trivial⟩
          | none =>
            rw [hlu0] at hget; simp only [Option.orElse_none] at hget
            have hnotClobG : clobberGlobalAddrs.contains a = false := by
              cases hc : clobberGlobalAddrs.contains a with
              | false => rfl
              | true =>
                exfalso
                have hmem := List.elem_iff.mp hc
                have hmem2 : (a, SByte.unk) ∈ (clobberGlobalAddrs.map (·, SByte.unk)).reverse :=
                  List.mem_reverse.mpr (List.mem_map.mpr ⟨a, hmem, rfl⟩)
                have hsome : ∀ (xs : List (Nat × SByte)), (a, SByte.unk) ∈ xs → xs.lookup a ≠ none := by
                  intro xs; induction xs with
                  | nil => simp
                  | cons hd tl ih =>
                    rcases hd with ⟨k, v⟩; simp only [List.mem_cons, Prod.mk.injEq, List.lookup]
                    rintro (⟨rfl, rfl⟩ | htl)
                    · simp
                    · by_cases h : (a == k) = true
                      · simp [h]
                      · simp [h, ih htl]
                exact hsome _ hmem2 hlu0
            cases hlu1 : (unkRegion 0x3fc8fa34 28).reverse.lookup a with
            | some sb1 =>
              rw [hlu1] at hget; simp only [Option.orElse_some, Option.some.injEq] at hget; subst hget
              have hunk := unkRegion_val _ _ _ _ hlu1; subst hunk
              have ha := (unkRegion_lookup 0x3fc8fa34 28 a).mp (by simp [hlu1])
              have hdef0 : (C3.byteAt b0 a).isSome = true := by
                have hmbMem : (MemTree.ofList (frontMem cmd)).get a ≠ none := by
                  have hall : (List.range 28).all (fun i => ((MemTree.ofList (frontMem cmd)).get (0x3fc8fa34 + i)).isSome) = true := by
                    cases cmd <;> decide +kernel
                  have h := List.all_eq_true.mp hall (a - 0x3fc8fa34) (List.mem_range.mpr (by omega))
                  have haeq : 0x3fc8fa34 + (a - 0x3fc8fa34) = a := by omega
                  rw [haeq] at h; exact Option.isSome_iff_ne_none.mp h
                cases hg : (MemTree.ofList (frontMem cmd)).get a with
                | none => exact absurd hg hmbMem
                | some s0 => obtain ⟨by0, hby0, _⟩ := hfront.mem a s0 (by dsimp only [frontInit]; exact hg); simp [hby0]
              have hdefC_ := hdefC a ((tsRunWith_preserves htsF).2 a hdef0)
              cases hba : C3.byteAt bC a with
              | none => simp [hba] at hdefC_
              | some byC => exact ⟨byC, rfl, trivial⟩
            | none =>
              rw [hlu1] at hget; simp only [Option.orElse_none] at hget
              cases hlu2 : (unkRegion (spExec cmd.index0 - 768) (spCmd cmd.index0 - (spExec cmd.index0 - 768))).reverse.lookup a with
              | some sb2 =>
                rw [hlu2] at hget; simp only [Option.orElse_some, Option.some.injEq] at hget; subst hget
                have hunk := unkRegion_val _ _ _ _ hlu2; subst hunk
                have ha := (unkRegion_lookup (spExec cmd.index0 - 768) (spCmd cmd.index0 - (spExec cmd.index0 - 768)) a).mp (by simp [hlu2])
                obtain ⟨byF, hbyF⟩ := hstackBF a
                  (by simp only [spDrv, spCall, spExec, spCmd] at ha ⊢; cases hidx : cmd.index0 <;> simp only [hidx, ↓reduceIte, Bool.false_eq_true] at ha ⊢ <;> omega)
                  (by simp only [spExec, spCmd] at ha ⊢; cases hidx : cmd.index0 <;> simp only [hidx, ↓reduceIte, Bool.false_eq_true] at ha ⊢ <;> omega)
                have hdefC_ := hdefC a (by simp [hbyF])
                cases hba : C3.byteAt bC a with
                | none => simp [hba] at hdefC_
                | some byC => exact ⟨byC, rfl, trivial⟩
              | none =>
                rw [hlu2] at hget; simp only [Option.orElse_none] at hget
                have hnaMbox : ¬(0x3fc8fa34 ≤ a ∧ a < 0x3fc8fa50) := by
                  intro h; have := (unkRegion_lookup 0x3fc8fa34 28 a).mpr h; simp [hlu1] at this
                have hnaStack : ¬(spExec cmd.index0 - 768 ≤ a ∧ a < spCmd cmd.index0) := by
                  intro h
                  have hlen : spExec cmd.index0 - 768 + (spCmd cmd.index0 - (spExec cmd.index0 - 768)) = spCmd cmd.index0 := by
                    simp only [spExec, spCmd]; cases cmd.index0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
                  have := (unkRegion_lookup (spExec cmd.index0 - 768) (spCmd cmd.index0 - (spExec cmd.index0 - 768)) a).mpr (by omega)
                  simp [hlu2] at this
                have hnoGlb := MemTree.all_get hmemFno hget
                simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, hnotClobG,
                  Bool.false_eq_true, or_false] at hnoGlb
                obtain ⟨⟨⟨⟨⟨hnaLow, hnaG⟩, hnaTS⟩, hnaTC⟩, hnaSys⟩, hnaEn⟩ := hnoGlb
                have hnaCmnd : cmndCompleteDirtyOk cmd.index0 energyOn (if inverted then gpioW1TS else gpioW1TC) a = false := by
                  have hnaLow' : ¬(spDrv - 400 ≤ a ∧ a < spExec cmd.index0 - 768) := by
                    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnaLow; omega
                  have hnaAllStack : ¬(spDrv - 400 ≤ a ∧ a < spCmd cmd.index0) := by omega
                  have h1 : (spCall - 400 ≤ a && a < spCmd cmd.index0) = false := by
                    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                    simp only [spDrv, spCall, spCmd] at hnaAllStack ⊢
                    cases hidx : cmd.index0 <;> simp only [hidx, ↓reduceIte, Bool.false_eq_true] at hnaAllStack ⊢ <;> omega
                  have h2 : ((if inverted then gpioW1TS else gpioW1TC) ≤ a &&
                      a < (if inverted then gpioW1TS else gpioW1TC) + 4) = false := by
                    cases inverted
                    · exact hnaTC
                    · exact hnaTS
                  have h3 : (0x3fc8fa34 ≤ a && a < 0x3fc8fa50) = false := by
                    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                  have h4 : (spDrv - 400 ≤ a && a < spDrv) = false := by
                    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                    simp only [spDrv, spCall, spCmd] at hnaAllStack ⊢
                    cases hidx : cmd.index0 <;> simp only [hidx, ↓reduceIte, Bool.false_eq_true] at hnaAllStack ⊢ <;> omega
                  have h5 : (spCall - 400 ≤ a && a < spCall) = false := by
                    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                    simp only [spDrv, spCall, spCmd] at hnaAllStack ⊢
                    cases hidx : cmd.index0 <;> simp only [hidx, ↓reduceIte, Bool.false_eq_true] at hnaAllStack ⊢ <;> omega
                  have h6 : (a == energySteadyCounterAddr) = false := beq_false_of_ne hnaEn
                  unfold cmndCompleteDirtyOk cmndDirtyOk xdrv27DirtyOk
                  simp only [h1, h2, hnaG, h3, h4, hnaSys, h6, h5, Bool.or_false, Bool.and_false]
                obtain ⟨byF, hbyF, hokF⟩ := hmF.mem a sb hget
                exact ⟨byF, by rw [hframeC a hnaCmnd]; exact hbyF, hokF⟩
        · rfl
      obtain ⟨bU, htsU, hmU⟩ := symTsRunWith_sound hpermC heven hinitU hrunU
      have hrunAll : tsRunWith u (completeOffSteps cmd wasOn inverted pos energyOn) b0 = some bU := by
        unfold completeOffSteps
        rw [tsRunWith_add, tsRunWith_add, htsF]
        dsimp only [Option.bind]
        rw [htsC]
        dsimp only [Option.bind]
        exact htsU
      simp only [Bool.and_eq_true, beq_iff_eq] at hrestF
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgpioU, hpcU⟩, hr2U⟩, hr3U⟩, hr8U⟩, hr9U⟩, hr18U⟩, hr19U⟩, hr20U⟩, hr21U⟩,
        hr22U⟩, hr23U⟩, hr24U⟩, hr25U⟩, hr26U⟩, hr27U⟩, hdirtyU⟩ := hrestF
      have hframeU_mmio : ∀ i < 4,
          C3.byteAt bU (gpioW1TS + i) = C3.byteAt bC (gpioW1TS + i) ∧
          C3.byteAt bU (gpioW1TC + i) = C3.byteAt bC (gpioW1TC + i) ∧
          C3.byteAt bU (globalBase + 0xb4 + i) = C3.byteAt bC (globalBase + 0xb4 + i) := by
        intro i hi
        refine ⟨hmU.frame _ ?_, hmU.frame _ ?_, hmU.frame _ ?_⟩
        · cases hlu : stU.dirty.get (gpioW1TS + i) with
          | none => rfl
          | some sb =>
            have h := MemTree.all_get hdirtyU hlu
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
              decide_eq_false_iff_not] at h; omega
        · cases hlu : stU.dirty.get (gpioW1TC + i) with
          | none => rfl
          | some sb =>
            have h := MemTree.all_get hdirtyU hlu
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
              decide_eq_false_iff_not] at h; omega
        · cases hlu : stU.dirty.get (globalBase + 0xb4 + i) with
          | none => rfl
          | some sb =>
            have h := MemTree.all_get hdirtyU hlu
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
              decide_eq_false_iff_not] at h; omega
      have htrace : gpioTrace bU = gpioTrace b0 ++
          [.store (if inverted then gpioW1TS else gpioW1TC) 4 0x20] := by
        rw [hmU.trace _ (of_decide_eq_true hgpioU), htraceC, hmF.trace _ (of_decide_eq_true hgpioF)]
        simp
      refine ⟨bU, hrunAll, hmU.halted, hmU.trap, ?_, ?_, ?_,
        calleeRegs_of_matches hmU hr8U hr9U hr18U hr19U hr20U hr21U hr22U hr23U hr24U hr25U hr26U hr27U,
        htrace, ?_, ?_, ?_⟩
      · have := hmU.pc; rw [hpcU] at this; exact this
      · have := hmU.regs 2; rw [hr2U] at this; exact this
      · have := hmU.regs 3; rw [hr3U] at this; exact this
      · rw [c3load4_eq hmU.regions (fun i hi =>
          ite_pick inverted gpioW1TS gpioW1TC (P := fun r => C3.byteAt bU (r + i) = C3.byteAt bC (r + i))
            (hframeU_mmio i hi).1 (hframeU_mmio i hi).2.1)]
        exact hldTgtC
      · rw [c3load4_eq hmU.regions (fun i hi => (hframeU_mmio i hi).2.2)]
        exact hldPwrC
      · intro i hi
        have h1 : C3.byteAt bU ((if inverted then gpioW1TC else gpioW1TS) + i) =
            C3.byteAt bC ((if inverted then gpioW1TC else gpioW1TS) + i) :=
          ite_pick inverted gpioW1TC gpioW1TS (P := fun r => C3.byteAt bU (r + i) = C3.byteAt bC (r + i))
            (hframeU_mmio i hi).2.1 (hframeU_mmio i hi).1
        have h2 := hothC i hi
        have h3 : C3.byteAt bF ((if inverted then gpioW1TC else gpioW1TS) + i) =
            C3.byteAt b0 ((if inverted then gpioW1TC else gpioW1TS) + i) :=
          hframeF _ (frontDirtyOk_mmio_false cmd.index0 inverted i hi)
        rw [h1, h2, h3]

/-- **Stage D.1 Main End-to-End Theorem**: ONE unbroken `tsRun` execution from
`ExecuteCommand` (`0x42006ef0`) through `ShowSource` -> `CommandHandler` -> `DecodeCommand`
-> `CmndPower` -> `ExecuteCommandPower`/`SetAllPower` -> `SetDevicePower` -> **ALL 41
compiled `Xdrv` drivers + ALL 48 enabled compiled `Xsns` sensors** -> **compiled
`DigitalWrite` -> `PinUsed` -> `Pin` -> `digitalWrite` -> `perimanGetPinBus` ->
`gpio_set_level` -> modeled ESP32-C3 MMIO (`GPIO_OUT_W1TC_REG` / `GPIO_OUT_W1TS_REG`)** ->
compiled `ResponseData`/`ResponseLength` -> caller return (`mask (env 1)`), quantified over
all 10 OFF command/source pairs (`cmd : OffCmd`), both initial states (`wasOn`), both
inversion modes (`inverted`), all 5 normal policy modes (`pos ∈ {0, 1, 2, 3, 5}`), both
energy-driver modes (`energyOn`), and any `C3.Board` satisfying the entry assumptions. -/
theorem executeCommand_off_complete (cmd : OffCmd) (wasOn inverted : Bool)
    (pos : NormalPos) (energyOn : Bool)
    {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hfront : Matches env b0 b0 (frontInit cmd))
    (hcmndMem : ∀ a sb, (MemTree.ofList (cmndBaseMem cmd.index0 wasOn inverted pos.val 0)).get a = some sb →
      ¬(0x3fc8fa34 ≤ a ∧ a < 0x3fc8fa50) →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_)
    (hstack : ∀ a, spDrv - 400 ≤ a → a < spExec cmd.index0 → ∃ by_, C3.byteAt b0 a = some by_)
    (hxdrv27 : ∀ a sb, (MemTree.ofList (xdrvMem spDrv energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_)
    (hxsns27 : ∀ a sb, (MemTree.ofList (xsnsMem spDrv energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_)
    (hxdrv207 : ∀ a sb, (MemTree.ofList (xdrvMem spCall energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_) :
    let targetReg := if inverted then gpioW1TS else gpioW1TC
    let otherReg := if inverted then gpioW1TC else gpioW1TS
    ∃ b1, tsRun (completeOffSteps cmd wasOn inverted pos energyOn) b0 = some b1 ∧
      b1.cpu.halted = false ∧ b1.cpu.trap = none ∧
      b1.cpu.pc = mask (env 1) ∧
      read b1.cpu 2 = mask (spExec cmd.index0) ∧
      read b1.cpu 3 = mask gpVal ∧
      (∀ r ∈ ([8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List Reg),
        read b1.cpu r = mask (env r.val)) ∧
      gpioTrace b1 = gpioTrace b0 ++ [.store targetReg 4 0x20] ∧
      C3.load b1 targetReg 4 = some 0x20 ∧
      C3.load b1 (globalBase + 0xb4) 4 = some 0 ∧
      (∀ i < 4, C3.byteAt b1 (otherReg + i) = C3.byteAt b0 (otherReg + i)) :=
  executeCommand_of_check (fun _ h => eq_of_beq h) cmd wasOn inverted pos energyOn
    (frontUnwind_all_10_check cmd) hperm heven hfront hcmndMem hstack hxdrv27 hxsns27 hxdrv207

/-- **Stage D.2 Zero-Unaligned-Load Theorem**: The 4-space-aligned local command
`"Power1    OFF"` executes end-to-end under strict aligned RV32IMC (`noUnaligned`, ZERO
unaligned memory accesses anywhere in the entire execution!) through all 41 compiled
drivers, all 48 enabled compiled sensors, and compiled hardware GPIO MMIO. -/
theorem executeCommand_aligned_zero_unaligned (wasOn inverted : Bool)
    (pos : NormalPos) (energyOn : Bool)
    {env : Nat → Nat} {b0 : C3.Board}
    (hperm : PermOk b0 tsPerm) (heven : SymEven env)
    (hfront : Matches env b0 b0 (frontInit .power1_aligned))
    (hcmndMem : ∀ a sb, (MemTree.ofList (cmndBaseMem false wasOn inverted pos.val 0)).get a = some sb →
      ¬(0x3fc8fa34 ≤ a ∧ a < 0x3fc8fa50) →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_)
    (hstack : ∀ a, spDrv - 400 ≤ a → a < spExec false → ∃ by_, C3.byteAt b0 a = some by_)
    (hxdrv27 : ∀ a sb, (MemTree.ofList (xdrvMem spDrv energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_)
    (hxsns27 : ∀ a sb, (MemTree.ofList (xsnsMem spDrv energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_)
    (hxdrv207 : ∀ a sb, (MemTree.ofList (xdrvMem spCall energyOn)).get a = some sb →
      ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_) :
    let targetReg := if inverted then gpioW1TS else gpioW1TC
    let otherReg := if inverted then gpioW1TC else gpioW1TS
    ∃ b1, tsRunWith noUnaligned (completeOffSteps .power1_aligned wasOn inverted pos energyOn) b0 = some b1 ∧
      b1.cpu.halted = false ∧ b1.cpu.trap = none ∧
      b1.cpu.pc = mask (env 1) ∧
      gpioTrace b1 = gpioTrace b0 ++ [.store targetReg 4 0x20] ∧
      C3.load b1 targetReg 4 = some 0x20 ∧
      C3.load b1 (globalBase + 0xb4) 4 = some 0 ∧
      (∀ i < 4, C3.byteAt b1 (otherReg + i) = C3.byteAt b0 (otherReg + i)) := by
  obtain ⟨b1, hrun, hh, ht, hpc, _, _, _, htrace, hld, hpwr, hoth⟩ :=
    executeCommand_of_check (fun _ h => by simp [noUnaligned] at h) .power1_aligned
      wasOn inverted pos energyOn frontUnwind_aligned_noUnaligned_check
      hperm heven hfront hcmndMem hstack hxdrv27 hxsns27 hxdrv207
  exact ⟨b1, hrun, hh, ht, hpc, htrace, hld, hpwr, hoth⟩

#print axioms frontDrom_match_artifact
#print axioms cmndPower_off_complete
#print axioms cmndPower_alwaysOn_override
#print axioms cmndPower_powerLock_override_power1
#print axioms cmndPower_powerLock_override_power0
#print axioms strcasecmp_power_all_32_cases
#print axioms getStateNumber_off_all_8_cases
#print axioms getStateNumber_all_9_synonyms
#print axioms showSource_boundary_sources
#print axioms executeCommand_off_complete
#print axioms executeCommand_aligned_zero_unaligned

end TasmotaOff.Complete
