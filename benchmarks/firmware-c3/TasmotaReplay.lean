import TasmotaImage

/-!
TS-D development replay. The host binds the sparse code with
`tools/firmware_tasmota.py`. All RV32IMC steps, including prologues,
epilogues and both pin searches, use the C3 semantics. Explicit returns from
unproved calls below are a *model*, not a theorem about those callees.
-/
namespace Tasmota
open RV2Lean Machine.RiscV

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 500

def instruction (b : C3.Board) : Option C3.Board := do
  C3.step (← window b.cpu.pc) b .run

def globalBase : Nat := 0x3fc905cc
def settings : Nat := 0x3fcb0000
def sp : Nat := 0x3fcc1000

def wordBytes (addr : Nat) (data : String := "") : DataSegment :=
  ⟨⟨addr, 4, true⟩, data⟩

-- One device, role 7 index 0 at GPIO5, direct non-bistable operation.
-- No overrides, zero-cross wait, blink, interlock, MQTT telemetry or KNX.
-- Synthetic RAM and stack, no IRQ; pinMode has already run.
def relayStart (wasOn inverted : Bool) : C3.Board :=
  -- DecodeCommand after GetCommandCode returned 9 (the Power token).
  -- s4 holds the single synonym count, s6 the flash function table.
  { cpu := {pc := 0x420014fc, memory := [], regs := fun r =>
      if r = 2 then sp - 32 else if r = 8 then sp else if r = 9 then 0x3fc8f850
      else if r = 10 then 9 else if r = 20 then 1 else if r = 22 then 0x3c1703fc else 0}
    regions := [
      ⟨⟨sp - 512, 512, true⟩, ""⟩,
      ⟨⟨0x3c170418, 4, false⟩, "ba160042"⟩, -- TasmotaCommand[7]
      ⟨⟨0x3fc8fa36, 2, true⟩, ""⟩,
      wordBytes 0x3fc8fa38 "01000000", -- XdrvMailbox.index
      wordBytes 0x3fc8fa40, -- XdrvMailbox.payload = POWER_OFF
      wordBytes 0x3fc9ba48 "0000cb3f", -- Settings
      wordBytes 0x3fc9b9c8 "20000000", -- pinmode_init
      wordBytes (globalBase + 8),
      wordBytes (globalBase + 0xa8),
      wordBytes (globalBase + 0xb4) (if wasOn then "01000000" else ""),
      wordBytes (globalBase + 0xbc) (if inverted then "01000000" else ""),
      wordBytes (globalBase + 0xc0),
      wordBytes (globalBase + 0xd0),
      ⟨⟨globalBase + 0xe8, 44, true⟩, "00000000000000000000e000"⟩,
      ⟨⟨globalBase + 0x1a6, 1, true⟩, ""⟩,
      ⟨⟨globalBase + 0x1b1, 1, true⟩, "01"⟩,
      ⟨⟨globalBase + 0x1b9, 4, true⟩, ""⟩,
      wordBytes (settings + 0x10),
      wordBytes (settings + 0x398) "03000000", -- POWER_ALL_SAVED
      wordBytes (settings + 0x3a0),
      wordBytes (settings + 0xef8),
      wordBytes (settings + 0xf9c)] }

structure Trace where
  board : C3.Board
  gpio : List (Nat × Nat) := []
  calls : List Nat := []

-- ABI model of an ordinary call that returns without changing RAM or
-- issuing further GPIO operations. In particular XdrvCall declines.
def returned (b : C3.Board) (v : Nat) : C3.Board :=
  {b with cpu := {write b.cpu 10 v with pc := read b.cpu 1}}

def relayStep (t : Trace) : Option Trace := do
  let b := t.board
  let pc := b.cpu.pc
  if pc == 0x420b8916 then
    return ⟨returned b 0, t.gpio ++ [(read b.cpu 10, read b.cpu 11)], t.calls ++ [pc]⟩
  if [0x420106a2, 0x4200df72, 0x4207ae66, 0x42029f6a, 0x4200e348,
      0x4201d26e, 0x420016a6].contains pc then
    return {t with board := returned b 0, calls := t.calls ++ [pc]}
  return {t with board := ← instruction b}

def relayRun : Nat → Trace → Option Trace
  | 0, _ => none
  | fuel+1, t => do
    if t.board.cpu.pc == 0 then return t
    relayRun fuel (← relayStep t)

def observation (wasOn inverted : Bool) :=
  (relayRun 500 ⟨relayStart wasOn inverted, [], []⟩).map fun t =>
    (t.gpio, t.calls, read t.board.cpu 10, C3.load t.board 0x3fc8fa36 2,
     C3.load t.board (globalBase + 0xb4) 4, read t.board.cpu 2)

def callbacks (wasOn : Bool) :=
  (if wasOn then [0x420106a2] else []) ++
  [0x4200df72, 0x4207ae66, 0x420b8916, 0x42029f6a, 0x4200e348, 0x4201d26e, 0x420016a6]

theorem relayOff (wasOn : Bool) :
    observation wasOn false = some ([(5, 0)], callbacks wasOn, 1, some 7, some 0, sp) := by
  cases wasOn <;> decide +kernel
#print axioms relayOff

-- A changed runtime configuration must change the hardware-level request.
theorem invertedControl :
    observation true true = some ([(5, 1)], callbacks true, 1, some 7, some 0, sp) := by
  decide +kernel
#print axioms invertedControl

/-!
TS-PERSIST. Observe the command's one-byte store, both calls at save,
the primary and fallback calls at boot, the valid-holder check, and the
policy byte read by setup. A snapshot carries only the observed byte.
No claim is made about the intervening code, CRC validity, actual storage
drivers, or acquisition and preservation of the settings buffer.
-/

def advance : Nat → C3.Board → Option C3.Board
  | 0, b => some b
  | n+1, b => do advance n (← instruction b)

def configure (pc : Nat) : C3.Board :=
  { cpu := {pc, memory := [], regs := fun r =>
      if r = 2 then sp else if r = 8 then globalBase
      else if r = 9 then (if pc = 0x42006782 then globalBase else 4096)
      else if r = 18 || r = 19 then 0x3fc9c000 else 0}
    regions := [
      wordBytes 0x3fc8fa40, wordBytes 0x3fc9ba48 "0000cb3f",
      wordBytes 0x3fc8cc08, ⟨⟨globalBase + 0x199, 1, true⟩, ""⟩,
      -- Valid holder 0x1209. Offset 0x398 is populated separately.
      ⟨⟨settings, 4096, true⟩, "0912"⟩] }

def setter (p : Nat) : Option Nat := do
  let b ← C3.store (configure 0x42010092) 0x3fc8fa40 4 p
  let s ← advance 10 b
  guard (s.cpu.pc == 0x420100ca)
  guard (s.writes.head? == some (settings + 0x398, C3.tx p))
  C3.load s (settings + 0x398) 1

-- Read the policy through the actual pointer and check the complete span
-- handed to each backend. The host binds the strings in DROM.
def filesystem (b : C3.Board) (pc : Nat) : Option Nat := do
  guard (b.cpu.pc == pc && read b.cpu 10 == 0x3c1e77ac &&
         read b.cpu 11 == settings && read b.cpu 12 == 4096)
  C3.load b (read b.cpu 11 + 0x398) 1

def nvs (b : C3.Board) (pc : Nat) : Option Nat := do
  guard (b.cpu.pc == pc && read b.cpu 10 == 0x3c1e5ab4 &&
         read b.cpu 11 == 0x3c1e79d0 && read b.cpu 12 == settings &&
         read b.cpu 13 == 4096)
  C3.load b (read b.cpu 12 + 0x398) 1

def snapshot (p : Nat) : Option (Nat × Nat) := do
  let v ← setter p
  let b ← C3.store (configure 0x42002cca) (settings + 0x398) 1 v
  let fs ← advance 6 b
  let first ← filesystem fs 0x4203d5ce
  -- This model assumes the filesystem call returns preserving the buffer.
  let nv ← advance 7 (returned fs 1)
  let second ← nvs nv 0x4200c2a2
  return (first, second)

-- A controlled reset supplies fresh RAM. Filesystem success suppresses
-- NVS; on a miss we supply successful NVS. Both are explicit I/O models.
def restore (fs : Option Nat) (nv : Nat) : Option (Nat × Nat) := do
  let b ← advance 6 (configure 0x42004e2a)
  let _ ← filesystem b 0x4203dd48
  let selected ← match fs with
    | some data => do
      let r ← C3.store b (read b.cpu 11 + 0x398) 1 data
      advance 3 (returned r 1)
    | none => do
      let n ← advance 9 (returned b 0)
      let _ ← nvs n 0x4200c252
      let r ← C3.store n (read n.cpu 12 + 0x398) 1 nv
      advance 2 (returned r 1)
  guard (selected.cpu.pc == 0x42004f8c)
  let valid ← advance 9 selected
  guard (valid.cpu.pc == 0x42004faa || valid.cpu.pc == 0x42004fc4)
  let policy ← C3.load valid (settings + 0x398) 1
  -- Model preservation across the unexecuted portion of setup.
  let setup ← C3.store (configure 0x42006782) (settings + 0x398) 1 policy
  let usePolicy ← advance 5 setup
  guard (usePolicy.cpu.pc == 0x42006794)
  return (read valid.cpu 13, read usePolicy.cpu 14)

theorem policyWrites :
    ∀ p : Fin 6, snapshot p.val = some (p.val, p.val) := by
  decide +kernel

theorem restoredPolicy :
    ∀ p : Fin 6, restore (some p.val) p.val = some (2, p.val) ∧
      restore none p.val = some (1, p.val) := by
  decide +kernel

def resetReplay (p : Fin 6) (fileVisible : Bool) := do
  let (fs, nv) ← snapshot p.val
  restore (if fileVisible then some fs else none) nv

theorem roundTrip (p : Fin 6) (fileVisible : Bool) :
    resetReplay p fileVisible = some (if fileVisible then 2 else 1, p.val) := by
  cases fileVisible <;> simp [resetReplay, policyWrites, (restoredPolicy p).1, (restoredPolicy p).2]

-- Negative controls. The first has only an NVS update and a stale but
-- readable file, outside the successful coherent commit contract.
theorem staleFileWins : restore (some 0) 3 = some (2, 0) := by decide +kernel
-- Check where the reject arm actually lands, so an unsupported packet,
-- unmapped load or exhausted fuel cannot make this control pass.
def rejection (p : Nat) : Option (Nat × Bool) := do
  let before ← C3.store (configure 0x42010092) 0x3fc8fa40 4 p
  let after ← advance 7 before
  return (after.cpu.pc, after.writes == before.writes)

theorem invalidCommandSkipsStore :
    rejection 6 = some (0x420100a8, true) ∧
    rejection 0xffffffff = some (0x420100a8, true) := by
  decide +kernel

#print axioms roundTrip
#print axioms staleFileWins
#print axioms invalidCommandSkipsStore
end Tasmota
