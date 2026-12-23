import RV2Lean.C3Segments

/-! Local machine-code checkpoint for OpenMQTTGateway v1.9.1. These exact
  bytes were recovered from the certificate for the paired compile artifacts
  in gateway intake artifact 17376439496. This is not the FIFO or accounting chain. -/
set_option maxRecDepth 8192

namespace GatewayDispatchReturn
open Machine.RiscV RV2Lean

def block : C.Image := ⟨0x42054188, 0x42054188,
  [.half 0x15 0xd9, .full (0x37, 0x27, 0xca, 0x3f),
   .full (0x83, 0x27, 0x07, 0xc8), .half 0x85 0x07,
   .full (0x23, 0x20, 0xf7, 0xc8), .half 0x15 0xb7]⟩

def setPC (b : C3.Board) (pc : Nat) : C3.Board := {b with cpu := {b.cpu with pc := pc}}

theorem branch (b : C3.Board) (atStart : b.cpu.pc = 0x42054188)
    (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true) :
    C3.step block b .run = some (setPC b (if read b.cpu 10 = 0 then 0x420540bc else 0x4205418a)) := by
  have inRange : (block.base ≤ b.cpu.pc && b.cpu.pc < modulus && b.cpu.pc % 2 == 0) = true := by
    rw [atStart]
    decide +kernel
  have decoded : C3.fetch block.text (b.cpu.pc - block.base) = some (2, .beq 10 0 (-204)) := by
    rw [atStart]
    decide +kernel
  rw [C3Segments.step_from_fetch _ _ _ _ ready inRange decoded]
  have zero : read b.cpu 0 = 0 := rfl
  by_cases h : read b.cpu 10 = 0
  · simp [C3.execute, C.execute, C.choose, zero, h, Machine.RiscV.branch,
          setPC, atStart, unsigned, modulus]
  · simp [C3.execute, C.execute, C.choose, zero, h, C.fall, setPC, atStart, mask, modulus]

theorem failed_dispatch_no_write (b : C3.Board) (atStart : b.cpu.pc = 0x42054188)
    (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true) (failed : read b.cpu 10 = 0) :
    ∃ out, C3.step block b .run = some out ∧ out.cpu.pc = 0x420540bc ∧
      out.writes = b.writes ∧ out.io = b.io := by
  exact ⟨setPC b 0x420540bc, by simpa only [failed, ite_true] using branch b atStart ready, rfl, rfl, rfl⟩

def counterAddr : Nat := 0x3fca1c80

def installedBase (b : C3.Board) : C3.Board :=
  { b with cpu := { write b.cpu 14 0x3fca2000 with pc := 0x4205418e } }

def loaded (b : C3.Board) (v : Nat) : C3.Board :=
  { b with cpu := { write b.cpu 15 v with
      pc := 0x42054192
      events := b.cpu.events ++ [.load counterAddr 4] } }

def incValue (v : Nat) := unsigned (signed32 v + 1)

theorem incValue_eq (v : Nat) (h : v < modulus) : incValue v = mask (v + 1) := by
  change v < 4294967296 at h
  change (((if v % 4294967296 < 2147483648 then ((v % 4294967296 : Nat) : Int)
    else ((v % 4294967296 : Nat) : Int) - 4294967296) + 1) % 4294967296).toNat =
      (v + 1) % 4294967296
  rw [Nat.mod_eq_of_lt h]
  split <;> omega

def inc (b : C3.Board) (v : Nat) : C3.Board :=
  { b with cpu := { write b.cpu 15 (incValue v) with pc := 0x42054194 } }

private theorem resolve (b : C3.Board) (pc : Nat) (w : Nat) (i : Instr)
    (same : b.cpu.pc = pc) (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true)
    (inRange : (block.base ≤ pc && pc < modulus && pc % 2 == 0) = true)
    (decoded : C3.fetch block.text (pc - block.base) = some (w, i)) :
    C3.step block b .run = C3.execute b w i := by
  exact C3Segments.step_from_fetch block b w i ready
    ((congrArg (fun n => (block.base ≤ n && n < modulus && n % 2 == 0)) same).trans inRange)
    ((congrArg (fun n => C3.fetch block.text (n - block.base)) same).trans decoded)

theorem successCounterWithRegions (b : C3.Board) (atStart : b.cpu.pc = 0x42054188)
    (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true) (ok : read b.cpu 10 ≠ 0)
    (v : Nat) (readable : C3.load b counterAddr 4 = some v)
    (writable : C3.mapped b counterAddr 4 true = true) (bounded : v < modulus) :
    ∃ out, C3.run block b [.run, .run, .run, .run, .run] = some out ∧
      out.cpu.pc = 0x42054198 ∧ out.regions = b.regions ∧ out.io = b.io ∧ out.cpu.memory = b.cpu.memory ∧
      out.writes = ((List.range 4).map fun i => (counterAddr+i, C3.tx (incValue v / 256^i))) ++ b.writes := by
  let b1 := setPC b 0x4205418a
  let b2 := installedBase b1
  let b3 := loaded b2 v
  let b4 := inc b3 v
  let newWrites := ((List.range 4).map fun i => (counterAddr+i, C3.tx (incValue v / 256^i))) ++ b.writes
  let out : C3.Board := { b4 with
    writes := newWrites
    cpu := { b4.cpu with
      pc := 0x42054198
      events := b4.cpu.events ++ [.store counterAddr 4 (incValue v)] } }
  have s1 : C3.step block b .run = some b1 := by
    simpa only [ok, ite_false] using branch b atStart ready
  have r1 : (!b1.cpu.halted && b1.cpu.trap.isNone) = true := ready
  have r2 : (!b2.cpu.halted && b2.cpu.trap.isNone) = true := ready
  have r3 : (!b3.cpu.halted && b3.cpu.trap.isNone) = true := ready
  have r4 : (!b4.cpu.halted && b4.cpu.trap.isNone) = true := ready
  have s2 : C3.step block b1 .run = some b2 := by
    rw [resolve b1 0x4205418a 4 (.lui 14 0x3fca2) rfl r1 (by decide +kernel) (by decide +kernel)]
    rfl
  have a2 : addr b2.cpu 14 (-896) = counterAddr := by rfl
  have l2 : C3.load b2 counterAddr 4 = some v := readable
  have s3 : C3.step block b2 .run = some b3 := by
    rw [resolve b2 0x4205418e 4 (.lw 15 14 (-896)) rfl r2 (by decide +kernel) (by decide +kernel)]
    simp only [C3.execute, C3.readMem, a2, l2]
    rfl
  have s4 : C3.step block b3 .run = some b4 := by
    rw [resolve b3 0x42054192 2 (.addi 15 15 1) rfl r3 (by decide +kernel) (by decide +kernel)]
    have hv : read b3.cpu 15 = v := by
      simp [b3, loaded, Machine.RiscV.read, write, mask, Nat.mod_eq_of_lt bounded]
    have clean : b3.cpu.trap = none := by
      cases hc : b3.cpu.trap with
      | none => rfl
      | some t => simp [hc] at r3
    simp only [C3.execute, C.execute, Machine.RiscV.exec, hv]
    change (C.data 2 b3.cpu (some (next (write b3.cpu 15 (incValue v))))).map _ = _
    have trap : (next (write b3.cpu 15 (incValue v))).trap = none := clean
    simp only [C.data, show (2 : Nat) ≠ 4 by decide, ite_false, Option.map_some, trap,
      Option.isSome_none, Bool.false_eq_true, ite_false]
    have pc4 : mask (b3.cpu.pc + 2) = 0x42054194 := by
      change mask (0x42054192 + 2) = _
      decide +kernel
    rw [pc4]
    have writtenClean : (write b3.cpu 15 (incValue v)).trap = none := clean
    simp only [b4, inc, next, writtenClean]
  have a4 : addr b4.cpu 14 (-896) = counterAddr := by rfl
  have v4 : read b4.cpu 15 = incValue v := by
    simp [b4, inc, Machine.RiscV.read, write, incValue_eq v bounded, mask]
  have w4 : C3.mapped b4 counterAddr 4 true = true := writable
  have s5 : C3.step block b4 .run = some out := by
    rw [resolve b4 0x42054194 4 (.sw 14 15 (-896)) rfl r4 (by decide +kernel) (by decide +kernel)]
    simp only [C3.execute, C3.writeMem, a4, v4]
    have notMMIO : (counterAddr == 0x60000000 && (4 : Nat) == 4) = false := by decide +kernel
    have stored : C3.store b4 counterAddr 4 (incValue v) = some {b4 with writes := newWrites} := by
      simp only [C3.store, notMMIO, Bool.false_eq_true, ite_false, w4]
      rfl
    rw [stored]
    rfl
  refine ⟨out, ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp [C3.run, List.foldlM, s1, s2, s3, s4, s5]

theorem successCounter (b : C3.Board) (atStart : b.cpu.pc = 0x42054188)
    (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true) (ok : read b.cpu 10 ≠ 0)
    (v : Nat) (readable : C3.load b counterAddr 4 = some v)
    (writable : C3.mapped b counterAddr 4 true = true) (bounded : v < modulus) :
    ∃ out, C3.run block b [.run, .run, .run, .run, .run] = some out ∧
      out.cpu.pc = 0x42054198 ∧ out.io = b.io ∧ out.cpu.memory = b.cpu.memory ∧
      out.writes = ((List.range 4).map fun i => (counterAddr+i, C3.tx (incValue v / 256^i))) ++ b.writes := by
  obtain ⟨out, hr, hp, _, hi, hm, hw⟩ :=
    successCounterWithRegions b atStart ready ok v readable writable bounded
  exact ⟨out, hr, hp, hi, hm, hw⟩

end GatewayDispatchReturn
