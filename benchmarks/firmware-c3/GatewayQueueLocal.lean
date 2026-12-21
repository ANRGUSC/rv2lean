import RV2Lean.C3Segments

namespace GatewayQueueLocal
open Machine.RiscV RV2Lean
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

-- Exact cursor-commit suffix after return from string copying. No constructor claim.
def pushPostCopy : C.Image := ⟨0x4205555c, 0x4205555c,
  [.half 0x1c 0x4c, .half 0xe1 0x07, .half 0x1c 0xcc]⟩

def pop : C.Image := ⟨0x42051e56, 0x42051e56,
  [.half 0x41 0x11, .half 0x22 0xc4, .half 0x2a 0x84, .half 0x1c 0x48,
   .half 0x08 0x45, .half 0x06 0xc6, .half 0xa1 0x17,
   .full (0x63, 0x0b, 0xf5, 0x00), .full (0xef, 0xa0, 0x0c, 0xf0),
   .half 0x1c 0x44, .half 0xe1 0x07, .half 0xb2 0x40, .half 0x1c 0xc4,
   .half 0x22 0x44, .half 0x41 0x01, .half 0x82 0x80]⟩

def dispose : C.Image := ⟨0x4201c568, 0x4201c568,
  [.half 0xaa 0x87, .half 0x08 0x41, .full (0x13, 0x87, 0x87, 0x00),
   .full (0x63, 0x08, 0xe5, 0x00), .half 0x8c 0x47, .half 0x85 0x05,
   .full (0x17, 0x73, 0x11, 0x00), .full (0x67, 0x00, 0x43, 0xe1), .half 0x82 0x80]⟩

def q : Nat := 0x3fc9b638
-- q is linked. The replay objects and stacks use separate aligned DRAM
-- above the gateway image end (0x3fca2440). The edge scenario uses
-- front as the last slot of a 504-byte block rather than the first.
def front : Nat := 0x3fca6000
def stack : Nat := 0x3fca7010

def initial (pc : Nat) (last : String) : C3.Board :=
  { cpu := {pc, memory := [], regs := fun r => if r = 1 then 0x4205413a else
                                   if r = 2 then stack else if r = 10 || r = 8 then q else 0},
    regions :=
    [⟨⟨q + 8, 4, true⟩, "0060ca3f"⟩,
     ⟨⟨q + 16, 4, false⟩, last⟩,
     ⟨⟨q + 24, 4, true⟩, "1860ca3f"⟩,
     ⟨⟨front, 4, false⟩, "0860ca3f"⟩,
     ⟨⟨stack - 16, 16, true⟩, "00000000000000000000000000000000"⟩] }

def result (b : C3.Board) :=
  (b.cpu.pc, C3.load b (q+8) 4, C3.load b (q+24) 4, b.cpu.events)

theorem pushSuffixAdvancesFinish :
    (C3Segments.run [pushPostCopy] (initial 0x4205555c "6060ca3f") (List.replicate 3 .run)).map
      (fun b => (C3.load b (q+8) 4, C3.load b (q+24) 4)) =
      some (some front, some (front + 48)) := by decide +kernel

theorem ssoSameBlockPopAdvancesActualFront :
    (C3Segments.run [pop, dispose] (initial 0x42051e56 "6060ca3f") (List.replicate 21 .run)).map
      (fun b => (b.cpu.pc, C3.load b (q+8) 4, C3.load b (q+24) 4)) =
      some (0x4205413a, some (front+24), some (front+24)) := by decide +kernel

theorem blockEdgeDoesNotReuseWitness :
    (C3Segments.run [pop, dispose] (initial 0x42051e56 "1860ca3f") (List.replicate 21 .run)).isNone = true := by
  decide +kernel

def readFront : C.Image := ⟨0x420540d6, 0x420540d6,
  [.full (0x37, 0xba, 0xc9, 0x3f), .full (0x93, 0x07, 0x8a, 0x63),
   .half 0x9c 0x47, .half 0x22 0x56, .half 0x80 0x00,
   .half 0x94 0x43, .half 0xd8 0x43, .half 0x32 0xd6,
   .half 0x52 0x56, .half 0x36 0x97]⟩

def beforeRead : C3.Board :=
  let b := initial 0x420540d6 "6060ca3f"
  {b with regions := b.regions ++
    [⟨⟨front + 4, 4, false⟩, "03000000"⟩,
     ⟨⟨stack + 40, 16, true⟩, "00000000000000000000000000000000"⟩]}

theorem readerSelectsFrontSlotAndInlineRange :
    (C3Segments.run [readFront] beforeRead (List.replicate 10 .run)).map
       (fun b => (read b.cpu 15, read b.cpu 13, read b.cpu 14)) =
    some (front, front + 8, front + 11) := by decide +kernel


-- Parametric exact post-call local effect. This assumes a readable/writable cursor
-- at the return site, not that the string constructor established any invariant.
def incValue (v : Nat) := unsigned (signed32 v + 24)

theorem incValue_eq (v : Nat) (h : v < modulus) : incValue v = mask (v + 24) := by
  change v < 4294967296 at h
  change (((if v % 4294967296 < 2147483648 then ((v % 4294967296 : Nat) : Int)
    else ((v % 4294967296 : Nat) : Int) - 4294967296) + 24) % 4294967296).toNat =
      (v + 24) % 4294967296
  rw [Nat.mod_eq_of_lt h]
  split <;> omega

private theorem resolve (b : C3.Board) (pc : Nat) (w : Nat) (i : Instr)
    (same : b.cpu.pc = pc) (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true)
    (inRange : (pushPostCopy.base ≤ pc && pc < modulus && pc % 2 == 0) = true)
    (decoded : C3.fetch pushPostCopy.text (pc - pushPostCopy.base) = some (w, i)) :
    C3.step pushPostCopy b .run = C3.execute b w i := by
  exact C3Segments.step_from_fetch pushPostCopy b w i ready
    ((congrArg (fun n => (pushPostCopy.base ≤ n && n < modulus && n % 2 == 0)) same).trans inRange)
    ((congrArg (fun n => C3.fetch pushPostCopy.text (n - pushPostCopy.base)) same).trans decoded)


theorem postCopyCommitWithRegions (b : C3.Board) (atStart : b.cpu.pc = 0x4205555c)
    (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true)
    (base : addr b.cpu 8 24 = q + 24) (v : Nat)
    (readable : C3.load b (q+24) 4 = some v)
    (writable : C3.mapped b (q+24) 4 true = true) (bounded : v < modulus) :
    ∃ out, C3.run pushPostCopy b [.run,.run,.run] = some out ∧
      out.cpu.pc = 0x42055562 ∧ out.regions = b.regions ∧ out.io = b.io ∧ out.cpu.memory = b.cpu.memory ∧
      out.writes = ((List.range 4).map fun i => (q+24+i, C3.tx (incValue v / 256^i))) ++ b.writes := by
  let b2 := b
  let b3 : C3.Board := { b with cpu := {write b.cpu 15 v with
    pc := 0x4205555e, events := b.cpu.events ++ [.load (q+24) 4]} }
  let b4 : C3.Board := { b3 with cpu := {write b3.cpu 15 (incValue v) with pc := 0x42055560} }
  let newWrites := ((List.range 4).map fun i => (q+24+i, C3.tx (incValue v / 256^i))) ++ b.writes
  let out : C3.Board := { b4 with writes := newWrites, cpu := {b4.cpu with pc := 0x42055562, events := b4.cpu.events ++ [.store (q+24) 4 (incValue v)]} }
  have r2 : (!b2.cpu.halted && b2.cpu.trap.isNone) = true := ready
  have r3 : (!b3.cpu.halted && b3.cpu.trap.isNone) = true := ready
  have r4 : (!b4.cpu.halted && b4.cpu.trap.isNone) = true := ready
  have a2 : addr b2.cpu 8 24 = q+24 := base
  have l2 : C3.load b2 (q+24) 4 = some v := readable
  have s3 : C3.step pushPostCopy b2 .run = some b3 := by
    rw [resolve b2 0x4205555c 2 (.lw 15 8 24) atStart r2 (by decide +kernel) (by decide +kernel)]
    simp only [C3.execute, C3.readMem, a2, l2]
    have pe : mask (b2.cpu.pc+2) = 0x4205555e := by change mask (b.cpu.pc + 2) = _; rw [atStart]; decide +kernel
    change some ({b2 with cpu := {write b2.cpu 15 v with pc := mask (b2.cpu.pc+2), events := b2.cpu.events ++ [.load (q+24) 4]}} : C3.Board) = some b3
    rw [pe]
  have s4 : C3.step pushPostCopy b3 .run = some b4 := by
    rw [resolve b3 0x4205555e 2 (.addi 15 15 24) rfl r3 (by decide +kernel) (by decide +kernel)]
    have hv : read b3.cpu 15 = v := by
      simp [b3, Machine.RiscV.read, write, mask, Nat.mod_eq_of_lt bounded]
    have clean : b3.cpu.trap = none := by
      cases hc : b3.cpu.trap with
      | none => rfl
      | some t => simp [hc] at r3
    simp only [C3.execute, C.execute, Machine.RiscV.exec, hv]
    change (C.data 2 b3.cpu (some (next (write b3.cpu 15 (incValue v))))).map _ = _
    have trap : (next (write b3.cpu 15 (incValue v))).trap = none := clean
    simp only [C.data, show (2 : Nat) ≠ 4 by decide, ite_false, Option.map_some, trap,
      Option.isSome_none, Bool.false_eq_true, ite_false]
    have pc4 : mask (b3.cpu.pc + 2) = 0x42055560 := by
      change mask (0x4205555e + 2) = _
      decide +kernel
    rw [pc4]
    have writtenClean : (write b3.cpu 15 (incValue v)).trap = none := clean
    simp only [b4, next, writtenClean]
  have a4 : addr b4.cpu 8 24 = q + 24 := by
    simpa [b4, b3, addr, Machine.RiscV.read, write] using base
  have v4 : read b4.cpu 15 = incValue v := by
    simp [b4, Machine.RiscV.read, write, incValue_eq v bounded, mask]
  have w4 : C3.mapped b4 (q + 24) 4 true = true := writable
  have s5 : C3.step pushPostCopy b4 .run = some out := by
    rw [resolve b4 0x42055560 2 (.sw 8 15 24) rfl r4 (by decide +kernel) (by decide +kernel)]
    simp only [C3.execute, C3.writeMem, a4, v4]
    have notMMIO : ((q + 24) == 0x60000000 && (4 : Nat) == 4) = false := by decide +kernel
    have stored : C3.store b4 (q + 24) 4 (incValue v) = some {b4 with writes := newWrites} := by
      simp only [C3.store, notMMIO, Bool.false_eq_true, ite_false, w4]
      rfl
    rw [stored]
    rfl
  refine ⟨out, ?_, rfl, rfl, rfl, rfl, rfl⟩
  change C3.run pushPostCopy b2 [.run,.run,.run] = some out
  simp [C3.run, List.foldlM, s3, s4, s5]


theorem postCopyCommit (b : C3.Board) (atStart : b.cpu.pc = 0x4205555c)
    (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true)
    (base : addr b.cpu 8 24 = q + 24) (v : Nat)
    (readable : C3.load b (q+24) 4 = some v)
    (writable : C3.mapped b (q+24) 4 true = true) (bounded : v < modulus) :
    ∃ out, C3.run pushPostCopy b [.run,.run,.run] = some out ∧
      out.cpu.pc = 0x42055562 ∧ out.io = b.io ∧ out.cpu.memory = b.cpu.memory ∧
      out.writes = ((List.range 4).map fun i => (q+24+i, C3.tx (incValue v / 256^i))) ++ b.writes := by
  obtain ⟨out, hr, hp, _, hi, hm, hw⟩ :=
    postCopyCommitWithRegions b atStart ready base v readable writable bounded
  exact ⟨out, hr, hp, hi, hm, hw⟩

-- One-byte SSO path: the exact copy routine takes its single-byte load/store path.
-- These bytes were read from the pinned pair's executable sections.
def copyCtor : C.Image := ⟨0x420371cc, 0x420371cc, [.half 0xd0 0x41, .half 0x79 0x71, .half 0x22 0xd4, .half 0x26 0xd2, .half 0x4a 0xd0, .half 0x2a 0x84, .half 0x06 0xd6, .half 0x21 0x05, .half 0x08 0xc0, .half 0x32 0xce, .half 0xbd 0x47, .full (0x03, 0xa9, 0x05, 0x00), .half 0xb2 0x84, .full (0x63, 0xfb, 0xc7, 0x00), .half 0x81 0x45, .half 0x68 0x08, .half 0x32 0xc6, .full (0xef, 0xf0, 0x6f, 0xd9), .half 0xf2 0x44, .half 0x32 0x46, .half 0x08 0xc0, .half 0x04 0xc4, .half 0xca 0x85, .full (0xef, 0x40, 0x9e, 0xe1), .half 0x1c 0x40, .half 0x44 0xc0, .half 0xa6 0x97, .full (0x23, 0x80, 0x07, 0x00), .half 0xb2 0x50, .half 0x22 0x54, .half 0x92 0x54, .half 0x02 0x59, .half 0x45 0x61, .half 0x82 0x80]⟩
def copyOne : C.Image := ⟨0x4201c018, 0x4201c018, [.half 0x05 0x48, .full (0x63, 0x17, 0x06, 0x01), .full (0x83, 0xc7, 0x05, 0x00), .full (0x23, 0x00, 0xf5, 0x00), .half 0x82 0x80, .half 0x09 0xc6, .full (0x17, 0x63, 0x37, 0xfe), .full (0x67, 0x00, 0xe3, 0xe4), .half 0x82 0x80]⟩
def dst : Nat := front+24
def src : Nat := 0x3fca6500
def srcBytes : Nat := 0x3fca6600
def beforeCopy (byteHex : String) : C3.Board :=
  let b := initial 0x420371cc "6060ca3f"
  { b with
    cpu := {b.cpu with regs := fun r =>
      if r = 1 then 0x4205555c else if r = 2 then stack else
      if r = 8 then q else if r = 10 then dst else if r = 11 then src else 0}
    regions := b.regions ++
      [⟨⟨stack-48, 32, true⟩, "0000000000000000000000000000000000000000000000000000000000000000"⟩,
       ⟨⟨dst, 24, true⟩, "000000000000000000000000000000000000000000000000"⟩,
       ⟨⟨src, 8, false⟩, "0066ca3f01000000"⟩,
       ⟨⟨srcBytes, 1, false⟩, byteHex⟩] }
def copied (byteHex : String) :=
  (C3Segments.run [copyCtor, copyOne, pushPostCopy] (beforeCopy byteHex)
    (List.replicate 34 .run)).map (fun b =>
      (b.cpu.pc, C3.load b (q+24) 4, C3.load b dst 4, C3.load b (dst+4) 4,
       C3.load b (dst+8) 1, C3.load b (dst+9) 1))
theorem oneByteSSOCopyAndCommit :
    copied "31" = some (0x42055562, some (front+48), some (dst+8), some 1, some 49, some 0) :=
  by rfl
theorem changedSourceByteChangesActualCopy :
    copied "32" = some (0x42055562, some (front+48), some (dst+8), some 1, some 50, some 0) :=
  by rfl

#print axioms postCopyCommit
#print axioms oneByteSSOCopyAndCommit
#print axioms changedSourceByteChangesActualCopy

end GatewayQueueLocal
