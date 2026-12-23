import EmonStreamWindows
import EmonBinary

/-!
EM-D, the inner byte consumer in EmonTx::loop. Here and in the chunk
theorem, UART input is sampled from the stack RAM returned by read_array.
The object address is from the EM-D symbol table. Board registers, the
incoming byte, the line length and all previous writes are symbolic.
-/
namespace EmonStream
open RV2Lean Machine.RiscV EmonBinary EmonStreamWindows
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def count := obj + 0x422
def live (b : C3.Board) := (!b.cpu.halted && b.cpu.trap.isNone) = true
def pc (b : C3.Board) (atPC : Nat) :=
  {b with cpu := {b.cpu with pc := atPC}}
def put (b : C3.Board) (atPC : Nat) (d : Reg) (v : Nat) :=
  {b with cpu := {write b.cpu d v with pc := atPC}}
def ld (b : C3.Board) (atPC : Nat) (d : Reg) (p size v : Nat) :=
  {b with cpu := {write b.cpu d v with pc := atPC, events := b.cpu.events ++ [Event.load p size]}}
def newWrites (p size v : Nat) := (List.range size).map fun i => (p+i,C3.tx (v / 256^i))
def st (b : C3.Board) (atPC p size v : Nat) :=
  {b with writes := newWrites p size v ++ b.writes, cpu :=
    {b.cpu with pc := atPC, events := b.cpu.events ++ [Event.store p size v]}}

theorem decoded (code : C.Image) (b : C3.Board) (atPC w : Nat) (i : Instr)
    (same : b.cpu.pc = atPC) (ok : live b)
    (inRange : (code.base ≤ atPC && atPC < modulus && atPC % 2 == 0) = true)
    (fetch : C3.fetch code.text (atPC - code.base) = some (w, i)) :
    C3.step code b .run = C3.execute b w i :=
  C3Segments.step_from_fetch code b w i ok (by rw [same]; exact inRange)
    (by rw [same]; exact fetch)

theorem tiny {x : Nat} (h : x ≤ 65536) : mask (mask x) = x := by
  have hx : x < modulus := by unfold modulus; omega
  simp only [mask, Nat.mod_eq_of_lt hx]

theorem trapFree {b : C3.Board} (ok : live b) : b.cpu.trap = none := by
  simp [live] at ok
  exact ok.2

def classify (x : Nat) : Nat :=
  if x = 13 then 0x4201136c else if x = 10 then 0x420112c0 else 0x42011356

structure LoopRegs (b v : C3.Board) : Prop where
  stack : read v.cpu 2 = read b.cpu 2
  first : read v.cpu 18 = read b.cpu 18
  pending : read v.cpu 20 = read b.cpu 20
  stop : read v.cpu 21 = read b.cpu 21

/-- The linked inner loop loads both inputs and selects one of the three
arms (CR, LF or payload). No branch outcome is supplied. -/
theorem select (b : C3.Board) (n x : Nat)
    (site : b.cpu.pc = 0x4201129c) (ok : live b) (base : read b.cpu 8 = obj)
    (len : C3.load b count 2 = some n) (byte : C3.load b (addr b.cpu 18 0) 1 = some x)
    (hn : n ≤ 1024) (hx : x < 256) :
    ∃ v, C3.run ingest b (List.replicate (if x = 13 then 6 else 8) .run) = some v ∧
      v.cpu.pc = classify x ∧ live v ∧ read v.cpu 8 = obj ∧
      read v.cpu 12 = n ∧ read v.cpu 15 = x ∧ v.writes = b.writes ∧ v.regions = b.regions ∧
      LoopRegs b v := by
  let a := ld b 0x420112a0 12 count 2 n
  let c := put a 0x420112a4 14 1025
  let d := ld c 0x420112a8 15 (addr b.cpu 18 0) 1 x
  let e := pc d 0x420112b4
  let f := put e 0x420112b6 14 13
  have sa : C3.step ingest b .run = some a := by
    rw [decoded ingest b 0x4201129c 4 (.lhu 12 8 1058) site ok (by decide +kernel) (by decide +kernel)]
    have p : addr b.cpu 8 1058 = count := by rw [addr, base]; rfl
    simp only [C3.execute, C3.readMem, p, len]
    change some (ld b (mask (b.cpu.pc + 4)) 12 count 2 n) = _
    rw [site]; rfl
  have sc : C3.step ingest a .run = some c := by
    rw [decoded ingest a 0x420112a0 4 (.addi 14 0 1025) rfl ok (by decide +kernel) (by decide +kernel)]
    rfl
  have sd : C3.step ingest c .run = some d := by
    rw [decoded ingest c 0x420112a4 4 (.lbu 15 18 0) rfl ok (by decide +kernel) (by decide +kernel)]
    have p : C3.load c (addr c.cpu 18 0) 1 = some x := byte
    simp only [C3.execute, C3.readMem, p]
    rfl
  have se : C3.step ingest d .run = some e := by
    rw [decoded ingest d 0x420112a8 4 (.bne 12 14 12) rfl ok (by decide +kernel) (by decide +kernel)]
    have cmp : read d.cpu 12 ≠ read d.cpu 14 := by
      change mask (mask n) ≠ 1025
      rw [tiny (by omega)]; omega
    simp only [C3.execute, C.execute, C.choose, ite_eq_left cmp]; rfl
  have sf : C3.step ingest e .run = some f := by
    rw [decoded ingest e 0x420112b4 2 (.addi 14 0 13) rfl ok (by decide +kernel) (by decide +kernel)]
    have clean : (next (write e.cpu 14 (unsigned (signed32 (read e.cpu 0) + 13)))).trap = none :=
      trapFree ok
    simp only [C3.execute, C.execute, Machine.RiscV.exec, C.data,
      show (2 : Nat) ≠ 4 by decide, ite_false, Option.map_some, clean, Option.isSome_none,
      Bool.false_eq_true]
    rw [← clean]
    rfl
  have sg : C3.step ingest f .run = some (pc f (if x = 13 then 0x4201136c else 0x420112ba)) := by
    rw [decoded ingest f 0x420112b6 4 (.beq 15 14 182) rfl ok (by decide +kernel) (by decide +kernel)]
    have fx : read f.cpu 15 = x := tiny (by omega)
    simp only [C3.execute, C.execute, C.choose, fx, show read f.cpu 14 = 13 from rfl]
    split <;> rfl
  by_cases cr : x = 13
  · rw [ite_eq_left cr] at sg
    refine ⟨pc f 0x4201136c, ?_, by simp [classify,cr,pc], ok, base, tiny (by omega), tiny (by omega), rfl, rfl,
      ⟨rfl,rfl,rfl,rfl⟩⟩
    simp only [ite_eq_left cr]
    change C3.run ingest b [.run,.run,.run,.run,.run,.run] = some (pc f 0x4201136c)
    simp [C3.run, List.foldlM, sa, sc, sd, se, sf, sg]
  · rw [ite_eq_right cr] at sg
    let g := pc f 0x420112ba
    change C3.step ingest f .run = some g at sg
    let h := put g 0x420112bc 14 10
    have sh : C3.step ingest g .run = some h := by
      rw [decoded ingest g 0x420112ba 2 (.addi 14 0 10) rfl ok (by decide +kernel) (by decide +kernel)]
      have clean : (next (write g.cpu 14 (unsigned (signed32 (read g.cpu 0) + 10)))).trap = none :=
        trapFree ok
      simp only [C3.execute, C.execute, Machine.RiscV.exec, C.data,
        show (2 : Nat) ≠ 4 by decide, ite_false, Option.map_some, clean, Option.isSome_none,
        Bool.false_eq_true]
      rw [← clean]
      rfl
    let v := pc h (classify x)
    have sv : C3.step ingest h .run = some v := by
      rw [decoded ingest h 0x420112bc 4 (.bne 15 14 154) rfl ok (by decide +kernel) (by decide +kernel)]
      have xx : read h.cpu 15 = x := tiny (by omega)
      simp only [C3.execute, C.execute, C.choose, xx, show read h.cpu 14 = 10 from rfl, v,
        classify, ite_eq_right cr]
      by_cases lf : x = 10
      · rw [ite_eq_right (not_not_intro lf),ite_eq_left lf]; rfl
      · rw [ite_eq_left lf,ite_eq_right lf]; rfl
    refine ⟨v, ?_, rfl, ok, base, tiny (by omega), tiny (by omega), rfl, rfl,
      ⟨rfl,rfl,rfl,rfl⟩⟩
    rw [ite_eq_right cr]
    change C3.run ingest b [.run,.run,.run,.run,.run,.run,.run,.run] = _
    simp [C3.run, List.foldlM, sa, sc, sd, se, sf, sg, sh, sv]

private theorem offset (v : Nat) (hv : v ≤ 1024) :
    unsigned (signed32 (mask (mask (obj+v))) + 32) = line+v := by
  have small : obj+v < 2147483648 := by unfold obj; omega
  have less : obj+v < 4294967296 := by omega
  unfold mask signed32 sext unsigned modulus line
  simp only [show (2:Nat)^32 = 4294967296 from rfl, show (2:Nat)^(32-1) = 2147483648 from rfl,
    Nat.mod_eq_of_lt less, ite_eq_left small]
  simp only [Int.ofNat_eq_natCast]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private theorem increment (n : Nat) (hn : n ≤ 1024) :
    unsigned (signed32 n + 1) = n + 1 := by
  have small : n < 2147483648 := by omega
  have less : n < 4294967296 := by omega
  unfold signed32 sext unsigned modulus
  simp only [show (2:Nat)^32 = 4294967296 from rfl, show (2:Nat)^(32-1) = 2147483648 from rfl,
    Nat.mod_eq_of_lt less, ite_eq_left small]
  simp only [Int.ofNat_eq_natCast]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- The byte written is the sampled UART byte. The halfword stores
the new length. Its two bytes are the only additional memory writes. -/
theorem appendByte (b : C3.Board) (n x : Nat)
    (site : b.cpu.pc = 0x42011356) (ok : live b) (base : read b.cpu 8 = obj)
    (rn : read b.cpu 12 = n) (rx : read b.cpu 15 = x)
    (hn : n < 1024) (room : C3.mapped b (line+n) 1 true = true)
    (w : C3.mapped b count 2 true = true) :
    ∃ v, C3.run accumulate b [.run,.run,.run,.run,.run,.run] = some v ∧
      v.cpu.pc = 0x4201136c ∧ live v ∧ read v.cpu 8 = obj ∧ v.regions = b.regions ∧
      v.writes = newWrites count 2 (n+1) ++ (newWrites (line+n) 1 x ++ b.writes) ∧
      LoopRegs b v := by
  let a := put b 0x4201135a 14 1023
  let c := pc a 0x4201135e
  let d := put c 0x42011362 14 (obj+n)
  let e := st d 0x42011366 (line+n) 1 x
  let f := put e 0x42011368 12 (n+1)
  let g := st f 0x4201136c count 2 (n+1)
  have sa : C3.step accumulate b .run = some a := by
    rw [decoded accumulate b 0x42011356 4 (.addi 14 0 1023) site ok (by decide +kernel) (by decide +kernel)]
    change some (put b (mask (b.cpu.pc+4)) 14 1023) = _
    rw [site]; rfl
  have sc : C3.step accumulate a .run = some c := by
    rw [decoded accumulate a 0x4201135a 4 (.bltu 14 12 24) rfl ok (by decide +kernel) (by decide +kernel)]
    have cmp : ¬read a.cpu 14 < read a.cpu 12 := by
      change ¬1023 < read b.cpu 12
      rw [rn]
      exact Nat.not_lt.mpr (show n ≤ 1023 by omega)
    simp only [C3.execute, C.execute, C.choose, ite_eq_right cmp]; rfl
  have sd : C3.step accumulate c .run = some d := by
    rw [decoded accumulate c 0x4201135e 4 (.add 14 8 12) rfl ok (by decide +kernel) (by decide +kernel)]
    change some (put c 0x42011362 14 (read b.cpu 8 + read b.cpu 12)) = _
    rw [base, rn]
  have se : C3.step accumulate d .run = some e := by
    rw [decoded accumulate d 0x42011362 4 (.sb 14 15 32) rfl ok (by decide +kernel) (by decide +kernel)]
    have p : addr d.cpu 14 32 = line+n := offset n (by omega)
    have source : read d.cpu 15 = x := rx
    have mapped : C3.mapped d (line+n) 1 true = true := room
    simp only [C3.execute, C3.writeMem, p, source, C3.store,
      show ((line+n == 0x60000000) && (1:Nat) == 4) = false by simp, Bool.false_eq_true, ite_false,
      mapped]
    rfl
  have sf : C3.step accumulate e .run = some f := by
    rw [decoded accumulate e 0x42011366 2 (.addi 12 12 1) rfl ok (by decide +kernel) (by decide +kernel)]
    have r : read e.cpu 12 = n := rn
    have clean : (next (write e.cpu 12 (n+1))).trap = none := trapFree ok
    simp only [C3.execute, C.execute, Machine.RiscV.exec, r, increment n (by omega), C.data,
      show (2 : Nat) ≠ 4 by decide, ite_false, Option.map_some, clean, Option.isSome_none,
      Bool.false_eq_true]
    rw [← clean]; rfl
  have sg : C3.step accumulate f .run = some g := by
    rw [decoded accumulate f 0x42011368 4 (.sh 8 12 1058) rfl ok (by decide +kernel) (by decide +kernel)]
    have p : addr f.cpu 8 1058 = count := by change addr b.cpu 8 1058 = _; rw [addr, base]; rfl
    have source : read f.cpu 12 = n+1 := tiny (by omega)
    have mapped : C3.mapped f count 2 true = true := w
    simp only [C3.execute, C3.writeMem, p, source, C3.store,
      show ((count == 0x60000000) && (2:Nat) == 4) = false by decide, Bool.false_eq_true, ite_false, mapped]
    rfl
  refine ⟨g, ?_, rfl, ok, base, rfl, rfl,⟨rfl,rfl,rfl,rfl⟩⟩
  simp [C3.run, List.foldlM, sa, sc, sd, se, sf, sg]

/-- The LF path resets the count, writes the NUL terminator, and
passes both the original length and buffer address to the next block. -/
theorem endLine (b : C3.Board) (n : Nat)
    (site : b.cpu.pc = 0x420112c0) (ok : live b) (base : read b.cpu 8 = obj)
    (rn : read b.cpu 12 = n) (hn : n ≤ 1024)
    (room : C3.mapped b (line+n) 1 true = true)
    (w : C3.mapped b count 2 true = true) :
    ∃ v, C3.run ingest b [.run,.run,.run,.run,.run,.run,.run] = some v ∧
      v.cpu.pc = 0x420112da ∧ live v ∧ read v.cpu 8 = obj ∧ read v.cpu 9 = n ∧
      read v.cpu 19 = line ∧ v.regions = b.regions ∧
      v.writes = newWrites (line+n) 1 0 ++ (newWrites count 2 0 ++ b.writes) := by
  let a := st b 0x420112c4 count 2 0
  let c := put a 0x420112c8 15 1025
  let d := pc c 0x420112cc
  let e := put d 0x420112d0 15 (obj+n)
  let f := st e 0x420112d4 (line+n) 1 0
  let g := put f 0x420112d6 9 (0+n)
  let h := put g 0x420112da 19 line
  have sa : C3.step ingest b .run = some a := by
    rw [decoded ingest b 0x420112c0 4 (.sh 8 0 1058) site ok (by decide +kernel) (by decide +kernel)]
    have p : addr b.cpu 8 1058 = count := by rw [addr, base]; rfl
    simp only [C3.execute, C3.writeMem, p, C3.store,
      show ((count == 0x60000000) && (2:Nat) == 4) = false by decide, Bool.false_eq_true, ite_false, w]
    change some (st b (mask (b.cpu.pc+4)) count 2 0) = _
    rw [site]; rfl
  have sc : C3.step ingest a .run = some c := by
    rw [decoded ingest a 0x420112c4 4 (.addi 15 0 1025) rfl ok (by decide +kernel) (by decide +kernel)]
    rfl
  have sd : C3.step ingest c .run = some d := by
    rw [decoded ingest c 0x420112c8 4 (.bltu 15 12 164) rfl ok (by decide +kernel) (by decide +kernel)]
    have cmp : ¬read c.cpu 15 < read c.cpu 12 := by
      change ¬1025 < read b.cpu 12
      rw [rn]
      exact Nat.not_lt.mpr (show n ≤ 1025 by omega)
    simp only [C3.execute, C.execute, C.choose, ite_eq_right cmp]; rfl
  have se : C3.step ingest d .run = some e := by
    rw [decoded ingest d 0x420112cc 4 (.add 15 8 12) rfl ok (by decide +kernel) (by decide +kernel)]
    change some (put d 0x420112d0 15 (read b.cpu 8 + read b.cpu 12)) = _
    rw [base,rn]
  have sf : C3.step ingest e .run = some f := by
    rw [decoded ingest e 0x420112d0 4 (.sb 15 0 32) rfl ok (by decide +kernel) (by decide +kernel)]
    have p : addr e.cpu 15 32 = line+n := offset n hn
    have mapped : C3.mapped e (line+n) 1 true = true := room
    simp only [C3.execute, C3.writeMem, p, C3.store,
      show ((line+n == 0x60000000) && (1:Nat) == 4) = false by simp, Bool.false_eq_true, ite_false,
      mapped]
    rfl
  have sg : C3.step ingest f .run = some g := by
    rw [decoded ingest f 0x420112d4 2 (.add 9 0 12) rfl ok (by decide +kernel) (by decide +kernel)]
    have r : read f.cpu 12 = n := rn
    have clean : (next (write f.cpu 9 (0+n))).trap = none := trapFree ok
    simp only [C3.execute, C.execute, Machine.RiscV.exec, r, show read f.cpu 0 = 0 from rfl, C.data,
      show (2 : Nat) ≠ 4 by decide, ite_false, Option.map_some, clean, Option.isSome_none,
      Bool.false_eq_true]
    rw [← clean]; rfl
  have sh : C3.step ingest g .run = some h := by
    rw [decoded ingest g 0x420112d6 4 (.addi 19 8 32) rfl ok (by decide +kernel) (by decide +kernel)]
    have r : read g.cpu 8 = obj := base
    simp only [C3.execute, C.execute, Machine.RiscV.exec, r]
    rfl
  refine ⟨h, ?_, rfl, ok, base, ?_, rfl, rfl, rfl⟩
  · simp [C3.run, List.foldlM, sa, sc, sd, se, sf, sg, sh]
  · change mask (mask (0+n)) = n
    rw [Nat.zero_add, tiny (by omega)]

#print axioms select
#print axioms appendByte
#print axioms endLine
end EmonStream
