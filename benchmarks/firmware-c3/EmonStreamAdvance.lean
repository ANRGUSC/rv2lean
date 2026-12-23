import EmonStreamChunks

/-!
EM-D loop tail after CR or a successful buffer append. The loaded count
does not trigger overflow. A null candidate line bypasses the callbacks,
the stack cursor increments by one, and the end test distinguishes another
byte from another read. No driver or logger model occurs on this path.
-/
namespace EmonStream
open RV2Lean Machine.RiscV EmonBinary EmonStreamWindows
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def skipCallback (b : C3.Board) := do
  let cleared ← C3.run accumulate b [.run,.run,.run]
  C3.run ingest cleared [.run,.run,.run,.run]

theorem skipCallbackCorrect {b : C3.Board} {n : Nat}
    (site : b.cpu.pc = 0x4201136c) (ok : live b) (base : read b.cpu 8 = obj)
    (len : C3.load b count 2 = some n) (bound : n ≤ 1024) :
    ∃ v, skipCallback b = some v ∧ v.cpu.pc = 0x4201133e ∧ live v ∧
      read v.cpu 8 = obj ∧ read v.cpu 18 = read b.cpu 18 ∧ read v.cpu 21 = read b.cpu 21 ∧
      read v.cpu 20 = read b.cpu 20 ∧ read v.cpu 2 = read b.cpu 2 ∧
      v.regions = b.regions ∧ v.writes = b.writes := by
  let a := put b 0x4201136e 9 0
  let c := put a 0x42011370 19 0
  let d := pc c 0x420112da
  let e := ld d 0x420112de 14 count 2 n
  let f := put e 0x420112e2 15 1025
  let g := pc f 0x420112f0
  let v := pc g 0x4201133e
  have sa : C3.step accumulate b .run = some a := by
    rw [decoded accumulate b 0x4201136c 2 (.addi 9 0 0) site ok (by decide +kernel) (by decide +kernel)]
    have clean : (next (write b.cpu 9 (unsigned (signed32 (read b.cpu 0) + 0)))).trap = none :=
      trapFree ok
    simp only [C3.execute,C.execute,Machine.RiscV.exec,C.data,show (2:Nat) ≠ 4 by decide,ite_false,
      Option.map_some,clean,Option.isSome_none,Bool.false_eq_true]
    rw [← clean,site]; rfl
  have sc : C3.step accumulate a .run = some c := by
    rw [decoded accumulate a 0x4201136e 2 (.addi 19 0 0) rfl ok (by decide +kernel) (by decide +kernel)]
    have clean : (next (write a.cpu 19 (unsigned (signed32 (read a.cpu 0) + 0)))).trap = none :=
      trapFree ok
    simp only [C3.execute,C.execute,Machine.RiscV.exec,C.data,show (2:Nat) ≠ 4 by decide,ite_false,
      Option.map_some,clean,Option.isSome_none,Bool.false_eq_true]
    rw [← clean]; rfl
  have sd : C3.step accumulate c .run = some d := by
    rw [decoded accumulate c 0x42011370 2 (.jal 0 (-150)) rfl ok (by decide +kernel) (by decide +kernel)]
    have target : unsigned (Int.ofNat c.cpu.pc + -150) = 0x420112da := by
      rw [show c.cpu.pc = 0x42011370 from rfl]; decide +kernel
    simp only [C3.execute,C.execute,C.jumpTo,target,show (0x420112da:Nat)%2 = 0 from rfl,
      ite_true,Option.map_some]; rfl
  have se : C3.step ingest d .run = some e := by
    rw [decoded ingest d 0x420112da 4 (.lhu 14 8 1058) rfl ok (by decide +kernel) (by decide +kernel)]
    have addrEq : addr d.cpu 8 1058 = count := by
      rw [addr,show read d.cpu 8 = obj from base]; rfl
    have loaded : C3.load d count 2 = some n := len
    simp only [C3.execute,C3.readMem,addrEq,loaded]; rfl
  have sf : C3.step ingest e .run = some f := by
    rw [decoded ingest e 0x420112de 4 (.addi 15 0 1025) rfl ok (by decide +kernel) (by decide +kernel)]
    rfl
  have sg : C3.step ingest f .run = some g := by
    rw [decoded ingest f 0x420112e2 4 (.bne 14 15 14) rfl ok (by decide +kernel) (by decide +kernel)]
    have cmp : read f.cpu 14 ≠ read f.cpu 15 := by
      change mask (mask n) ≠ 1025
      unfold mask modulus
      omega
    simp only [C3.execute,C.execute,C.choose,ite_eq_left cmp]; rfl
  have sv : C3.step ingest g .run = some v := by
    rw [decoded ingest g 0x420112f0 4 (.beq 19 0 78) rfl ok (by decide +kernel) (by decide +kernel)]
    rfl
  refine ⟨v,?_,rfl,ok,base,rfl,rfl,rfl,rfl,rfl,rfl⟩
  simp [skipCallback,C3.run,List.foldlM,sa,sc,sd,se,sf,sg,sv]

private theorem incrementCursor (p : Nat) (low : p < 2147483648) :
    unsigned (signed32 p + 1) = p+1 := by
  have less : p < 4294967296 := by omega
  unfold signed32 sext unsigned modulus
  simp only [show (2:Nat)^32 = 4294967296 from rfl, show (2:Nat)^(32-1) = 2147483648 from rfl,
    Nat.mod_eq_of_lt less, ite_eq_left low]
  simp only [Int.ofNat_eq_natCast]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

def loopTail (b : C3.Board) := do
  let skipped ← skipCallback b
  let moved ← C3.run advance skipped [.run,.run]
  C3.step receive moved .run

theorem loopTailCorrect {b : C3.Board} {n p stop : Nat}
    (site : b.cpu.pc = 0x4201136c) (ok : live b) (base : read b.cpu 8 = obj)
    (len : C3.load b count 2 = some n) (bound : n ≤ 1024)
    (cursor : read b.cpu 18 = p) (endPtr : read b.cpu 21 = stop)
    (inRange : p < stop) (ram : stop < 2147483648) :
    ∃ v, loopTail b = some v ∧ v.cpu.pc = (if p+1 = stop then 0x42011272 else 0x4201129c) ∧
      live v ∧ read v.cpu 8 = obj ∧ read v.cpu 18 = p+1 ∧ read v.cpu 21 = stop ∧
      read v.cpu 20 = read b.cpu 20 ∧ read v.cpu 2 = read b.cpu 2 ∧
      v.regions = b.regions ∧ v.writes = b.writes := by
  obtain ⟨a,run,here,ready,r8,r18,r21,r20,r2,regions,writes⟩ :=
    skipCallbackCorrect site ok base len bound
  let c := put a 0x42011340 18 (p+1)
  let d := pc c 0x42011298
  let v := pc d (if p+1 = stop then 0x42011272 else 0x4201129c)
  have sc : C3.step advance a .run = some c := by
    rw [decoded advance a 0x4201133e 2 (.addi 18 18 1) here ready (by decide +kernel) (by decide +kernel)]
    have clean : (next (write a.cpu 18 (p+1))).trap = none := trapFree ready
    simp only [C3.execute,C.execute,Machine.RiscV.exec,r18,cursor,incrementCursor p (by omega),C.data,
      show (2:Nat) ≠ 4 by decide,ite_false,Option.map_some,clean,Option.isSome_none,Bool.false_eq_true]
    rw [← clean,here]; rfl
  have sd : C3.step advance c .run = some d := by
    rw [decoded advance c 0x42011340 2 (.jal 0 (-168)) rfl ready (by decide +kernel) (by decide +kernel)]
    have target : unsigned (Int.ofNat c.cpu.pc + -168) = 0x42011298 := by
      rw [show c.cpu.pc = 0x42011340 from rfl]; decide +kernel
    simp only [C3.execute,C.execute,C.jumpTo,target,show (0x42011298:Nat)%2 = 0 from rfl,
      ite_true,Option.map_some]; rfl
  have first : read d.cpu 18 = p+1 := by
    change mask (mask (p+1)) = _
    unfold mask modulus
    omega
  have last : read d.cpu 21 = stop := r21.trans endPtr
  have sv : C3.step receive d .run = some v := by
    rw [decoded receive d 0x42011298 4 (.beq 18 21 (-38)) rfl ready (by decide +kernel) (by decide +kernel)]
    simp only [C3.execute,C.execute,C.choose,first,last,v]
    split <;> rfl
  refine ⟨v,?_,rfl,ready,r8,first,last,r20,r2,regions,writes⟩
  simp [loopTail,run,C3.run,List.foldlM,sc,sd,sv]

#print axioms loopTailCorrect
end EmonStream
