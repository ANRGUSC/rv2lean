import GatewayAdmissionCore

/-!
The compiled GW-D iterator difference used before the consumer acquires
the mutex. The links point into a contiguous deque map. No ordering on
payload addresses is needed. The arithmetic allows arbitrarily many linked
blocks up to signed pointer-difference and length limits. The returned count
describes the two iterators at sampling time only.
-/
namespace GatewayAdmission
open Machine.RiscV RV2Lean GatewayQueueLocal GatewayDeque GatewayGuard
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem writeValue {b : C3.Board} {r : Reg} {v u pc : Nat}
    (same : mask v = mask u) : put b r v pc = put b r u pc := by
  simp [put,write,same]

private theorem exactMasked (x : Nat) : mask (mask x) = mask x :=
  Nat.mod_mod x modulus

/-- The segment itself determines the block difference and offset equation. -/
theorem segmentLength {i j : Pos} {xs : List Pos} (s : Segment i xs j) :
    ∃ k, j.link = i.link + 4*k ∧ xs.length + i.index = 21*k + j.index := by
  induction s with
  | nil => exact ⟨0,by simp,by simp⟩
  | @cons i xs j _ ih =>
    obtain ⟨k,hk,hl⟩ := ih
    simp only [List.length_cons]
    by_cases h : i.index = 20
    · simp [Pos.succ,h] at hk hl
      exact ⟨k+1,by omega,by omega⟩
    · simp [Pos.succ,h] at hk hl
      exact ⟨k,by omega,by omega⟩

private theorem positiveShift (k n : Nat) (num : n = 2 ∨ n = 3)
    (h : 2^n*k < 2147483648) : unsigned (signed32 (2^n*k) / 2^n) = k := by
  change (((if (2^n*k) % 4294967296 < 2147483648 then (((2^n*k) % 4294967296 : Nat) : Int)
    else (((2^n*k) % 4294967296 : Nat) : Int) - 4294967296) / 2^n) % 4294967296).toNat = _
  rcases num with rfl | rfl <;> split <;> omega

/-- Each string slot occupies 24 bytes. The compiler divides an exact
multiple of 24 by shifting three places and multiplying by the inverse
of three modulo 2^32. -/
private theorem exactThird (x : Nat) (h : x ≤ 21) : mask (3*x*0xaaaaaaab) = x := by
  change 3*x*2863311531 % 4294967296 = x
  omega

private theorem arithmetic {k lo hi n : Nat}
    (h : n + lo = 21*k + hi) (loOk : lo < 21) (nOk : n < modulus) :
    mask ((21-lo) + mask (mask (mask (4294967295 + k) * 21) + hi)) = n := by
  unfold mask modulus at *
  omega

private theorem unchanged {m b c p i} (a : At m b p i)
    (reg : c.regions = b.regions) (wr : c.writes = b.writes) : At m c p i :=
  ⟨a.valid, (sameLoads reg wr _ _).trans a.cur, (sameLoads reg wr _ _).trans a.first,
    (sameLoads reg wr _ _).trans a.last, (sameLoads reg wr _ _).trans a.node⟩

/-- The first nine instructions read only the two links and the back
block pointer. The value of the back cursor is still unobserved. -/
def linksCPU (b : C3.Board) (a z base k : Nat) :=
  let b1 := ld b 14 z (q+36) 0x420523b2
  let b2 := ld b1 15 a (q+20) 0x420523b4
  let b3 := ld b2 13 base (q+28) 0x420523b6
  let b4 := put b3 15 (4*k) 0x420523ba
  let b5 := put b4 15 k 0x420523bc
  let b6 := put b5 14 1 0x420523c0
  let b7 := put b6 15 (4294967295+k) 0x420523c2
  let b8 := put b7 14 21 0x420523c4
  (put b8 15 (mask (4294967295+k) * 21) 0x420523c8).cpu

/-- Compute 21 times the number of intervening blocks, modulo 2^32.
On one block k = 0, so the subtraction deliberately wraps. -/
theorem distanceNodes {m : Blocks} {b : C3.Board} {i j : Pos} {xs : List Pos}
    (lo : At m b (q+8) i) (hi : At m b (q+24) j) (seg : Segment i xs j)
    (site : b.cpu.pc = 0x420523b0) (live : GatewayFIFO.ready b)
    (front : read b.cpu 11 = q+8) (back : read b.cpu 10 = q+24)
    (allocated : j.link ≠ 0) (bounded : j.link < modulus)
    (size : xs.length < 2147483648) :
    ∃ c k, runN GatewayEdge.distance b 9 = some c ∧ c.cpu.pc = 0x420523c8 ∧
      xs.length + i.index = 21*k + j.index ∧ read c.cpu 15 = mask (mask (4294967295 + k) * 21) ∧
      read c.cpu 13 = mask (mask (m j.link)) ∧ read c.cpu 10 = q+24 ∧ read c.cpu 11 = q+8 ∧
      read c.cpu 1 = read b.cpu 1 ∧ read c.cpu 3 = read b.cpu 3 ∧ GatewayFIFO.ready c ∧
      c.regions = b.regions ∧ c.writes = b.writes ∧ c.io = b.io ∧
      c = {b with cpu := linksCPU b i.link j.link (m j.link) k} := by
  obtain ⟨k,offset,len⟩ := segmentLength seg
  have validLo := lo.valid
  have validHi := hi.valid
  have linkDiff : mask (j.link + modulus - i.link) = 4*k := by
    unfold mask modulus at *
    omega
  let b1 := ld b 14 (j.link) (q+36) 0x420523b2
  have h1 : C3.step GatewayEdge.distance b .run = some b1 := by
    rw [resolve GatewayEdge.distance b 0x420523b0 2 (.lw 14 10 12) site live
      (by decide +kernel) (by decide +kernel)]
    exact lw b 2 10 14 12 (j.link) (q+36) 0x420523b2
      (by change addr b.cpu 10 12 = _; unfold addr; rw [back]; decide +kernel)
      hi.node (by rw [site]; decide +kernel)
  let b2 := ld b1 15 (i.link) (q+20) 0x420523b4
  have h2 : C3.step GatewayEdge.distance b1 .run = some b2 := by
    rw [resolve GatewayEdge.distance b1 0x420523b2 2 (.lw 15 11 12) rfl live
      (by decide +kernel) (by decide +kernel)]
    exact lw b1 2 11 15 12 (i.link) (q+20) 0x420523b4
      (by change addr b.cpu 11 12 = _; unfold addr; rw [front]; decide +kernel)
      lo.node rfl
  let b3 := ld b2 13 (m j.link) (q+28) 0x420523b6
  have h3 : C3.step GatewayEdge.distance b2 .run = some b3 := by
    rw [resolve GatewayEdge.distance b2 0x420523b4 2 (.lw 13 10 4) rfl live
      (by decide +kernel) (by decide +kernel)]
    exact lw b2 2 10 13 4 (m j.link) (q+28) 0x420523b6
      (by change addr b.cpu 10 4 = _; unfold addr; rw [back]; decide +kernel)
      hi.first rfl
  let b4 := put b3 15 (4*k) 0x420523ba
  have h4 : C3.step GatewayEdge.distance b3 .run = some b4 := by
    rw [resolve GatewayEdge.distance b3 0x420523b6 4 (.sub 15 14 15) rfl live
      (by decide +kernel) (by decide +kernel)]
    have r14 : read b3.cpu 14 = j.link := exactWord bounded
    have r15 : read b3.cpu 15 = i.link := exactWord (by omega : i.link < modulus)
    simp only [C3.execute, C.execute, Machine.RiscV.exec, r14, r15]
    rw [alu b3 4 15 (j.link + modulus - i.link) 0x420523ba live rfl]
    exact congrArg some (writeValue (linkDiff.trans (Nat.mod_eq_of_lt (by omega : 4*k < modulus)).symm))
  let b5 := put b4 15 (k) 0x420523bc
  have h5 : C3.step GatewayEdge.distance b4 .run = some b5 := by
    rw [resolve GatewayEdge.distance b4 0x420523ba 2 (.srai 15 15 2) rfl live
      (by decide +kernel) (by decide +kernel)]
    have r15 : read b4.cpu 15 = 4*k := exactWord (by omega : 4*k < modulus)
    simp only [C3.execute, C.execute, Machine.RiscV.exec, r15]
    rw [positiveShift k 2 (.inl rfl) (by omega)]
    rw [alu b4 2 15 (k) 0x420523bc live rfl]
  let b6 := put b5 14 (1) 0x420523c0
  have h6 : C3.step GatewayEdge.distance b5 .run = some b6 := by
    rw [resolve GatewayEdge.distance b5 0x420523bc 4 (.sltu 14 0 14) rfl live
      (by decide +kernel) (by decide +kernel)]
    have r14 : read b5.cpu 14 = j.link := exactWord bounded
    simp only [C3.execute, C.execute, Machine.RiscV.exec, r14]
    rw [show read b5.cpu 0 = 0 from rfl, ite_eq_left (Nat.pos_of_ne_zero allocated)]
    rw [alu b5 4 14 (1) 0x420523c0 live rfl]
  let b7 := put b6 15 (4294967295 + k) 0x420523c2
  have h7 : C3.step GatewayEdge.distance b6 .run = some b7 := by
    rw [resolve GatewayEdge.distance b6 0x420523c0 2 (.sub 15 15 14) rfl live
      (by decide +kernel) (by decide +kernel)]
    have r15 : read b6.cpu 15 = k := exactWord (by omega : k < modulus)
    have r14 : read b6.cpu 14 = 1 := exactWord (by decide : 1 < modulus)
    simp only [C3.execute, C.execute, Machine.RiscV.exec, r15, r14]
    rw [show k + modulus - 1 = 4294967295 + k by unfold modulus; omega]
    rw [alu b6 2 15 (4294967295 + k) 0x420523c2 live rfl]
  let b8 := put b7 14 (21) 0x420523c4
  have h8 : C3.step GatewayEdge.distance b7 .run = some b8 := by
    rw [resolve GatewayEdge.distance b7 0x420523c2 2 (.addi 14 0 21) rfl live
      (by decide +kernel) (by decide +kernel)]
    simp only [C3.execute, C.execute, Machine.RiscV.exec]
    rw [show read b7.cpu 0 = 0 from rfl, show unsigned (signed32 0 + 21) = 21 by decide +kernel]
    exact alu b7 2 14 21 0x420523c4 live rfl
  let b9 := put b8 15 (mask (4294967295 + k) * 21) 0x420523c8
  have h9 : C3.step GatewayEdge.distance b8 .run = some b9 := by
    rw [resolve GatewayEdge.distance b8 0x420523c4 4 (.mul 15 15 14) rfl live
      (by decide +kernel) (by decide +kernel)]
    have r15 : read b8.cpu 15 = mask (4294967295 + k) := exactMasked (4294967295 + k)
    have r14 : read b8.cpu 14 = 21 := exactWord (by decide : 21 < modulus)
    simp only [C3.execute, C.execute, Machine.RiscV.exec, r15, r14]
    rw [alu b8 4 15 (mask (4294967295 + k) * 21) 0x420523c8 live rfl]
  refine ⟨b9,k,?_,rfl,len,exactMasked (mask (4294967295 + k) * 21),rfl,
    back,front,rfl,rfl,live,rfl,rfl,rfl,rfl⟩
  change C3.run GatewayEdge.distance b [.run,.run,.run,.run,.run,.run,.run,.run,.run] = _
  simp [C3.run, List.foldlM, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Add the offset of the final iterator in its block. -/
private theorem finish {m : Blocks} {b : C3.Board} {i j : Pos} {k : Nat}
    (lo : At m b (q+8) i) (hi : At m b (q+24) j)
    (site : b.cpu.pc = 0x420523c8) (live : GatewayFIFO.ready b)
    (front : read b.cpu 11 = q+8) (back : read b.cpu 10 = q+24)
    (first : read b.cpu 13 = m j.link)
    (blocks : read b.cpu 15 = mask (mask (4294967295 + k) * 21))
    (hiRoom : m j.link + 504 < modulus) :
    ∃ c, runN GatewayEdge.distance b 8 = some c ∧ c.cpu.pc = 0x420523de ∧
      read c.cpu 15 = mask (mask (mask (4294967295 + k) * 21) + j.index) ∧
      read c.cpu 10 = mask (mask (m i.link+504)) ∧ read c.cpu 11 = q+8 ∧ read c.cpu 13 = 0xaaaaaaab ∧
      read c.cpu 1 = read b.cpu 1 ∧ read c.cpu 3 = read b.cpu 3 ∧ GatewayFIFO.ready c ∧
      c.regions = b.regions ∧ c.writes = b.writes ∧ c.io = b.io := by
  have validHi := hi.valid
  have hiCur : j.slot m < modulus := by unfold Pos.slot; omega
  have hiDiff : mask (j.slot m + modulus - m j.link) = 8*(3*j.index) := by
    unfold Pos.slot mask modulus at *
    omega
  let b10 := ld b 14 (j.slot m) (q+24) 0x420523ca
  have h10 : C3.step GatewayEdge.distance b .run = some b10 := by
    rw [resolve GatewayEdge.distance b 0x420523c8 2 (.lw 14 10 0) site live
      (by decide +kernel) (by decide +kernel)]
    exact lw b 2 10 14 0 (j.slot m) (q+24) 0x420523ca
      (by change addr b.cpu 10 0 = _; unfold addr; rw [back]; decide +kernel)
      hi.cur (by rw [site]; decide +kernel)
  let b11 := ld b10 10 (m i.link + 504) (q+16) 0x420523cc
  have h11 : C3.step GatewayEdge.distance b10 .run = some b11 := by
    rw [resolve GatewayEdge.distance b10 0x420523ca 2 (.lw 10 11 8) rfl live
      (by decide +kernel) (by decide +kernel)]
    exact lw b10 2 11 10 8 (m i.link + 504) (q+16) 0x420523cc
      (by change addr b.cpu 11 8 = _; unfold addr; rw [front]; decide +kernel)
      lo.last rfl
  let b12 := put b11 14 (8*(3*j.index)) 0x420523ce
  have h12 : C3.step GatewayEdge.distance b11 .run = some b12 := by
    rw [resolve GatewayEdge.distance b11 0x420523cc 2 (.sub 14 14 13) rfl live
      (by decide +kernel) (by decide +kernel)]
    have r14 : read b11.cpu 14 = j.slot m := exactWord hiCur
    have r13 : read b11.cpu 13 = m j.link := first
    simp only [C3.execute, C.execute, Machine.RiscV.exec, r14, r13]
    rw [alu b11 2 14 (j.slot m + modulus - m j.link) 0x420523ce live rfl]
    exact congrArg some (writeValue (hiDiff.trans (Nat.mod_eq_of_lt (by change 8*(3*j.index)<4294967296; omega : 8*(3*j.index) < modulus)).symm))
  let b13 := put b12 13 (0xaaaab000) 0x420523d2
  have h13 : C3.step GatewayEdge.distance b12 .run = some b13 := by
    rw [resolve GatewayEdge.distance b12 0x420523ce 4 (.lui 13 699051) rfl live
      (by decide +kernel) (by decide +kernel)]
    simp only [C3.execute, C.execute, Machine.RiscV.exec]
    rw [alu b12 4 13 (0xaaaab000) 0x420523d2 live rfl]
  let b14 := put b13 13 (0xaaaaaaab) 0x420523d6
  have h14 : C3.step GatewayEdge.distance b13 .run = some b14 := by
    rw [resolve GatewayEdge.distance b13 0x420523d2 4 (.addi 13 13 (-1365)) rfl live
      (by decide +kernel) (by decide +kernel)]
    have r13 : read b13.cpu 13 = 0xaaaab000 := exactWord (by decide : 0xaaaab000 < modulus)
    simp only [C3.execute, C.execute, Machine.RiscV.exec, r13]
    rw [show unsigned (signed32 0xaaaab000 + (-1365)) = 0xaaaaaaab by decide +kernel]
    exact alu b13 4 13 0xaaaaaaab 0x420523d6 live rfl
  let b15 := put b14 14 (3*j.index) 0x420523d8
  have h15 : C3.step GatewayEdge.distance b14 .run = some b15 := by
    rw [resolve GatewayEdge.distance b14 0x420523d6 2 (.srai 14 14 3) rfl live
      (by decide +kernel) (by decide +kernel)]
    have r14 : read b14.cpu 14 = 8*(3*j.index) := exactWord (by change 8*(3*j.index)<4294967296; omega)
    simp only [C3.execute, C.execute, Machine.RiscV.exec, r14]
    rw [positiveShift (3*j.index) 3 (.inr rfl) (by omega)]
    rw [alu b14 2 14 (3*j.index) 0x420523d8 live rfl]
  let b16 := put b15 14 (j.index) 0x420523dc
  have h16 : C3.step GatewayEdge.distance b15 .run = some b16 := by
    rw [resolve GatewayEdge.distance b15 0x420523d8 4 (.mul 14 14 13) rfl live
      (by decide +kernel) (by decide +kernel)]
    have r14 : read b15.cpu 14 = 3*j.index := exactWord (by change 3*j.index<4294967296; omega)
    have r13 : read b15.cpu 13 = 0xaaaaaaab := exactWord (by decide : 0xaaaaaaab < modulus)
    simp only [C3.execute, C.execute, Machine.RiscV.exec, r14, r13]
    rw [alu b15 4 14 (3*j.index*0xaaaaaaab) 0x420523dc live rfl]
    exact congrArg some (writeValue ((exactThird _ (by omega : j.index ≤ 21)).trans (Nat.mod_eq_of_lt (by change j.index < 4294967296; omega : j.index < modulus)).symm))
  let b17 := put b16 15 (mask (mask (4294967295 + k) * 21) + j.index) 0x420523de
  have h17 : C3.step GatewayEdge.distance b16 .run = some b17 := by
    rw [resolve GatewayEdge.distance b16 0x420523dc 2 (.add 15 15 14) rfl live
      (by decide +kernel) (by decide +kernel)]
    have r15 : read b16.cpu 15 = mask (mask (4294967295 + k) * 21) := blocks
    have r14 : read b16.cpu 14 = j.index := exactWord (by change j.index < 4294967296; omega)
    simp only [C3.execute, C.execute, Machine.RiscV.exec, r15, r14]
    rw [alu b16 2 15 (mask (mask (4294967295 + k) * 21) + j.index) 0x420523de live rfl]
  refine ⟨b17,?_,rfl,exactMasked (mask (mask (4294967295 + k) * 21) + j.index),rfl,
    front,rfl,rfl,rfl,live,rfl,rfl,rfl⟩
  change C3.run GatewayEdge.distance b [.run,.run,.run,.run,.run,.run,.run,.run] = _
  simp [C3.run, List.foldlM, h10, h11, h12, h13, h14, h15, h16, h17]

/-- Add the rest of the first block and execute the return. -/
private theorem rest {m : Blocks} {b : C3.Board} {i j : Pos} {k : Nat} {xs : List Pos}
    (lo : At m b (q+8) i) (site : b.cpu.pc = 0x420523de) (live : GatewayFIFO.ready b)
    (front : read b.cpu 11 = q+8) (link : read b.cpu 1 = 0x42054054)
    (partialSum : read b.cpu 15 = mask (mask (mask (4294967295 + k) * 21) + j.index))
    (last : read b.cpu 10 = m i.link+504) (factor : read b.cpu 13 = 0xaaaaaaab)
    (loRoom : m i.link + 504 < modulus)
    (len : xs.length + i.index = 21*k + j.index) (size : xs.length < 2147483648) :
    ∃ out, runN GatewayEdge.distance b 6 = some out ∧ out.cpu.pc = 0x42054054 ∧
      read out.cpu 10 = xs.length ∧ read out.cpu 3 = read b.cpu 3 ∧ GatewayFIFO.ready out ∧
      out.regions = b.regions ∧ out.writes = b.writes ∧ out.io = b.io := by
  have validLo := lo.valid
  have loCur : i.slot m < modulus := by unfold Pos.slot; omega
  have loDiff : mask (m i.link + 504 + modulus - i.slot m) = 8*(3*(21-i.index)) := by
    unfold Pos.slot mask modulus at *
    omega
  have lengthBound : xs.length < modulus := by change xs.length < 4294967296; omega
  let b18 := ld b 14 (i.slot m) (q+8) 0x420523e0
  have h18 : C3.step GatewayEdge.distance b .run = some b18 := by
    rw [resolve GatewayEdge.distance b 0x420523de 2 (.lw 14 11 0) site live
      (by decide +kernel) (by decide +kernel)]
    exact lw b 2 11 14 0 (i.slot m) (q+8) 0x420523e0
      (by change addr b.cpu 11 0 = _; unfold addr; rw [front]; decide +kernel)
      lo.cur (by rw [site]; decide +kernel)
  let b19 := put b18 10 (8*(3*(21-i.index))) 0x420523e2
  have h19 : C3.step GatewayEdge.distance b18 .run = some b19 := by
    rw [resolve GatewayEdge.distance b18 0x420523e0 2 (.sub 10 10 14) rfl live
      (by decide +kernel) (by decide +kernel)]
    have r10 : read b18.cpu 10 = m i.link + 504 := last
    have r14 : read b18.cpu 14 = i.slot m := exactWord loCur
    simp only [C3.execute, C.execute, Machine.RiscV.exec, r10, r14]
    rw [alu b18 2 10 (m i.link + 504 + modulus - i.slot m) 0x420523e2 live rfl]
    exact congrArg some (writeValue (loDiff.trans (Nat.mod_eq_of_lt (by change 8*(3*(21-i.index))<4294967296; omega : 8*(3*(21-i.index)) < modulus)).symm))
  let b20 := put b19 10 (3*(21-i.index)) 0x420523e4
  have h20 : C3.step GatewayEdge.distance b19 .run = some b20 := by
    rw [resolve GatewayEdge.distance b19 0x420523e2 2 (.srai 10 10 3) rfl live
      (by decide +kernel) (by decide +kernel)]
    have r10 : read b19.cpu 10 = 8*(3*(21-i.index)) := exactWord (by change 8*(3*(21-i.index))<4294967296; omega)
    simp only [C3.execute, C.execute, Machine.RiscV.exec, r10]
    rw [positiveShift (3*(21-i.index)) 3 (.inr rfl) (by omega)]
    rw [alu b19 2 10 (3*(21-i.index)) 0x420523e4 live rfl]
  let b21 := put b20 10 (21-i.index) 0x420523e8
  have h21 : C3.step GatewayEdge.distance b20 .run = some b21 := by
    rw [resolve GatewayEdge.distance b20 0x420523e4 4 (.mul 10 10 13) rfl live
      (by decide +kernel) (by decide +kernel)]
    have r10 : read b20.cpu 10 = 3*(21-i.index) := exactWord (by change 3*(21-i.index)<4294967296; omega)
    have r13 : read b20.cpu 13 = 0xaaaaaaab := factor
    simp only [C3.execute, C.execute, Machine.RiscV.exec, r10, r13]
    rw [alu b20 4 10 (3*(21-i.index)*0xaaaaaaab) 0x420523e8 live rfl]
    exact congrArg some (writeValue ((exactThird _ (by omega : 21-i.index ≤ 21)).trans (Nat.mod_eq_of_lt (by change 21-i.index < 4294967296; omega : 21-i.index < modulus)).symm))
  let b22 := put b21 10 (xs.length) 0x420523ea
  have h22 : C3.step GatewayEdge.distance b21 .run = some b22 := by
    rw [resolve GatewayEdge.distance b21 0x420523e8 2 (.add 10 10 15) rfl live
      (by decide +kernel) (by decide +kernel)]
    have r10 : read b21.cpu 10 = 21-i.index := exactWord (by change 21-i.index < 4294967296; omega)
    have r15 : read b21.cpu 15 = mask (mask (mask (4294967295 + k) * 21) + j.index) := partialSum
    simp only [C3.execute, C.execute, Machine.RiscV.exec, r10, r15]
    rw [alu b21 2 10 ((21-i.index) + mask (mask (mask (4294967295 + k) * 21) + j.index)) 0x420523ea live rfl]
    exact congrArg some (writeValue ((arithmetic len validLo lengthBound).trans (Nat.mod_eq_of_lt lengthBound).symm))
  let out := jump b22 0x42054054
  have h23 : C3.step GatewayEdge.distance b22 .run = some out := by
    rw [resolve GatewayEdge.distance b22 0x420523ea 2 (.jalr 0 1 0) rfl live
      (by decide +kernel) (by decide +kernel)]
    have ra : read b22.cpu 1 = 0x42054054 := link
    simp only [C3.execute, C.execute, addr, ra]
    rfl
  refine ⟨out, ?_, rfl, exactWord lengthBound, rfl, live, rfl, rfl, rfl⟩
  change C3.run GatewayEdge.distance b [.run,.run,.run,.run,.run,.run] = _
  simp [C3.run, List.foldlM, h18, h19, h20, h21, h22, h23]

/-- Execution of all 23 instructions of the linked deque subtraction.
The segment comes from the queue layout. No result register, branch verdict
or equality between the cache and the live length is assumed. -/
theorem distanceExact {m : Blocks} {b : C3.Board} {i j : Pos} {xs : List Pos}
    (lo : At m b (q+8) i) (hi : At m b (q+24) j) (seg : Segment i xs j)
    (site : b.cpu.pc = 0x420523b0) (live : GatewayFIFO.ready b)
    (front : read b.cpu 11 = q+8) (back : read b.cpu 10 = q+24)
    (link : read b.cpu 1 = 0x42054054)
    (allocated : j.link ≠ 0) (bounded : j.link < modulus)
    (loRoom : m i.link + 504 < modulus) (hiRoom : m j.link + 504 < modulus)
    (size : xs.length < 2147483648) :
    ∃ out, runN GatewayEdge.distance b 23 = some out ∧ out.cpu.pc = 0x42054054 ∧
      read out.cpu 10 = xs.length ∧ read out.cpu 3 = read b.cpu 3 ∧ GatewayFIFO.ready out ∧
      out.regions = b.regions ∧ out.writes = b.writes ∧ out.io = b.io := by
  obtain ⟨c,k,h1,pc1,len,blocks,first,back1,front1,ra1,gp1,live1,r1,w1,o1,_⟩ :=
    distanceNodes lo hi seg site live front back allocated bounded size
  obtain ⟨d,h2,pc2,partialSum,last,front2,factor,ra2,gp2,live2,r2,w2,o2⟩ :=
    finish (unchanged lo r1 w1) (unchanged hi r1 w1) pc1 live1 front1 back1
      (first.trans (exactWord (by omega : m j.link < modulus))) blocks hiRoom
  obtain ⟨out,h3,pc3,val,gp3,live3,r3,w3,o3⟩ :=
    rest (j := j) (xs := xs) (unchanged lo (r2.trans r1) (w2.trans w1)) pc2 live2 front2
      (ra2.trans (ra1.trans link)) partialSum (last.trans (exactWord loRoom)) factor loRoom len size
  exact ⟨out,runJoin (runJoin h1 h2) h3,pc3,val,gp3.trans (gp2.trans gp1),live3,
    r3.trans (r2.trans r1),w3.trans (w2.trans w1),o3.trans (o2.trans o1)⟩

#print axioms distanceExact
end GatewayAdmission
