import GatewayAdmissionCore
import GatewayExecution

/-!
Instruction-level admissions and rejections at the two queue callers.
The cache is a signed word measured before mutex acquisition. No inference
about the current queue length follows from a successful producer check.
-/
namespace GatewayAdmission
open Machine.RiscV RV2Lean GatewayQueueLocal GatewayDeque GatewayGuard GatewayLedger
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000


private theorem signedSmall (x : Nat) (h : x < 2147483648) : signed32 x = x := by
  change (if x % 4294967296 < 2147483648 then ((x % 4294967296 : Nat) : Int)
    else ((x % 4294967296 : Nat) : Int) - 4294967296) = _
  split <;> omega

private theorem bne (b : C3.Board) (reg : Reg) (d : Int) (w yes no : Nat)
    (target : unsigned (Int.ofNat b.cpu.pc + d) = yes) (next : mask (b.cpu.pc + w) = no) :
    C3.execute b w (.bne reg 0 d) = some (jump b (if read b.cpu reg = 0 then no else yes)) := by
  have zero : read b.cpu 0 = 0 := rfl
  simp only [C3.execute, C.execute, C.choose, zero, branch, C.fall, target, next, jump]
  split <;> simp_all

/-- Unlike the boolean return of enqueue, an empty slot list is a rejection. -/
theorem slotGate (b : C3.Board) (site : b.cpu.pc = 0x42055460) (live : GatewayFIFO.ready b) :
    C3.step producerGuard b .run =
      some (jump b (if read b.cpu 18 = 0 then 0x42055464 else 0x420554a2)) := by
  rw [resolve producerGuard b 0x42055460 4 (.bne 18 0 66) site live
    (by decide +kernel) (by decide +kernel)]
  exact bne _ _ _ _ _ _ (by rw [site]; decide +kernel) (by rw [site]; decide +kernel)

/-- Test the returned FreeRTOS word itself. Every nonzero value selects the
producer's physical push, and zero enters the timeout logger. -/
theorem producerMutex (b : C3.Board) (site : b.cpu.pc = 0x4205550c) (live : GatewayFIFO.ready b) :
    C3.step producerTake b .run =
      some (jump b (if read b.cpu 10 = 0 then 0x4205550e else 0x42055544)) := by
  rw [resolve producerTake b 0x4205550c 2 (.bne 10 0 56) site live
    (by decide +kernel) (by decide +kernel)]
  exact bne _ _ _ _ _ _ (by rw [site]; decide +kernel) (by rw [site]; decide +kernel)

theorem consumerMutex (b : C3.Board) (site : b.cpu.pc = 0x4205409c) (live : GatewayFIFO.ready b) :
    C3.step consumerTake b .run =
      some (jump b (if read b.cpu 10 = 0 then 0x4205409e else 0x420540d6)) := by
  rw [resolve consumerTake b 0x4205409c 2 (.bne 10 0 58) site live
    (by decide +kernel) (by decide +kernel)]
  exact bne _ _ _ _ _ _ (by rw [site]; decide +kernel) (by rw [site]; decide +kernel)

/-- The queue-size load is through GP. The actual comparison is signed. -/
theorem producerCapacity {b : C3.Board} {n : Nat} (site : b.cpu.pc = 0x420554a2)
    (live : GatewayFIFO.ready b) (gp : read b.cpu 3 = 0x3fc95000)
    (count : C3.load b cached 4 = some n) (bounded : n < modulus) :
    ∃ out, runN producerCount b 3 = some out ∧
      out.cpu.pc = (if signed32 n ≤ 17 then 0x420554d4 else 0x420554ac) ∧
      read out.cpu 13 = n ∧ out.writes = b.writes ∧ out.regions = b.regions ∧
      GatewayFIFO.ready out := by
  let b1 := ld b 13 n cached 0x420554a6
  let b2 := put b1 15 17 0x420554a8
  let out := jump b2 (if signed32 n ≤ 17 then 0x420554d4 else 0x420554ac)
  have h1 : C3.step producerCount b .run = some b1 := by
    rw [resolve producerCount b 0x420554a2 4 (.lw 13 3 (-756)) site live
      (by decide +kernel) (by decide +kernel)]
    exact lw b 4 3 13 (-756) n cached 0x420554a6
      (by unfold addr; rw [gp]; decide +kernel) count (by rw [site]; decide +kernel)
  have h2 : C3.step producerCount b1 .run = some b2 := by
    rw [resolve producerCount b1 0x420554a6 2 (.addi 15 0 17) rfl live
      (by decide +kernel) (by decide +kernel)]
    exact alu b1 2 15 17 0x420554a8 live rfl
  have h3 : C3.step producerCount b2 .run = some out := by
    rw [resolve producerCount b2 0x420554a8 4 (.bge 15 13 44) rfl live
      (by decide +kernel) (by decide +kernel)]
    have v : read b2.cpu 13 = n := exactWord bounded
    have maxCache : signed32 (read b2.cpu 15) = 17 := rfl
    simp only [C3.execute, C.execute, C.choose, maxCache, v, ge_iff_le, out, jump]
    split <;> rfl
  refine ⟨out, ?_, rfl, exactWord bounded, rfl, rfl, live⟩
  change C3.run producerCount b [.run,.run,.run] = _
  simp [C3.run, List.foldlM, h1,h2,h3]

def st (b : C3.Board) (p v pc : Nat) : C3.Board :=
  {b with
    writes := ((List.range 4).map fun i => (p+i,C3.tx (v / 256^i))) ++ b.writes,
    cpu := {b.cpu with pc, events := b.cpu.events ++ [.store p 4 v]}}

theorem sw (b : C3.Board) (w : Nat) (a r : Reg) (d : Int) (p v pc : Nat)
    (address : addr b.cpu a d = p) (reg : read b.cpu r = v)
    (ram : p ≠ 0x60000000) (mapped : C3.mapped b p 4 true = true)
    (advance : mask (b.cpu.pc + w) = pc) :
    C3.execute b w (.sw a r d) = some (st b p v pc) := by
  subst pc
  have stores : C3.store b p 4 v = some {b with writes :=
      ((List.range 4).map fun i => (p+i,C3.tx (v / 256^i))) ++ b.writes} := by
    simp [C3.store, ram, mapped, guard]
  simp only [C3.execute,C3.writeMem,address,reg,stores]
  rfl

theorem sameAfterStore (b : C3.Board) (p v pc a n : Nat) (away : a+n ≤ p ∨ p+4 ≤ a) :
    C3.load (st b p v pc) a n = C3.load b a n :=
  GatewayPopCommit.loadAway (b := b) (out := st b p v pc) (p := p) (value := v) rfl rfl a n away

theorem loadAfterStore (b : C3.Board) (p v pc : Nat) (w : C3.mapped b p 4 true = true)
    (bound : v < modulus) : C3.load (st b p v pc) p 4 = some v :=
  GatewayPopCommit.loadWord (b := b) (out := st b p v pc) (p := p) (value := v) rfl rfl w bound

private theorem emptyBranch (b : C3.Board) (site : b.cpu.pc = 0x42054068)
    (live : GatewayFIFO.ready b) (n : Nat) (count : read b.cpu 10 = n)
    (size : n < 2147483648) :
    C3.step consumerGuard b .run =
      some (jump b (if n = 0 then 0x420540c2 else 0x4205406c)) := by
  rw [resolve consumerGuard b 0x42054068 4 (.bge 0 10 90) site live
    (by decide +kernel) (by decide +kernel)]
  have cond : signed32 (read b.cpu 0) ≥ signed32 (read b.cpu 10) ↔ n = 0 := by
    rw [count, signedSmall n size, show signed32 (read b.cpu 0) = 0 from rfl]
    omega
  simp only [C3.execute,C.execute,C.choose,cond,branch,C.fall,jump,site]
  split <;> rfl

/-- Run the store to the cached word, both high-water alternatives and
the final signed length branch. All non-overlapping memory is preserved. -/
theorem refresh {b : C3.Board} {n h : Nat}
    (site : b.cpu.pc = 0x42054054) (live : GatewayFIFO.ready b)
    (gp : read b.cpu 3 = 0x3fc95000) (count : read b.cpu 10 = n)
    (size : n < 2147483648) (previous : C3.load b highWater 4 = some h) (peak : h < 2147483648)
    (wc : C3.mapped b cached 4 true = true) (wh : C3.mapped b highWater 4 true = true) :
    ∃ out, runN consumerGuard b (if n ≤ h then 5 else 6) = some out ∧
      out.cpu.pc = (if n = 0 then 0x420540c2 else 0x4205406c) ∧
      C3.load out cached 4 = some n ∧ C3.load out highWater 4 = some (max h n) ∧
      GatewayFIFO.ready out ∧
      ∀ a w, (a+w ≤ cached ∨ cached+4 ≤ a) → (a+w ≤ highWater ∨ highWater+4 ≤ a) →
        C3.load out a w = C3.load b a w := by
  have sizeWord : n < modulus := by change n < 4294967296; omega
  have peakWord : h < modulus := by change h < 4294967296; omega
  let b1 := st b cached n 0x42054058
  let b2 := put b1 15 0x3fca2000 0x4205405c
  let b3 := ld b2 14 h highWater 0x42054060
  let b4 := jump b3 (if n ≤ h then 0x42054068 else 0x42054064)
  have h1 : C3.step consumerGuard b .run = some b1 := by
    rw [resolve consumerGuard b 0x42054054 4 (.sw 3 10 (-756)) site live
      (by decide +kernel) (by decide +kernel)]
    exact sw b 4 3 10 (-756) cached n 0x42054058
      (by unfold addr; rw [gp]; decide +kernel) count (by decide) wc (by rw [site]; decide +kernel)
  have h2 : C3.step consumerGuard b1 .run = some b2 := by
    rw [resolve consumerGuard b1 0x42054058 4 (.lui 15 261282) rfl live
      (by decide +kernel) (by decide +kernel)]
    rfl
  have stored : C3.load b1 cached 4 = some n := loadAfterStore b cached n 0x42054058 wc sizeWord
  have old : C3.load b2 highWater 4 = some h :=
    (sameAfterStore b cached n 0x42054058 highWater 4 (by decide)).trans previous
  have h3 : C3.step consumerGuard b2 .run = some b3 := by
    rw [resolve consumerGuard b2 0x4205405c 4 (.lw 14 15 (-908)) rfl live
      (by decide +kernel) (by decide +kernel)]
    exact lw b2 4 15 14 (-908) h highWater 0x42054060 rfl old rfl
  have h4 : C3.step consumerGuard b3 .run = some b4 := by
    rw [resolve consumerGuard b3 0x42054060 4 (.bge 14 10 8) rfl live
      (by decide +kernel) (by decide +kernel)]
    have current : read b3.cpu 10 = n := count
    have high : read b3.cpu 14 = h := exactWord peakWord
    have cond : signed32 (read b3.cpu 14) ≥ signed32 (read b3.cpu 10) ↔ n ≤ h := by
      rw [current,high,signedSmall n size,signedSmall h peak]
      omega
    simp only [C3.execute,C.execute,C.choose,cond,b4,jump]
    split <;> rfl
  by_cases below : n ≤ h
  · let out := jump b4 (if n = 0 then 0x420540c2 else 0x4205406c)
    have pc4 : b4.cpu.pc = 0x42054068 := ite_eq_left below
    have h5 : C3.step consumerGuard b4 .run = some out := emptyBranch b4 pc4 live n count size
    rw [ite_eq_left below, Nat.max_eq_left below]
    refine ⟨out, ?_, rfl, stored, old, live, ?_⟩
    · change C3.run consumerGuard b [.run,.run,.run,.run,.run] = _
      simp [C3.run, List.foldlM, h1,h2,h3,h4,h5]
    · intro a w ac _
      exact sameAfterStore b cached n 0x42054058 a w ac
  · let b5 := st b4 highWater n 0x42054068
    let out := jump b5 (if n = 0 then 0x420540c2 else 0x4205406c)
    have pc4 : b4.cpu.pc = 0x42054064 := ite_eq_right below
    have h5 : C3.step consumerGuard b4 .run = some b5 := by
      rw [resolve consumerGuard b4 0x42054064 4 (.sw 15 10 (-908)) pc4 live
        (by decide +kernel) (by decide +kernel)]
      exact sw b4 4 15 10 (-908) highWater n 0x42054068 rfl count (by decide) wh
        (by rw [pc4]; decide +kernel)
    have h6 : C3.step consumerGuard b5 .run = some out := emptyBranch b5 rfl live n count size
    rw [ite_eq_right below,Nat.max_eq_right (by omega : h ≤ n)]
    refine ⟨out, ?_, rfl, ?_, loadAfterStore b4 highWater n 0x42054068 wh sizeWord, live, ?_⟩
    · change C3.run consumerGuard b [.run,.run,.run,.run,.run,.run] = _
      simp [C3.run, List.foldlM, h1,h2,h3,h4,h5,h6]
    · exact (sameAfterStore b4 highWater n 0x42054068 cached 4 (by decide)).trans stored
    · intro a w ac ah
      exact (sameAfterStore b4 highWater n 0x42054068 a w ah).trans
        (sameAfterStore b cached n 0x42054058 a w ac)

/-- Rejection observation before logger, cleanup or return. Each case
executes the instruction(s) that actually select the rejected path. -/
inductive Rejected : C3.Board → Rejection → C3.Board → Prop
  | empty {b out} :
      b.cpu.pc = 0x42055460 → GatewayFIFO.ready b →
      C3.step producerGuard b .run = some out → out.cpu.pc = 0x42055464 →
      Rejected b .empty out
  | full {b out n} :
      b.cpu.pc = 0x420554a2 → GatewayFIFO.ready b → read b.cpu 3 = 0x3fc95000 →
      C3.load b cached 4 = some n → n < modulus →
      runN producerCount b 3 = some out → out.cpu.pc = 0x420554ac →
      Rejected b .full out
  | producerTimeout {b out} :
      b.cpu.pc = 0x4205550c → GatewayFIFO.ready b →
      C3.step producerTake b .run = some out → out.cpu.pc = 0x4205550e →
      Rejected b .producerMutexTimeout out
  | consumerTimeout {b out} :
      b.cpu.pc = 0x4205409c → GatewayFIFO.ready b →
      C3.step consumerTake b .run = some out → out.cpu.pc = 0x4205409e →
      Rejected b .consumerMutexTimeout out
  | emptyDrain {b out n h} :
      b.cpu.pc = 0x42054054 → GatewayFIFO.ready b → read b.cpu 3 = 0x3fc95000 →
      read b.cpu 10 = n → n < 2147483648 → C3.load b highWater 4 = some h → h < 2147483648 →
      C3.mapped b cached 4 true = true → C3.mapped b highWater 4 true = true →
      runN consumerGuard b (if n ≤ h then 5 else 6) = some out → out.cpu.pc = 0x420540c2 →
      Rejected b .emptyDrain out

def reason (b : C3.Board) : Rejection → Prop
  | .empty => read b.cpu 18 = 0
  | .full => ∃ n, C3.load b cached 4 = some n ∧ 17 < signed32 n
  | .producerMutexTimeout | .consumerMutexTimeout => read b.cpu 10 = 0
  | .emptyDrain => read b.cpu 10 = 0

private theorem unchangedFrames {b c : C3.Board} (regions : c.regions = b.regions)
    (writes : c.writes = b.writes) : Frame b c (q+8) ∧ Frame b c (q+24) :=
  ⟨fun a _ _ _ => sameLoads regions writes a 4, fun a _ _ _ => sameLoads regions writes a 4⟩

theorem Rejected.sound {b out why} (ev : Rejected b why out) :
    reason b why ∧ Frame b out (q+8) ∧ Frame b out (q+24) := by
  cases ev with
  | empty pc live run exit =>
    rw [slotGate b pc live] at run
    obtain rfl := Option.some.inj run
    refine ⟨?_, unchangedFrames rfl rfl⟩
    change (if read b.cpu 18 = 0 then 0x42055464 else 0x420554a2) = 0x42055464 at exit
    split at exit
    · assumption
    · contradiction
  | full pc live gp count bound run exit =>
    obtain ⟨c,h,site,_,wr,rg,_⟩ := producerCapacity pc live gp count bound
    obtain rfl := Option.some.inj (h.symm.trans run)
    refine ⟨⟨_,count,?_⟩, unchangedFrames rg wr⟩
    rw [exit] at site
    split at site <;> omega
  | producerTimeout pc live run exit =>
    rw [producerMutex b pc live] at run
    obtain rfl := Option.some.inj run
    refine ⟨?_, unchangedFrames rfl rfl⟩
    change (if read b.cpu 10 = 0 then 0x4205550e else 0x42055544) = 0x4205550e at exit
    split at exit
    · assumption
    · contradiction
  | consumerTimeout pc live run exit =>
    rw [consumerMutex b pc live] at run
    obtain rfl := Option.some.inj run
    refine ⟨?_, unchangedFrames rfl rfl⟩
    change (if read b.cpu 10 = 0 then 0x4205409e else 0x420540d6) = 0x4205409e at exit
    split at exit
    · assumption
    · contradiction
  | emptyDrain pc live gp count size old peak wc wh run exit =>
    obtain ⟨c,h,site,_,_,_,pres⟩ := refresh pc live gp count size old peak wc wh
    obtain rfl := Option.some.inj (h.symm.trans run)
    rw [exit] at site
    refine ⟨?_,?_,?_⟩
    · change read b.cpu 10 = 0
      rw [count]
      split at site
      · assumption
      · contradiction
    all_goals
      intro a lower upper _
      unfold q at lower upper
      exact pres a 4 (by unfold cached; omega) (by unfold highWater; omega)

#print axioms producerCapacity
#print axioms refresh
#print axioms Rejected.sound
end GatewayAdmission
