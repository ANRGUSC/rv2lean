import GatewayDeque
import GatewayEdge

/-!
Resolve the compiled block guards from the iterator's four in-memory words.
The decision follows from the loaded cursor and limit. These runs end at
the selected arm, before its first call.
-/
namespace GatewayEdgeGuard
open Machine.RiscV RV2Lean GatewayQueueLocal GatewayQueueScenario GatewayDeque GatewayEdge
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem stepAt (im : C.Image) (b : C3.Board) (pc w : Nat) (i : Instr)
    (same : b.cpu.pc = pc) (ready : GatewayFIFO.ready b)
    (inRange : (im.base ≤ pc && pc < modulus && pc % 2 == 0) = true)
    (decoded : C3.fetch im.text (pc - im.base) = some (w, i)) :
    C3.step im b .run = C3.execute b w i := by
  exact C3Segments.step_from_fetch im b w i ready
    ((congrArg (fun n => (im.base ≤ n && n < modulus && n % 2 == 0)) same).trans inRange)
    ((congrArg (fun n => C3.fetch im.text (n - im.base)) same).trans decoded)

private def load (b : C3.Board) (rd : Reg) (v p pc : Nat) : C3.Board :=
  {b with cpu := {write b.cpu rd v with pc, events := b.cpu.events ++ [.load p 4]}}

private theorem lw (b : C3.Board) (a rd : Reg) (d : Int) (v p pc : Nat)
    (address : addr b.cpu a d = p) (mem : C3.load b p 4 = some v)
    (advance : mask (b.cpu.pc + 2) = pc) :
    C3.execute b 2 (.lw rd a d) = some (load b rd v p pc) := by
  by_cases h : rd = 0 <;>
    simp [C3.execute, C3.readMem, address, mem, load, write, h, C.fall, advance]

private theorem minus24 (v : Nat) (room : v+504 < modulus) :
    unsigned (signed32 (v+504) + (-24)) = v+480 := by
  change v+504 < 4294967296 at room
  change (((if (v+504) % 4294967296 < 2147483648 then (((v+504) % 4294967296 : Nat) : Int)
    else (((v+504) % 4294967296 : Nat) : Int) - 4294967296) + (-24)) % 4294967296).toNat = _
  rw [Nat.mod_eq_of_lt room]
  split <;> omega

private def sub (b : C3.Board) (v pc : Nat) : C3.Board :=
  {b with cpu := {write b.cpu 15 (v+480) with pc}}

private theorem subStep (b : C3.Board) (v pc : Nat) (room : v+504 < modulus)
    (r : read b.cpu 15 = v+504) (clean : b.cpu.trap = none)
    (advance : mask (b.cpu.pc + 2) = pc) :
    C3.execute b 2 (.addi 15 15 (-24)) = some (sub b v pc) := by
  simp [C3.execute, C.execute, Machine.RiscV.exec, r, minus24 v room,
    C.data, Machine.RiscV.next, write, clean, sub, advance]

private def choose (b : C3.Board) (i : Pos) (edge interior : Nat) : C3.Board :=
  {b with cpu := {b.cpu with pc := if i.index = 20 then edge else interior}}

private theorem beq (b : C3.Board) (v : Nat) (i : Pos) (distance : Int) (edge interior : Nat)
    (cur : read b.cpu 10 = v + 24*i.index)
    (target : read b.cpu 15 = v+480)
    (taken : unsigned (Int.ofNat b.cpu.pc + distance) = edge)
    (notTaken : mask (b.cpu.pc + 4) = interior) :
    C3.execute b 4 (.beq 10 15 distance) = some (choose b i edge interior) := by
  have eq : read b.cpu 10 = read b.cpu 15 ↔ i.index = 20 := by
    rw [cur, target]
    change (v + 24 * i.index : Nat) = v + 480 ↔ i.index = 20
    omega
  simp only [C3.execute, C.execute, C.choose, eq, branch, C.fall, taken, notTaken, choose]
  split <;> rfl

private theorem cleanOfReady {b : C3.Board} (live : GatewayFIFO.ready b) : b.cpu.trap = none := by
  simpa [GatewayFIFO.ready] using (Bool.and_eq_true _ _ ▸ live : (!b.cpu.halted) = true ∧ b.cpu.trap.isNone = true).2

private theorem maskTwice (v : Nat) (small : v < modulus) : mask (mask v) = v := by
  simp [mask, Nat.mod_eq_of_lt small]

theorem producer {blocks b i} (hi : At blocks b (q+24) i)
    (site : b.cpu.pc = 0x4205554c) (live : GatewayFIFO.ready b)
    (base : read b.cpu 8 = q) (room : blocks i.link + 504 < modulus) :
    ∃ out, C3.run pushCaller b (List.replicate 5 .run) = some out ∧
      out.cpu.pc = (if i.index = 20 then 0x42055578 else 0x42055558) ∧
      read out.cpu 10 = i.slot blocks ∧ out.writes = b.writes ∧ out.regions = b.regions := by
  let v := blocks i.link
  have valid := hi.valid
  have small : i.slot blocks < modulus := by unfold Pos.slot; omega
  let b1 := load b 15 (v+504) (q+32) 0x4205554e
  let b2 := load b1 10 (i.slot blocks) (q+24) 0x42055550
  let b3 : C3.Board := {b2 with cpu := {write b2.cpu 11 (read b2.cpu 18) with pc := 0x42055552}}
  let b4 := sub b3 v 0x42055554
  let out := choose b4 i 0x42055578 0x42055558
  have h1 : C3.step pushCaller b .run = some b1 := by
    rw [stepAt pushCaller b 0x4205554c 2 (.lw 15 8 32) site live (by decide +kernel) (by decide +kernel)]
    exact lw b 8 15 32 (v+504) (q+32) 0x4205554e
      (by unfold addr; rw [base]; decide +kernel) hi.last (by rw [site]; decide +kernel)
  have h2 : C3.step pushCaller b1 .run = some b2 := by
    rw [stepAt pushCaller b1 0x4205554e 2 (.lw 10 8 24) rfl live (by decide +kernel) (by decide +kernel)]
    exact lw b1 8 10 24 (i.slot blocks) (q+24) 0x42055550
      (by change addr b.cpu 8 24 = _; unfold addr; rw [base]; decide +kernel) hi.cur rfl
  have h3 : C3.step pushCaller b2 .run = some b3 := by
    rw [stepAt pushCaller b2 0x42055550 2 (.add 11 0 18) rfl live (by decide +kernel) (by decide +kernel)]
    have clean : b2.cpu.trap = none := cleanOfReady live
    have zero : read b2.cpu 0 = 0 := rfl
    have pc : mask (b2.cpu.pc + 2) = 0x42055552 := rfl
    simp [C3.execute, C.execute, Machine.RiscV.exec, C.data, zero,
      Machine.RiscV.next, write, clean, pc, b3]
  have h4 : C3.step pushCaller b3 .run = some b4 := by
    rw [stepAt pushCaller b3 0x42055552 2 (.addi 15 15 (-24)) rfl live
      (by decide +kernel) (by decide +kernel)]
    exact subStep b3 v 0x42055554 room (maskTwice _ room) (cleanOfReady live) rfl
  have h5 : C3.step pushCaller b4 .run = some out := by
    rw [stepAt pushCaller b4 0x42055554 4 (.beq 10 15 36) rfl live (by decide +kernel) (by decide +kernel)]
    exact beq b4 v i 36 0x42055578 0x42055558 (maskTwice _ small)
      (maskTwice (v+480) (by unfold v; omega)) (by change unsigned (Int.ofNat 0x42055554 + 36) = _; decide +kernel) rfl
  refine ⟨out, ?_, rfl, maskTwice _ small, rfl, rfl⟩
  change C3.run pushCaller b [.run,.run,.run,.run,.run] = _
  simp [C3.run, List.foldlM, h1, h2, h3, h4, h5]

theorem consumer {blocks b i} (lo : At blocks b (q+8) i)
    (site : b.cpu.pc = 0x42051e5c) (live : GatewayFIFO.ready b)
    (base : read b.cpu 8 = q) (queue : read b.cpu 10 = q)
    (room : blocks i.link + 504 < modulus)
    (ram : addr b.cpu 2 12 ≠ 0x60000000)
    (w : C3.mapped b (addr b.cpu 2 12) 4 true = true) :
    ∃ out, C3.run popFull b (List.replicate 5 .run) = some out ∧
      out.cpu.pc = (if i.index = 20 then 0x42051e7a else 0x42051e68) ∧
      read out.cpu 10 = i.slot blocks ∧
      ∀ a n, a+n ≤ addr b.cpu 2 12 ∨ addr b.cpu 2 12 + 4 ≤ a →
        C3.load out a n = C3.load b a n := by
  let v := blocks i.link
  have valid := lo.valid
  have small : i.slot blocks < modulus := by unfold Pos.slot; omega
  let b1 := load b 15 (v+504) (q+16) 0x42051e5e
  let b2 := load b1 10 (i.slot blocks) (q+8) 0x42051e60
  let sp := addr b.cpu 2 12
  let ra := read b.cpu 1
  let writes := ((List.range 4).map fun i => (sp+i, C3.tx (ra / 256^i))) ++ b.writes
  let b3 : C3.Board := {b2 with writes, cpu := {b2.cpu with
    pc := 0x42051e62,
    events := b2.cpu.events ++ [.store sp 4 ra]}}
  let b4 := sub b3 v 0x42051e64
  let out := choose b4 i 0x42051e7a 0x42051e68
  have h1 : C3.step popFull b .run = some b1 := by
    rw [stepAt popFull b 0x42051e5c 2 (.lw 15 8 16) site live (by decide +kernel) (by decide +kernel)]
    exact lw b 8 15 16 (v+504) (q+16) 0x42051e5e
      (by unfold addr; rw [base]; decide +kernel) lo.last (by rw [site]; decide +kernel)
  have h2 : C3.step popFull b1 .run = some b2 := by
    rw [stepAt popFull b1 0x42051e5e 2 (.lw 10 10 8) rfl live (by decide +kernel) (by decide +kernel)]
    exact lw b1 10 10 8 (i.slot blocks) (q+8) 0x42051e60
      (by change addr b.cpu 10 8 = _; unfold addr; rw [queue]; decide +kernel) lo.cur rfl
  have h3 : C3.step popFull b2 .run = some b3 := by
    rw [stepAt popFull b2 0x42051e60 2 (.sw 2 1 12) rfl live (by decide +kernel) (by decide +kernel)]
    have mapped : C3.mapped b2 sp 4 true = true := w
    have ordinary : sp ≠ 0x60000000 := ram
    have saved : C3.store b2 sp 4 ra = some {b2 with writes} := by
      simp [C3.store, ordinary, mapped, guard]
      rfl
    have sameSp : addr b2.cpu 2 12 = sp := rfl
    have sameRa : read b2.cpu 1 = ra := rfl
    simp only [C3.execute, C3.writeMem, sameSp, sameRa, saved]
    rfl
  have h4 : C3.step popFull b3 .run = some b4 := by
    rw [stepAt popFull b3 0x42051e62 2 (.addi 15 15 (-24)) rfl live
      (by decide +kernel) (by decide +kernel)]
    exact subStep b3 v 0x42051e64 room (maskTwice _ room) (cleanOfReady live) rfl
  have h5 : C3.step popFull b4 .run = some out := by
    rw [stepAt popFull b4 0x42051e64 4 (.beq 10 15 22) rfl live (by decide +kernel) (by decide +kernel)]
    exact beq b4 v i 22 0x42051e7a 0x42051e68 (maskTwice _ small)
      (maskTwice (v+480) (by unfold v; omega)) (by change unsigned (Int.ofNat 0x42051e64 + 22) = _; decide +kernel) rfl
  refine ⟨out, ?_, rfl, maskTwice _ small, ?_⟩

  change C3.run popFull b [.run,.run,.run,.run,.run] = _
  simp [C3.run, List.foldlM, h1, h2, h3, h4, h5]
  exact GatewayPopCommit.loadAway (b := b) (out := out) (p := sp) (value := ra) rfl rfl

#print axioms producer
#print axioms consumer
end GatewayEdgeGuard
