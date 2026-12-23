import GatewayDeque
import GatewayGuard

/-! Common instruction lemmas for GW-D entry guards and iterator measurement. -/
namespace GatewayAdmission
open Machine.RiscV RV2Lean GatewayQueueLocal GatewayDeque GatewayGuard
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem resolve (im : C.Image) (b : C3.Board) (pc w : Nat) (i : Instr)
    (same : b.cpu.pc = pc) (ready : GatewayFIFO.ready b)
    (inRange : (im.base ≤ pc && pc < modulus && pc % 2 == 0) = true)
    (decoded : C3.fetch im.text (pc - im.base) = some (w, i)) :
    C3.step im b .run = C3.execute b w i := by
  exact C3Segments.step_from_fetch im b w i ready
    ((congrArg (fun n => (im.base ≤ n && n < modulus && n % 2 == 0)) same).trans inRange)
    ((congrArg (fun n => C3.fetch im.text (n - im.base)) same).trans decoded)

def ld (b : C3.Board) (rd : Reg) (v p pc : Nat) : C3.Board :=
  {b with cpu := {write b.cpu rd v with pc, events := b.cpu.events ++ [.load p 4]}}

def put (b : C3.Board) (rd : Reg) (v pc : Nat) : C3.Board :=
  {b with cpu := {write b.cpu rd v with pc}}

def jump (b : C3.Board) (pc : Nat) : C3.Board :=
  {b with cpu := {b.cpu with pc}}

theorem lw (b : C3.Board) (w : Nat) (a rd : Reg) (d : Int) (v p pc : Nat)
    (address : addr b.cpu a d = p) (mem : C3.load b p 4 = some v)
    (advance : mask (b.cpu.pc + w) = pc) :
    C3.execute b w (.lw rd a d) = some (ld b rd v p pc) := by
  by_cases h : rd = 0 <;>
    simp [C3.execute, C3.readMem, address, mem, ld, write, h, C.fall, advance]

theorem clean {b : C3.Board} (h : GatewayFIFO.ready b) : b.cpu.trap = none := by
  simpa [GatewayFIFO.ready] using
    (Bool.and_eq_true _ _ ▸ h : (!b.cpu.halted) = true ∧ b.cpu.trap.isNone = true).2

theorem exactWord {x : Nat} (h : x < modulus) : mask (mask x) = x := by
  simp [mask, Nat.mod_eq_of_lt h]

theorem readBound (b : C3.Board) (r : Reg) : read b.cpu r < modulus := by
  unfold Machine.RiscV.read mask
  split
  · decide
  · exact Nat.mod_lt _ (by decide)

theorem alu (b : C3.Board) (w : Nat) (rd : Reg) (v pc : Nat)
    (ready : GatewayFIFO.ready b) (advance : mask (b.cpu.pc + w) = pc) :
    (C.data w b.cpu (some (next (write b.cpu rd v)))).map
      (fun c => ({b with cpu := c} : C3.Board)) = some (put b rd v pc) := by
  subst pc
  by_cases hw : w = 4 <;> by_cases hr : rd = 0 <;>
    simp [C.data, hw, put, next, write, hr, clean ready]

theorem runJoin {im b c d n m} (first : runN im b n = some c) (last : runN im c m = some d) :
    runN im b (n+m) = some d := by
  unfold runN C3.run at *
  rw [← List.replicate_append_replicate, List.foldlM_append, first]
  exact last

theorem sameLoads {b c : C3.Board}
    (reg : c.regions = b.regions) (wr : c.writes = b.writes) (a n : Nat) :
    C3.load c a n = C3.load b a n := by
  simp only [C3.load,C3.mapped,C3.byteAt,reg,wr]
  rfl

end GatewayAdmission
