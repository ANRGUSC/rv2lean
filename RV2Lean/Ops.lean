import RV2Lean.Core

open Machine.RiscV
namespace RV2Lean

def setReg (s : State) (d : Reg) (v : Nat) := some (next (write s d v))
def addImm (x : Nat) (d : Int) := unsigned (signed32 x + d)
def jump (s : State) (rd : Reg) (pc : Nat) :=
  let t := write s rd (s.pc + 4)
  some (if pc % 4 = 0 then {t with pc := pc} else trapState s 6)

/-- Keep the 32-bit modulus on the left in symbolic expressions. Reducing
    Nat.add with 2^32 as the recursive argument can exhaust the checker. -/
theorem sub_step (s : State) (d : Reg) (a b : Nat) :
    setReg s d (a + modulus - b) = some (next (write s d (modulus + a - b))) := by
  rw [Nat.add_comm a modulus]
  rfl

theorem mask_mask (n : Nat) : mask (mask n) = mask n := Nat.mod_mod _ _

theorem move (n : Nat) : addImm (mask n) 0 = mask n := by
  unfold addImm signed32 unsigned sext mask modulus
  simp only [Int.add_zero, Nat.mod_mod, Int.ofNat_eq_natCast, Int.natCast_pow]
  split <;> omega

theorem decrement {n : Nat} (h : n+1 < modulus) : addImm (n+1) (-1) = n := by
  unfold addImm signed32 unsigned sext
  unfold modulus at *
  simp only [Nat.mod_eq_of_lt h, Int.ofNat_eq_natCast, Int.natCast_pow]
  split <;> omega

end RV2Lean

namespace RV2Lean

theorem ret_zero (s : State) (h : Machine.RiscV.read s 1 = 0) :
    jump s 0 (addr s 1 0 &&& 0xfffffffe) = some {s with pc := 0} := by
  unfold addr
  rw [h]
  rfl

theorem taken (s : State) (pc : Nat) (d : Int) (toPC : Nat)
    (hp : s.pc = pc) (ht : unsigned (Int.ofNat pc + d) = toPC)
    (ha : toPC % 4 = 0) : branchOrTrap s d = {s with pc := toPC} := by
  unfold branchOrTrap
  rw [hp, ht]
  simp [ha]
end RV2Lean
