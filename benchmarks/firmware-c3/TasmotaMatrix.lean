import TasmotaLatest
/-!
Two completed generations, beginning with policy 0 on both stores.
For each supported second value and independently chosen mount states
we verify the complete overlays after the save, then the boot selection
from those overlays. This is finite coverage of the stated fixture,
including the skipped-file case. It does not validate the storage ABI.
-/
namespace TasmotaPersist.Matrix
set_option Elab.async false

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
def committed (fs : Bool) (p : Nat) : Media :=
  let r := updated 2 p older
  ⟨some (if fs then r else older),some r⟩
def observation (fs seen : Bool) (p : Nat) :=
  if seen then (if fs then (2,2,p) else (2,1,0)) else (1,2,p)
def row (p : Nat) :=
  [false,true].all fun fs =>
    saveTwo oldBoth fs true 0 p == some (committed fs p) &&
      [false,true].all fun seen => reboot (committed fs p) seen == some (observation fs seen p)

private theorem row0 : row 0 = true := by decide +kernel
private theorem row1 : row 1 = true := by decide +kernel
private theorem row2 : row 2 = true := by decide +kernel
private theorem row3 : row 3 = true := by decide +kernel
private theorem row4 : row 4 = true := by decide +kernel
private theorem row5 : row 5 = true := by decide +kernel

theorem policyMatrix {p : Nat} (bound : p < 6) (fs seen : Bool) :
    saveTwo oldBoth fs true 0 p = some (committed fs p) ∧
    twoWrites fs seen true 0 p = some (observation fs seen p) := by
  have valid : row p = true := by
    have cases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
    rcases cases with h|h|h|h|h|h <;> subst p
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
  have h := List.all_eq_true.mp valid fs (by cases fs <;> simp)
  obtain ⟨commit,boots⟩ := Bool.and_eq_true_iff.mp h
  have stored := eq_of_beq commit
  have result := eq_of_beq (List.all_eq_true.mp boots seen (by cases seen <;> simp))
  refine ⟨stored,?_⟩
  simp only [twoWrites,firstCommit,Option.bind_eq_bind,Option.bind_some,stored]
  exact result

theorem stable {p : Nat} (bound : p < 6) (fs : Bool) :
    twoWrites fs fs true 0 p = some (if fs then 2 else 1, 2, p) := by
  rw [(policyMatrix bound fs fs).2]
  cases fs <;> rfl

theorem remount {p : Nat} (bound : p < 6) :
    twoWrites false true true 0 p = some (2,1,0) :=
  (policyMatrix bound false true).2

theorem latestPolicyIff {p : Nat} (bound : p < 6) (fs seen : Bool) :
    ((twoWrites fs seen true 0 p).map (fun r => r.2.2) = some p) ↔
    fs = true ∨ seen = false ∨ p = 0 := by
  rw [(policyMatrix bound fs seen).2]
  cases fs <;> cases seen <;> simp [observation,eq_comm]

#print axioms policyMatrix
#print axioms latestPolicyIff
end TasmotaPersist.Matrix
