import Lean
import Esp32_gcc_dsps_dp_s8_ansi
import Esp32_clang_dsps_dp_s8_ansi

open Machine.RiscV RV2Lean RV2Lean.Stride RV2Lean.Reduction
namespace Espressif.Dot

/-- Independent signed integer specification, with a single truncation
after the entire mathematical sum. No C overflow assumptions. -/
def signedByte (ram : List Byte) (p : Nat) : Int :=
  let v := ((ram[p]?).getD 0).val
  if v < 128 then v else (v : Int) - 256

def dot (ram : List Byte) (x y : Nat) : Nat → Nat → Int
  | _, 0 => 0
  | i, n+1 => signedByte ram (x+i) * signedByte ram (y+i) + dot ram x y (i+1) n

def reads (x y : Nat) : Nat → Nat → List Event → List Event
  | _, 0, log => log
  | i, n+1, log => reads x y (i+1) n ((log ++ [.load (x+i) 1]) ++ [.load (y+i) 1])

def mac (v a b : Nat) := mask (v + mask (a*b))

theorem signed (ram : List Byte) (p : Nat) (h : p < modulus) :
    sext 8 (Stride.fetch ram p 1) = signedByte ram p := by
  have small : ((ram[p]?).getD 0).val < 2^8 := ((ram[p]?).getD 0).isLt
  simp only [Stride.fetch,show List.range 1 = [0] from rfl,List.map_cons,List.map_nil,
    Nat.add_zero, Nat.pow_zero, Nat.mul_one, List.sum_cons, List.sum_nil,
    show mask p = p from Nat.mod_eq_of_lt h,sext,Nat.mod_eq_of_lt small,signedByte]
  rfl

theorem bits (i : Int) : BitVec.ofNat 32 (unsigned i) = BitVec.ofInt 32 i := by
  apply BitVec.eq_of_toNat_eq
  simp [unsigned,modulus]
  omega

theorem unmask (x : Nat) : BitVec.ofNat 32 (mask x) = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp [mask,modulus]

theorem specification (ram : List Byte) (x y i n acc : Nat) (log : List Event)
    (xl : x + (i+n) < modulus) (yl : y + (i+n) < modulus) (bound : acc < modulus) :
    Reduction.fold mac ram x y i n acc log =
      ((BitVec.ofNat 32 acc + BitVec.ofInt 32 (dot ram x y i n)).toNat,
       reads x y i n log) := by
  induction n generalizing i acc log with
  | zero =>
    simp [Reduction.fold,dot,reads,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show acc < 2^32 from bound)]
  | succ n ih =>
    rw [Reduction.fold]
    have step (a b : Nat) (l : List Event) :=
      ih (i+1) (mac acc a b) l (by omega) (by omega) (Nat.mod_lt _ (by decide))
    rw [step,signed ram _ (by omega),signed ram _ (by omega),reads,dot]
    simp only [mac,unmask,BitVec.ofNat_add,BitVec.ofNat_mul,bits,BitVec.ofInt_add,BitVec.ofInt_mul,
      BitVec.add_assoc]

def Implements (rom : C.Image) : Prop :=
  ∀ (x y z n : Nat) (s : State),
    ValidRanges s.memory.length (mask x) (mask y) (mask z) n →
    let v := (BitVec.ofInt 32 (dot s.memory (mask x) (mask y) 0 n)).toNat
    Total (C.machine rom) (enter8 rom.entry x y z n 0 0 0 0 s)
      0 (put s.memory (mask z) 4 v)
      (reads (mask x) (mask y) 0 n s.events ++ [.store (mask z) 4 v])

theorem both : Implements Esp32_gcc_dsps_dp_s8_ansi.image ∧
    Implements Esp32_clang_dsps_dp_s8_ansi.image := by
  have order : Esp32_clang_dsps_dp_s8_ansi.combine = mac := by
    funext v a b
    unfold Esp32_clang_dsps_dp_s8_ansi.combine mac
    rw [Nat.mul_comm b a]
  have gcc : Esp32_gcc_dsps_dp_s8_ansi.combine = mac := rfl
  constructor
  · intro x y z n s ok
    have cert := Esp32_gcc_dsps_dp_s8_ansi.array_correct x y z n s ok
    have eq := (specification s.memory (mask x) (mask y) 0 n 0 s.events
      (by simpa using ok.xlim) (by simpa using ok.ylim) (by decide))
    simp only [Esp32_gcc_dsps_dp_s8_ansi.array,gcc,eq,BitVec.zero_add] at cert
    exact cert
  · intro x y z n s ok
    have cert := Esp32_clang_dsps_dp_s8_ansi.array_correct x y z n s ok
    have eq := (specification s.memory (mask x) (mask y) 0 n 0 s.events
      (by simpa using ok.xlim) (by simpa using ok.ylim) (by decide))
    simp only [Esp32_clang_dsps_dp_s8_ansi.array,order,eq,BitVec.zero_add] at cert
    exact cert

open Lean in
run_meta do
  for name in [``both,``Esp32_gcc_dsps_dp_s8_ansi.correspondence,
              ``Esp32_clang_dsps_dp_s8_ansi.correspondence] do
    let axs ← collectAxioms name
    unless axs.all (fun ax => [``propext,``Classical.choice,``Quot.sound].contains ax) do
      throwError "Unexpected dependencies {name} in {axs}"
    logInfo m!"{name} uses {axs}"
end Espressif.Dot
