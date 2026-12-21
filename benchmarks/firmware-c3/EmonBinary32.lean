import EmonStreamScalar

/-! EM-D unsigned integer conversion contract. Normalize the input to
24 significant digits in base two. Rounding can carry into the exponent.
This model specifies the ROM result at its ABI. We do not have ROM bytes
in an ELF/app pair. No host floating-point operation enters these proofs. -/
namespace EmonBinary32
open RV2Lean Machine.RiscV EmonStream EmonStreamScalar

def roundEven (a d : Nat) :=
  let q := a / d
  let r := a % d
  if d < 2*r ∨ (d = 2*r ∧ q%2 = 1) then q+1 else q

/-- Half a step or less. At the midpoint use the even neighbor. -/
def Nearest (a d k : Nat) : Prop :=
  let err := a - d*k + (d*k - a)
  2*err ≤ d ∧ (2*err = d → k%2 = 0)

theorem nearest (a d : Nat) (positive : 0 < d) : Nearest a d (roundEven a d) := by
  have := Nat.div_add_mod a d
  have := Nat.mod_lt a positive
  simp only [Nearest,roundEven]
  split
  · rw [Nat.mul_succ]; omega
  · omega

def significand (u : Nat) := roundEven (u*8388608) (2^u.log2)

def encode (u : Nat) :=
  if u = 0 then 0 else (u.log2+126)*8388608 + significand u

theorem normalized {u : Nat} (nz : u ≠ 0) :
    8388608 ≤ significand u ∧ significand u ≤ 16777216 ∧
    Nearest (u*8388608) (2^u.log2) (significand u) := by
  have positive : 0 < 2^u.log2 := Nat.pow_pos (by decide)
  have low := Nat.log2_self_le nz
  have high := Nat.lt_log2_self (n:=u)
  rw [Nat.pow_succ] at high
  have lower : 8388608 ≤ (u*8388608) / 2^u.log2 := by
    apply (Nat.le_div_iff_mul_le positive).mpr
    rw [Nat.mul_comm 8388608]; omega
  have upper : (u*8388608) / 2^u.log2 < 16777216 := by
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    omega
  refine ⟨?_,?_,nearest _ _ positive⟩ <;> simp only [significand,roundEven] <;> split <;> omega

theorem encoding {u : Nat} (nz : u ≠ 0) (word : u < modulus) :
    encode u < modulus ∧
    (if significand u = 16777216 then
      encode u = (u.log2+128)*8388608
    else encode u = (u.log2+127)*8388608 + (significand u - 8388608)) := by
  obtain ⟨lo,hi,_⟩ := normalized nz
  have e : u.log2 < 32 := (Nat.log2_lt nz).mpr word
  change encode u < 4294967296 ∧ _
  rw [encode,ite_eq_right nz]
  constructor
  · omega
  · split <;> omega

/-- A selected unsigned slot publishes exactly the specified binary32
bits when the ROM implements round-to-nearest, ties-to-even. -/
theorem publish {b : C3.Board} {u slot saved sensorPtr : Nat}
    (site : b.cpu.pc = 0x42011590) (ready : live b)
    (tag : read b.cpu 9 = 10) (value : C3.load b (addr b.cpu 10 0) 4 = some u)
    (valid : u < modulus) (frame : Frame b slot saved sensorPtr) :
    ∃ v, throughROM b encode = some v ∧ v.cpu.pc = 0x42017e3e ∧
      read v.cpu 10 = mask sensorPtr ∧ read v.cpu 11 = encode u := by
  obtain ⟨v,h,pc,_,sensor,bits,_⟩ := unsignedToPublication encode site ready tag value valid frame
  have fits : encode u < modulus := by
    by_cases z : u = 0
    · subst u; decide +kernel
    · exact (encoding z valid).1
  exact ⟨v,h,pc,sensor,bits.trans (Nat.mod_eq_of_lt fits)⟩

theorem boundaries :
    encode 0 = 0 ∧ encode 1 = 0x3f800000 ∧
    encode 16777215 = 0x4b7fffff ∧ encode 16777216 = 0x4b800000 ∧
    encode 16777217 = 0x4b800000 ∧ encode 16777218 = 0x4b800001 ∧
    encode 16777219 = 0x4b800002 ∧ encode 4294967295 = 0x4f800000 := by decide +kernel

#print axioms publish
#print axioms normalized
#print axioms boundaries
end EmonBinary32
