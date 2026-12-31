import RV2Lean.ContractLeaf
/-!
The last rule of a leaf, `contract_last`, on the ends of paths that a step through a table of constants leaves.

A contract hands a 16-bit word, the XOR of two inputs, to a register that it states by its single moves. The run has split
on the index of the table, so a path fact fixes one byte of that word, and a table over the other byte is left. In the
first two examples the fact is about a whole word, in the next two about one byte of a word, which is how the run writes
an index that the code masked. A wrong constant is not proved.
-/
open RV2Lean.Contract RV2Lean.Contract.Auto
set_option linter.unusedVariables false

/-- A register that moves one place up: the bit pushed out at the top, times the mask, is added without carries. -/
def up (r : BitVec 16) : BitVec 16 := BitVec.ofNat 16 (2 * r.toNat) ^^^ BitVec.ofNat 16 (r.toNat / 32768 * 0x4A39)
/-- A register that moves one place down: the bit that falls off its low end, times the mask, is added without carries. -/
def down (r : BitVec 16) : BitVec 16 := BitVec.ofNat 16 (r.toNat / 2) ^^^ BitVec.ofNat 16 (r.toNat % 2 * 0xB2D4)

/-- What the table holds for index `k`. -/
def upEntry (k : Nat) : Nat := (Nat.repeat up 8 (BitVec.ofNat 16 (256 * k))).toNat
def downEntry (k : Nat) : Nat := (Nat.repeat down 8 (BitVec.ofNat 16 k)).toNat

section
variable (r b : BitVec 64) (hr : r.toNat < 65536) (hb : b.toNat < 256) (x : Nat)
include hr hb

-- moving up, the byte goes into the high half and the index is the high byte
example (f : V.xor b.toNat (V.shr r.toNat 8) = 5) (hx : x = V.xor (V.cat 0 (V.byte r.toNat 0) 0 0) (upEntry 5)) :
    x = (Nat.repeat up 8 ((BitVec.setWidth 16 b <<< 8) ^^^ BitVec.setWidth 16 r)).toNat := by
  contract_last

example (f : V.xor b.toNat (V.shr r.toNat 8) = 200) (hx : x = V.xor (V.cat 0 (V.byte r.toNat 0) 0 0) (upEntry 200)) :
    x = (Nat.repeat up 8 (BitVec.setWidth 16 r ^^^ (BitVec.setWidth 16 (BitVec.setWidth 8 b) <<< 8))).toNat := by
  contract_last

-- moving down, the byte goes into the low half and the index is the low byte of an XOR
example (f : V.byte (V.xor b.toNat r.toNat) 0 = 5) (hx : x = V.xor (V.shr r.toNat 8) (downEntry 5)) :
    x = (Nat.repeat down 8 (BitVec.setWidth 16 b ^^^ BitVec.setWidth 16 r)).toNat := by
  contract_last

example (f : V.byte (V.xor r.toNat b.toNat) 0 = 131) (hx : x = V.xor (V.shr r.toNat 8) (downEntry 131)) :
    x = (Nat.repeat down 8 (BitVec.setWidth 16 r ^^^ BitVec.setWidth 16 (BitVec.setWidth 8 b))).toNat := by
  contract_last

-- the entry of another index is not what the register gives
example (f : V.byte (V.xor b.toNat r.toNat) 0 = 5) (hx : x = V.xor (V.shr r.toNat 8) (downEntry 6)) : True := by
  fail_if_success
    have : x = (Nat.repeat down 8 (BitVec.setWidth 16 b ^^^ BitVec.setWidth 16 r)).toNat := by contract_last
  trivial

end
