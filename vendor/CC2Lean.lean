/-! Platform-neutral contracts for the CC2Lean shared cohort, version 1. Lean core only. -/
namespace CC2Lean

/-- What a call sees: scalar arguments in order, zero-extended to 64 bits from their declared width,
and the bytes of each memory region in order. -/
structure In where
  scalars : List (BitVec 64)
  regions : List (List (BitVec 8))

/-- What a call leaves: the result, zero-extended to 64 bits (0 for `void`), and every region afterwards. -/
structure Out where
  ret : BitVec 64
  regions : List (List (BitVec 8))

/-- A contract. `pre` says which inputs are intended, `post` relates them to the outcome. -/
structure Contract where
  pre : In → Bool
  post : In → Out → Bool

/-- Little-endian value of a byte list. -/
def le : List (BitVec 8) → Nat
  | [] => 0
  | b :: r => b.toNat + 256 * le r

/-- The `n` little-endian bytes of a value. -/
def bytes : Nat → Nat → List (BitVec 8)
  | 0, _ => []
  | n + 1, v => BitVec.ofNat 8 v :: bytes n (v / 256)

/-- `len` bytes at offset `off`. -/
def slice (l : List (BitVec 8)) (off len : Nat) : List (BitVec 8) := (l.drop off).take len

/-- `l` with `new` written at offset `off`. -/
def splice (l : List (BitVec 8)) (off : Nat) (new : List (BitVec 8)) : List (BitVec 8) :=
  l.take off ++ new ++ l.drop (off + new.length)

end CC2Lean
