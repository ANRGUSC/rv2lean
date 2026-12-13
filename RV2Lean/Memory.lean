import RV2Lean.Core

open Machine.RiscV
namespace RV2Lean

/-- Addresses are virtual. Only the last part of a segment may be zero fill. -/
structure Region where
  base : Nat
  size : Nat
  writable : Bool
  deriving Repr, DecidableEq

structure DataSegment where
  region : Region
  hex : String
  deriving Repr

private def nibble (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat-48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat-87) else none

def DataSegment.atAddress (d : DataSegment) (a : Nat) : Option Byte := do
  guard (a ≥ d.region.base && a < d.region.base + d.region.size)
  let i := 2 * (a-d.region.base)
  if i ≥ d.hex.length then return 0
  let hi ← nibble (← d.hex.toList[i]?)
  let lo ← nibble (← d.hex.toList[i+1]?)
  return ⟨(16*hi+lo)%256,by omega⟩

def mappedByte (ds : List DataSegment) (a : Nat) :=
  ds.findSome? (fun d => d.atAddress a)

def Mapped (ds : List DataSegment) (s : State) :=
  ∀ a b, mappedByte ds a = some b → s.memory[a]? = some b

theorem Mapped.byte {ds : List DataSegment} {s : State} (h : Mapped ds s)
    (a : Nat) (b : Byte) (found : mappedByte ds a = some b) :
    loadByte s a = some b.val := by
  unfold loadByte
  rw [h a b found]
  rfl

end RV2Lean
