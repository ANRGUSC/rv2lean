import RV2Lean.Stride

open Machine.RiscV RV2Lean.Stride
namespace RV2Lean.Reduction

/-- Fold two contiguous signed byte ranges in lockstep. No writes occur
until the final accumulator is stored, so all three regions may overlap. -/
def fold (f : Nat → Nat → Nat → Nat) (ram : List Byte) (x y : Nat) :
    Nat → Nat → Nat → List Event → Nat × List Event
  | _, 0, v, log => (v,log)
  | i, n+1, v, log =>
    let a := mask (unsigned (sext 8 (Stride.fetch ram (x+i) 1)))
    let b := mask (unsigned (sext 8 (Stride.fetch ram (y+i) 1)))
    fold f ram x y (i+1) n (f v a b)
      ((log ++ [.load (x+i) 1]) ++ [.load (y+i) 1])

def result (ram : List Byte) (z : Nat) (r : Nat × List Event) : Buffer :=
  ⟨put ram z 4 r.1, r.2 ++ [.store z 4 r.1]⟩

structure ValidRanges (size x y z count : Nat) : Prop where
  pos : 0 < count
  small : count < 2^31
  xb : x + count ≤ size
  yb : y + count ≤ size
  xlim : x + count < modulus
  ylim : y + count < modulus
  out : Fits size 4 z

theorem frame (ram : List Byte) (z : Nat) (r : Nat × List Event)
    (ok : Fits ram.length 4 z) (i : Nat) (away : i < z ∨ z+4 ≤ i) :
    (result ram z r).ram[i]? = ram[i]? := by
  apply get_put
  intro j hj
  unfold Fits at ok
  rw [mask, Nat.mod_eq_of_lt (by omega)]
  omega

theorem congr (f g : Nat → Nat → Nat → Nat)
    (h : ∀ v a b, f v a b = g v a b) : fold f = fold g := by
  rw [show f = g by funext v a b; exact h v a b]

end RV2Lean.Reduction
