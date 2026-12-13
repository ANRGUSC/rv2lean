-- Independent application specifications. No machine or generated imports.
import Std
namespace Spec

abbrev U32 := Fin (2^32)

def mix (x y z : U32) : Nat := (x.val * y.val + z.val) % 2^32

def bigger (x y : U32) : Nat := max x.val y.val

def squareN (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => squareN (x^2 % 2^32) n

end Spec

namespace Spec
/-- Unsigned polynomial recurrence over m indices starting at j. -/
def indexedSquares (x j : Nat) : Nat → Nat
  | 0 => x
  | k+1 => indexedSquares ((x^2+j) % 2^32) (j+1) k

def nested (m x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => nested m ((indexedSquares x 0 m ^^^ (n+1)) % 2^32) n

def increment (xs : List (Fin 256)) : Nat × List (Fin 256) :=
  let ys := xs.map (fun b => (b + 1 : Fin 256))
  ((ys.map Fin.val).sum % 2^32, ys)
end Spec
