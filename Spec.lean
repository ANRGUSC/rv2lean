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
