import CC2Lean
open CC2Lean
namespace order
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [b] => b.length == 2
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions with
  | [[a, b]] => o.regions == i.regions && o.ret.toNat == a.toNat / 64 + 256 * (b.toNat / 64) && decide (o.ret.toNat % 256 ≤ o.ret.toNat / 256)
  | _ => false
def contract : Contract := ⟨pre, post⟩
end order
