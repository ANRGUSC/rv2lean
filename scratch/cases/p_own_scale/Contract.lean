import CC2Lean
open CC2Lean
namespace p_own_scale
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [sx, sy], [] => decide (sx.toNat < 2^32) && decide (sy.toNat < 2^32) && decide (sx.toNat < 45)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [sx, sy], [] => let x := sx.toNat; let y := sy.toNat; o.ret.toNat == (if x < 45 then (y + 4294967296 - (9*(x*x/32)+4)%128*3)%4294967296 else y)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1], []⟩, by decide⟩
end p_own_scale
