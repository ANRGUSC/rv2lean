import CC2Lean
open CC2Lean
namespace dial
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [sx, sy], [] => decide (sx.toNat < 2^32) && decide (sy.toNat < 2^32) && decide (sx.toNat < 40)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [sx, sy], [] => let x := sx.toNat; let y := sy.toNat; o.ret.toNat == ((y + (301*((x*7+3)/4)+17)%1000)%4294967296)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1], []⟩, by decide⟩
end dial
