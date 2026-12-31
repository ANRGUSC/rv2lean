import CC2Lean
open CC2Lean
namespace p_ledger2
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [sx], [] => decide (sx.toNat < 2^32) && decide (sx.toNat < 1900)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [sx], [] => let x := sx.toNat; o.ret.toNat == (if x < 1900 then (31*x+5)%239 else 7)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1], []⟩, by decide⟩
end p_ledger2
