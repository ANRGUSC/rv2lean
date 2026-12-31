import CC2Lean
open CC2Lean
namespace p_q_turns
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [sx], [] => decide (sx.toNat < 2^32) && decide (sx.toNat < 50)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [sx], [] => let x := sx.toNat; o.ret.toNat == (if x < 50 then (List.range ((x*x/32)%6)).foldl (fun r i => (r*3) ^^^ i) 1 else 0)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1], []⟩, by decide⟩
end p_q_turns
