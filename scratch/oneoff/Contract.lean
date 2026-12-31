import CC2Lean
open CC2Lean
namespace oneoff
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [b] => b.length == 3
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions with
  | [[a, b, c]] => o.regions == i.regions && o.ret.toNat == (if a.toNat < 128 then 0 else 1) + 4 * (b.toNat / 64) + (if 78 ≤ c.toNat then 64 else 0)
  | _ => false
def contract : Contract := ⟨pre, post⟩
end oneoff
