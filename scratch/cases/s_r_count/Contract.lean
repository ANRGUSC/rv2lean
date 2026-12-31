import CC2Lean
open CC2Lean
namespace s_r_count
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [sx], [] => decide (sx.toNat < 2^32) && decide (sx.toNat < 64)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [sx], [] => let x := sx.toNat; o.ret.toNat == (if x*x/64 = 0 then 1 else if x*x/64 = 1 then 227 else if x*x/64 = 2 then 55336 else if x*x/64 = 3 then 13446426 else if x*x/64 = 4 then 77 else if x*x/64 = 5 then 18443 else if x*x/64 = 6 then 4482140 else if x*x/64 = 7 then 26 else if x*x/64 = 8 then 6145 else if x*x/64 = 9 then 1494043 else if x*x/64 = 10 then 8 else if x*x/64 = 11 then 2050 else if x*x/64 = 12 then 498013 else if x*x/64 = 13 then 3 else if x*x/64 = 14 then 684 else if x*x/64 = 15 then 166002 else if x*x/64 = 16 then 1 else if x*x/64 = 17 then 227 else if x*x/64 = 18 then 55336 else if x*x/64 = 19 then 13446426 else if x*x/64 = 20 then 77 else if x*x/64 = 21 then 18443 else if x*x/64 = 22 then 4482140 else if x*x/64 = 23 then 26 else if x*x/64 = 24 then 6145 else if x*x/64 = 25 then 1494043 else if x*x/64 = 26 then 8 else if x*x/64 = 27 then 2050 else if x*x/64 = 28 then 498013 else if x*x/64 = 29 then 3 else if x*x/64 = 30 then 684 else if x*x/64 = 31 then 166002 else if x*x/64 = 32 then 1 else if x*x/64 = 33 then 227 else if x*x/64 = 34 then 55336 else if x*x/64 = 35 then 13446426 else if x*x/64 = 36 then 77 else if x*x/64 = 37 then 18443 else if x*x/64 = 38 then 4482140 else if x*x/64 = 39 then 26 else if x*x/64 = 40 then 6145 else if x*x/64 = 41 then 1494043 else if x*x/64 = 42 then 8 else if x*x/64 = 43 then 2050 else if x*x/64 = 44 then 498013 else if x*x/64 = 45 then 3 else if x*x/64 = 46 then 684 else if x*x/64 = 47 then 166002 else if x*x/64 = 48 then 1 else if x*x/64 = 49 then 227 else if x*x/64 = 50 then 55336 else if x*x/64 = 51 then 13446426 else if x*x/64 = 52 then 77 else if x*x/64 = 53 then 18443 else if x*x/64 = 54 then 4482140 else if x*x/64 = 55 then 26 else if x*x/64 = 56 then 6145 else if x*x/64 = 57 then 1494043 else if x*x/64 = 58 then 8 else if x*x/64 = 59 then 2050 else if x*x/64 = 60 then 498013 else if x*x/64 = 61 then 3 else if x*x/64 = 62 then 684 else 0)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1], []⟩, by decide⟩
end s_r_count
