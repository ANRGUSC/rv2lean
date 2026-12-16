import RV2Lean.Sparse

/-! A producer-supplied search tree accelerates large proofs. Every successful
    lookup is checked against the same address list and instruction plan. -/
open Machine.RiscV
namespace RV2Lean.Sparse

inductive Tree where
  | leaf (pc : Nat) (action : Action)
  | fork (pivot : Nat) (left right : Tree)

namespace Tree

def entries : Tree → List (Nat × Action)
  | .leaf pc a => [(pc,a)]
  | .fork _ l r => l.entries ++ r.entries

def lookup (pc : Nat) : Tree → Option Action
  | .leaf q a => if q = pc then some a else none
  | .fork p l r => if pc < p then l.lookup pc else r.lookup pc

theorem member {t : Tree} {pc : Nat} {a : Action} (h : t.lookup pc = some a) :
    (pc,a) ∈ t.entries := by
  induction t with
  | leaf q b =>
    simp only [lookup] at h
    split at h
    · cases h
      simp_all [entries]
    · contradiction
  | fork p l r ihl ihr =>
    simp only [entries,List.mem_append]
    simp only [lookup] at h
    split at h
    · exact .inl (ihl h)
    · exact .inr (ihr h)

def sorted : List Nat → Bool
  | a::b::xs => decide (a < b) && sorted (b::xs)
  | _ => true

theorem ordered {xs : List Nat} (h : sorted xs = true) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b ys =>
      simp only [sorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have rest := ih h.2
      refine .cons ?_ rest
      intro y mem
      rcases List.mem_cons.mp mem with eq|m
      · exact eq.symm ▸ h.1
      · exact Nat.lt_trans h.1 ((List.pairwise_cons.mp rest).1 y m)

private theorem position {xs : List (Nat × Action)} {pc : Nat} {a : Action}
    (sortedPC : (xs.map Prod.fst).Pairwise (· < ·)) (mem : (pc,a) ∈ xs) :
    let i := (xs.map Prod.fst).idxOf pc
    (xs.map Prod.fst)[i]? = some pc ∧ (xs.map Prod.snd)[i]? = some a := by
  induction xs with
  | nil => contradiction
  | cons head xs ih =>
    simp only [List.map_cons,List.pairwise_cons] at sortedPC
    rcases List.mem_cons.mp mem with rfl | tail
    · simp
    · have lt : head.1 < pc := sortedPC.1 pc (List.mem_map.mpr ⟨_,tail,rfl⟩)
      simpa [List.idxOf_cons,Nat.ne_of_lt lt,Ne.symm (Nat.ne_of_lt lt)] using ih sortedPC.2 tail

structure Matches (t : Tree) (pcs : List Nat) (plan : Plan) : Prop where
  locations : t.entries.map Prod.fst = pcs
  actions : t.entries.map Prod.snd = plan
  order : sorted pcs = true

def enabled (t : Tree) (pc : Nat) : Bool :=
  decide (pc < modulus ∧ pc % 4 = 0) && (t.lookup pc).isSome

theorem atI {pc : Nat} {pcs : List Nat} {v : Flow.Values} {z : Option State}
    {plan : Plan} {t : Tree} (matchTree : t.Matches pcs plan)
    (guard : t.enabled pc = true)
    (h : (t.lookup pc).bind (fun a => a (v.atPC pc)) = z) :
    dispatch pcs plan (v.atPC pc) = z := by
  obtain ⟨rfl,rfl,order⟩ := matchTree
  simp only [enabled,Bool.and_eq_true,decide_eq_true_eq] at guard
  obtain ⟨⟨lt,aligned⟩,someAction⟩ := guard
  cases found : t.lookup pc with
  | none => simp [found] at someAction
  | some a =>
    obtain ⟨ok,act⟩ := position (ordered order) (member found)
    apply Sparse.atI
    · simp [locate,lt,aligned,ok]
    · rwa [act,← found]

end Tree
end RV2Lean.Sparse

namespace RV2Lean.Sparse

/-- The surrounding machine agrees with the sparse bytes. Each external
    implementation must be proved against that same transition. -/
structure Linked (rom : Code) where
  tick : Action
  inside : ∀ (pc : Nat) (v : Flow.Values), pc ∈ rom.locations →
    tick (v.atPC pc) = machine rom (v.atPC pc)
  callback : Nat → Flow.Callback tick

theorem Linked.atI {rom : Code} (env : Linked rom) {plan : Plan} {t : Tree}
    (ok : Checked rom plan) (mt : t.Matches rom.locations plan)
    {pc : Nat} {v : Flow.Values} {z : Option State}
    (guard : t.enabled pc = true)
    (step : (t.lookup pc).bind (fun a => a (v.atPC pc)) = z) :
    env.tick (v.atPC pc) = z := by
  have mem : pc ∈ rom.locations := by
    rw [← mt.locations]
    cases h : t.lookup pc with
    | none => simp [Tree.enabled,h] at guard
    | some act => exact List.mem_map.mpr ⟨(pc,act), Tree.member h, rfl⟩
  rw [env.inside pc v mem,specialize ok]
  exact Tree.atI mt guard step

end RV2Lean.Sparse
