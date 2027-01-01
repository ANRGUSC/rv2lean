import RV2Lean.ContractFacts
import RV2Lean.RoundMatch

/-! The leaf of a path that ran by rounds ([`ContractFold`](ContractFold.lean)): what the matching in [`RoundMatch`](RoundMatch.lean) needs from
this tool, and its tactics. -/
open Lean Meta Elab Tactic
namespace RV2Lean.Contract.Auto

theorem N.both_xor {a b c d : Nat} (ha : a < 4294967296) (hc : c < 4294967296) :
    (a + 4294967296 * b) ^^^ (c + 4294967296 * d) = V.xor a c + 4294967296 * V.xor b d := RoundMatch.both_xor ha hc
theorem N.both_and {a b c d : Nat} (ha : a < 4294967296) (hc : c < 4294967296) :
    (a + 4294967296 * b) &&& (c + 4294967296 * d) = V.and a c + 4294967296 * V.and b d := RoundMatch.both_and ha hc
theorem N.both_or {a b c d : Nat} (ha : a < 4294967296) (hc : c < 4294967296) :
    (a + 4294967296 * b) ||| (c + 4294967296 * d) = V.or a c + 4294967296 * V.or b d := RoundMatch.both_or ha hc

/-- The words of this tool are the constants `V.*`. -/
def roundTool : RoundMatch.Tool where
  isWord c := c.getPrefix == `RV2Lean.Contract.V && c != ``V.ltu && c != ``V.lts
  isRead c := c == ``V.cat || c == ``V.byte
  isTest c := c == ``V.ltu || c == ``V.lts
  eval c xs := match c, xs with
    | ``V.cat, #[x, y, z, w] => some (V.cat x y z w)
    | ``V.sx8, #[x] => some (V.sx8 x)
    | ``V.sx16, #[x] => some (V.sx16 x)
    | _, #[x, y] => evalOp c.getString! x y
    | _, _ => none
  test c xs := match c, xs with
    | ``V.ltu, #[x, y] => some (decide (V.ltu x y))
    | ``V.lts, #[x, y] => some (decide (V.lts x y))
    | _, _ => none
  halves bs := #[cat4 bs[0]! bs[1]! bs[2]! bs[3]!, cat4 bs[4]! bs[5]! bs[6]! bs[7]!]
  xor := (``V.xor, ``N.both_xor)
  and := (``V.and, ``N.both_and)
  or := (``V.or, ``N.both_or)
  below x := do
    let (cx, _) ← leafCx
    return (← ((below x two32 : M _).run cx).run {}).1
  questions := do
    let (cx, facts) ← leafCx
    -- not the premises with cases: a solver would split them for every question
    let facts := facts.filter fun (t, _) => (t.find? fun e => e.isAppOfArity ``ite 5 && e.getArg! 0 != nat || e.isAppOfArity ``Or 2).isNone
    -- The tests of the path speak of the same words by name, so they decide without the equations of the names. With them a question about
    -- one word drags in what it was computed from, round after round.
    let near := facts.filter fun (t, _) => !(t.app3? ``Eq).any fun (ty, x, _) => ty == nat && x.isFVar
    return #[settle cx near, fun c => do
      -- with the equations only a question about names: one that still holds inputs is about a round that was not matched, and the solver does
      -- not look at its limit while it takes such a term apart
      if (c.find? fun e => e.isAppOfArity ``BitVec.toNat 2).isSome || c.approxDepth > 14 then return none
      let now ← IO.getNumHeartbeats
      tryCatchRuntimeEx (withTheReader Core.Context ({· with initHeartbeats := now, maxHeartbeats := 20000000}) (settle cx facts c)) fun _ => return none]
  theorem' t pf := addTheorem t pf
  note := noteLine
  loud := return (← IO.getEnv "RV2LEAN_NOTES").any (· ≥ "2")

/-- One round read off the definitions of the word operations. This is for steps that no arithmetic rule takes apart, such as a product of
two words that are not constants: the contract and the run then write the same terms. -/
macro "contract_same_words" : tactic => `(tactic| (
  subst_vars
  simp only [V.add, V.sub, V.mul, V.mulhu, V.shl, V.shr, V.and, V.or, V.xor, Nat.reduceMod, Nat.reducePow, Nat.reduceMul, Nat.mod_mod]
  first | done | rfl | ac_rfl | omega))

elab "contract_halves" : tactic => RoundMatch.halves roundTool
elab "contract_shared" "=>" tac:tacticSeq : tactic => RoundMatch.closeShared roundTool (evalTactic tac)
elab "contract_rounds" "=>" tac:tacticSeq : tactic => RoundMatch.matchWords roundTool (evalTactic tac)
elab "contract_decided" : tactic => RoundMatch.decideCases roundTool
elab "contract_opaque" : tactic => RoundMatch.dropEquations roundTool

/-- A line on standard error, with the number of goals, if `RV2LEAN_NOTES` is set. -/
elab "contract_note" t:str : tactic => do
  let gs ← getUnsolvedGoals
  noteLine fun _ => s!"leaf: {t.getString}, {gs.length} goals"
  if (← IO.getEnv "RV2LEAN_NOTES") == some "3" then
    for g in gs do
      let text := toString (← ppGoal g)
      noteLine fun _ => s!"goal: {text.replace "\n" " "}"

/-! The bytes of a number that is read from eight bytes, one step at a time: a solver needs seconds for each of them. -/
theorem N.cat_pair (a b c d : BitVec 8) (h : Nat) : V.cat a.toNat b.toNat c.toNat d.toNat + 4294967296 * h =
    a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * (d.toNat + 256 * h))) := by
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  unfold V.cat; omega
theorem N.cat_four (a b c d : BitVec 8) : V.cat a.toNat b.toNat c.toNat d.toNat = a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)) := by
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  unfold V.cat; omega
theorem N.byte_rest (a : BitVec 8) (r : Nat) : (a.toNat + 256 * r) / 256 = r := by have := a.isLt; omega
theorem N.byte_first (a : BitVec 8) (r : Nat) : (a.toNat + 256 * r) % 256 = a.toNat := by have := a.isLt; omega
theorem N.byte_only (a : BitVec 8) : a.toNat % 256 = a.toNat := by have := a.isLt; omega

theorem N.mulhu_open (a b : Nat) : V.mulhu a b = a * b / 4294967296 := rfl

/-- Write small quotients that are equal as linear terms in one way, in the goal and in the facts: the index of a table as the run computes
it, and as the contract does. A condition on the one is then a condition on the other. -/
elab "contract_same" : tactic => do
  if (← getUnsolvedGoals).isEmpty then return
  let mut g ← getMainGoal
  let ids ← g.withContext do
    let mut ids : Array FVarId := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if (← isProp ty) && (RoundMatch.plainTerms ty).any (·.isAppOfArity ``HDiv.hDiv 6) then ids := ids.push d.fvarId
    return ids
  let (all, g') ← g.revert ids (preserveOrder := true)
  g := g'
  let eqs ← g.withContext do
    let (cx, _) ← leafCx
    let mut kept : Array Expr := #[]
    let mut eqs : Array (Expr × Expr) := #[]
    for t in RoundMatch.plainTerms (← instantiateMVars (← g.getType)) do
      unless t.isAppOfArity ``HDiv.hDiv 6 && t.hasFVar && kept.size < 12 do continue
      let (r, _) ← ((do try pure (some (← ub t).1) catch _ => pure none : M _).run cx).run {}
      unless r.any (· ≤ 65536) do continue
      let mut same := false
      for u in kept do
        if let some h := (← ((linear #[] (eqNat t u)).run cx).run {}).1 then
          eqs := eqs.push (t, hinted (eqNat t u) h)
          same := true
          break
      unless same do kept := kept.push t
    return eqs
  for (t, h) in eqs do
    g ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      unless (ty.find? (· == t)).isSome do return g
      let r ← g.rewrite ty h
      g.replaceTargetEq r.eNew r.eqProof
  let (_, g') ← g.introNP all.size
  replaceMainGoal [g']

end RV2Lean.Contract.Auto
