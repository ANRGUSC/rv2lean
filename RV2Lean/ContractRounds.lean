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

/-! What a test that puts single bits together says, in numbers. -/
theorem N.bit_mask (x M k : Nat) (h : M = 2 ^ k) : V.and x M = M * (x / M % 2) := by
  subst h
  unfold V.and
  have e : x &&& 2 ^ k = 2 ^ k * (x / 2 ^ k % 2) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : k = i
    · subst hi
      rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with c | c
      · simp [c, Nat.testBit_eq_decide_div_mod_eq]
      · simp [c, Nat.testBit_eq_decide_div_mod_eq, Nat.div_self (Nat.two_pow_pos k)]
    · rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with c | c
      · simp [c, hi]
      · simp [c, hi, Nat.testBit_two_pow]
  exact e
theorem N.or_zero (a b : Nat) : (V.or a b = 0 ∧ a = 0 ∧ b = 0) ∨ (0 < V.or a b ∧ 0 < a + b) := by
  unfold V.or
  rcases Nat.eq_zero_or_pos (a ||| b) with h | h
  · exact .inl ⟨h, Nat.or_eq_zero_iff.mp h⟩
  · refine .inr ⟨h, ?_⟩
    rcases Nat.eq_zero_or_pos (a + b) with c | c
    · have : a = 0 ∧ b = 0 := by omega
      simp [this.1, this.2] at h
    · exact c

/-- The low bit of an XOR, as a sum. A simplifier may have written the test of that bit with one of the operands. -/
theorem N.xor_low {x a b : Nat} (h : x = V.xor a b) : x % 2 = (a % 2 + b % 2) % 2 := by
  subst h
  have e : V.xor a b % 2 = (a % 2) ^^^ (b % 2) := Nat.xor_mod_two_pow (n := 1)
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one a with c | c <;> rcases Nat.mod_two_eq_zero_or_one b with d | d <;> simp [c, d]

/-- The low bits of the operands of an XOR that has a name, which a test may hold in the place of the low bit of the name. -/
theorem N.xor_fold {x a b p q : Nat} (h : x = V.xor a b) (hp : p = a) (hq : q = b) : V.xor (p % 2) (q % 2) = x % 2 := by
  subst h hp hq
  exact (Nat.xor_mod_two_pow (n := 1)).symm
theorem N.two_bounds {a b : Nat} (h : a = b) : a ≤ b ∧ b ≤ a := by omega
theorem N.xor_bits (a b : Nat) : V.xor (a % 2) (b % 2) = (a % 2 + b % 2) % 2 := by
  unfold V.xor
  rcases Nat.mod_two_eq_zero_or_one a with c | c <;> rcases Nat.mod_two_eq_zero_or_one b with d | d <;> simp [c, d]

/-- The facts of `N.bit_mask` and `N.or_zero` for the words in the tests `facts`. -/
def bitFacts (facts : Array (Expr × Expr)) : Array (Expr × Expr) := Id.run do
  let mut out := #[]
  let mut seen : Std.HashSet Expr := {}
  for (t, _) in facts do
    for e in RoundMatch.wordTerms bare t do
      if seen.contains e then continue
      seen := seen.insert e
      if let some (x, m) := isV "and" e then
        if let some M := litOf? m then
          if M > 0 && M == 2 ^ M.log2 then
            out := out.push (eqNat e (mulN m (modN (divN x m) (lit 2))), mkAppN (.const ``N.bit_mask []) #[x, m, lit M.log2, reflNat m])
      if let some (a, b) := isV "xor" e then
        let bit? (x : Expr) : Option Expr := do
          guard (x.isAppOfArity ``HMod.hMod 6 && litOf? (x.getArg! 5) == some 2)
          return x.getArg! 4
        if let (some x, some y) := (bit? a, bit? b) then
          out := out.push (eqNat e (modN (addN a b) (lit 2)), mkApp2 (.const ``N.xor_bits []) x y)
      if let some (a, b) := isV "or" e then
        let z := lit 0
        out := out.push (mkApp2 (.const ``Or []) (mkApp2 (.const ``And []) (eqNat e z) (mkApp2 (.const ``And []) (eqNat a z) (eqNat b z)))
          (mkApp2 (.const ``And []) (ltN z e) (ltN z (addN a b))), mkApp2 (.const ``N.or_zero []) a b)
  return out
where
  /-- enough of the tool to find its words -/
  bare : RoundMatch.Tool := {
    isWord := fun c => c.getPrefix == `RV2Lean.Contract.V && c != ``V.ltu && c != ``V.lts, isRead := fun _ => false, isTest := fun _ => false
    eval := fun _ _ => none, test := fun _ _ => none, halves := id, xor := (.anonymous, .anonymous), and := (.anonymous, .anonymous)
    or := (.anonymous, .anonymous), below := fun _ => return none, questions := return #[], theorem' := fun _ h => return h }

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
    let bits := bitFacts near
    -- the low bit of an XOR by the name of the XOR
    let defs := facts.filterMap fun (t, h) => do
      let (ty, x, v) ← t.app3? ``Eq
      guard (ty == nat && x.isFVar)
      return (x, v, h)
    let is (p a : Expr) : Option Expr :=
      if p == a then some (reflNat p) else defs.findSome? fun (x, v, h) => if x == p && v == a then some h else if x == a && v == p then some (symNat x v h) else none
    let mut folds : Array (Expr × Expr) := #[]
    for (t, _) in near do
      for e in RoundMatch.wordTerms bitFacts.bare t do
        let some (p, q) := isV "xor" e | continue
        unless p.isAppOfArity ``HMod.hMod 6 && q.isAppOfArity ``HMod.hMod 6 && litOf? (p.getArg! 5) == some 2 && litOf? (q.getArg! 5) == some 2 do continue
        let (p, q) := (p.getArg! 4, q.getArg! 4)
        for (x, v, h) in defs do
          let some (a, b) := isV "xor" v | continue
          if let (some hp, some hq) := (is p a, is q b) then
            folds := folds.push (eqNat e (modN x (lit 2)), mkAppN (.const ``N.xor_fold []) #[x, a, b, p, q, h, hp, hq])
            break
    let near := near ++ bits ++ folds
    let facts := facts ++ bits
    if (← IO.getEnv "RV2LEAN_NOTES") == some "2" then
      let text ← near.mapM fun (t, _) => do return toString (← ppExpr t)
      noteLine fun _ => s!"tests: {(" ;; ".intercalate text.toList).replace "\n" " "}"
    let two := lit 2
    let lows := facts.filterMap fun (t, h) => do
      let (_, x, v) ← t.app3? ``Eq
      guard x.isFVar
      let (a, b) ← isV "xor" v
      return (eqNat (modN x two) (modN (addN (modN a two) (modN b two)) two), mkAppN (.const ``N.xor_low []) #[x, a, b, h])
    /- The low bit of a name in the question, and the tests about the same words. They are given as two bounds: an equation about a name counts
    as its definition, and definitions of names that only such facts speak of would be left out. -/
    let around (c : Expr) : Array (Expr × Expr) := Id.run do
      let vars (e : Expr) := (collectFVars {} e).fvarIds
      let mine := vars c
      let first := lows.filter fun (t, _) => (vars ((t.getArg! 1))).any mine.contains && ((t.getArg! 1).getArg! 4).isFVar && mine.contains ((t.getArg! 1).getArg! 4).fvarId!
      if first.isEmpty then return #[]
      let more := first.flatMap fun (t, _) => vars t
      let defs := facts.filter fun (t, _) => (t.app3? ``Eq).any fun (ty, x, v) => ty == nat && x.isFVar &&
        (more.contains x.fvarId! || first.any fun (u, _) => (u.find? (· == v)).isSome)
      let words := more ++ defs.flatMap fun (t, _) => vars t
      let tests := near.filter fun (t, _) => (t.app3? ``Eq).any (fun (ty, x, _) => ty == nat && !x.isFVar) && (vars t).size > 0 && (vars t).any words.contains
      -- a test that failed is an inequation and no definition
      let failed := near.filter fun (t, _) => t.isAppOfArity ``Not 1 && ((t.getArg! 0).app3? ``Eq).any (·.1 == nat) && (vars t).any words.contains
      let limits := near.filter fun (t, _) => t.isAppOfArity ``LT.lt 4 && (t.getArg! 2).isFVar && ((vars t).any words.contains || (vars t).any mine.contains)
      -- what the definitions are made of is an unknown, so nothing of the round before comes in
      return limits ++ failed ++ defs.filter (fun (t, _) => !(first.any fun (u, _) => ((u.getArg! 1).getArg! 4) == t.getArg! 1)) ++ (first ++ tests).map fun (t, h) =>
        let (a, b) := (t.getArg! 1, t.getArg! 2)
        (mkApp2 (.const ``And []) (leN a b) (leN b a), mkAppN (.const ``N.two_bounds []) #[a, b, h])
    return #[settle cx near, fun c => do
      -- with the equations only a question about names: one that still holds inputs is about a round that was not matched, and the solver does
      -- not look at its limit while it takes such a term apart
      if (c.find? fun e => e.isAppOfArity ``BitVec.toNat 2).isSome || (RoundMatch.plainTerms c).size > 8 then return none
      let now ← IO.getNumHeartbeats
      let limited (x : MetaM (Option Expr)) : MetaM (Option Expr) :=
        tryCatchRuntimeEx (withTheReader Core.Context ({· with initHeartbeats := now, maxHeartbeats := 20000000}) x) fun _ => return none
      let few := around c
      unless few.isEmpty do
        if let some h ← limited (do return (← ((linear few c).run cx).run {}).1) then return some h
      limited (settle cx facts c)]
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
