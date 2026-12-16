import RV2Lean.Layout

/-! Reusable call contracts, conditional transfers and joins of abstract stores. -/
open Machine.RiscV
namespace RV2Lean.Flow

/-- Check one helper for every return address. Callers instantiate the same
    certificate with their own continuation and abstract store. -/
structure Contract (tick : Action) (entry : Nat) where
  run : Nat → Fn
  sound : ∀ link, link % 4 = 0 → Sound tick entry link link (run link)
  cert : ∀ link, Layout.Cert (run link)

theorem Contract.apply {tick : Action} {p : Nat} (c : Contract tick p) (link : Nat) (aligned : link % 4 = 0)
    {base s v t} (h : Layout.Matches base s v)
    (ok : (c.cert link).check s = some (t,false)) :
    ∃ n w, Segment tick n (v.atPC p) (w.atPC link) ∧ Layout.Matches base t w := by
  obtain ⟨w,run,hw⟩ := (c.cert link).safe h ok
  obtain ⟨n,steps⟩ := c.sound link aligned _ _ _ run
  exact ⟨n,w,steps,hw⟩

/-- A callback may be implemented outside the selected image. Its proof
    must use the very same transition function as the caller. -/
structure Callback (tick : Action) where
  entry : Nat
  aligned : entry % 4 = 0
  code : Contract tick entry

/-- An ambient machine agrees with every selected instruction, even on
    traps and failed accesses. -/
structure Component (rom : Image) where
  tick : Action
  inside : ∀ (pc : Nat) (v : Values), index rom.base pc = some ((pc-rom.base)/4) →
    (pc-rom.base)/4 < rom.text.length → tick (v.atPC pc) = machine rom (v.atPC pc)

/-- The caller supplies a callback per site. No ABI assumption is granted. -/
structure Linked (rom : Image) extends Component rom where
  callback : Nat → Callback tick

theorem Component.atI {rom : Image} (env : Component rom) {plan : Plan} (ok : Valid rom plan)
    {pc : Nat} {v : Values} {z : Option State}
    (covered : index rom.base pc = some ((pc-rom.base)/4) ∧ (pc-rom.base)/4 < rom.text.length)
    (step : (plan[(pc-rom.base)/4]?).bind (fun a => a (v.atPC pc)) = z) :
    env.tick (v.atPC pc) = z := by
  rw [env.inside pc v covered.1 covered.2, specialize ok]
  exact Flow.atI covered.1 step

/-- Instruction fetch over two nonoverlapping images. Outside the caller
    use the second machine, which itself refuses addresses outside its text. -/
def pairStep (a b : Image) (s : State) : Option State :=
  if a.base ≤ s.pc ∧ s.pc < a.base + 4*a.text.length then machine a s else machine b s

private theorem in_span {rom : Image} {pc : Nat}
    (h : index rom.base pc = some ((pc-rom.base)/4)) (lim : (pc-rom.base)/4 < rom.text.length) :
    rom.base ≤ pc ∧ pc < rom.base + 4*rom.text.length := by
  unfold index at h
  split at h
  · omega
  · contradiction

/-- Link a separately checked helper to all callback sites of a caller.
    For heterogeneous sites construct a Linked value with a site-specific map. -/
def link (a b : Image)
    (separate : a.base + 4*a.text.length ≤ b.base ∨ b.base + 4*b.text.length ≤ a.base)
    (aligned : b.entry % 4 = 0)
    (helper : ∀ env : Component b, Contract env.tick b.entry) : Linked a where
  tick := pairStep a b
  inside := by
    intro pc v h lim
    have ok := in_span (rom := a) h lim
    exact ite_eq_left ok
  callback _ := ⟨b.entry,aligned,helper ⟨pairStep a b, by
    intro pc v h lim
    have ok := in_span (rom := b) h lim
    have out : ¬(a.base ≤ pc ∧ pc < a.base + 4*a.text.length) := by omega
    exact ite_eq_right out⟩⟩

/-- An indirect transfer checks the effective destination before writing rd.
    In particular rs1 may alias rd. -/
theorem Sound.indirect {tick : Action} {p q : Nat} {d : Reg} {link : Nat}
    {a : Values → Nat} (hp : p ≠ 0)
    (step : ∀ v : Values, a v = q → tick (v.atPC p) = some ((v.set d link).atPC q)) :
    Sound tick p q q (Flow.seq (guardTarget a q) (Flow.assign d (fun _ => link))) := by
  intro v w b h
  by_cases ht : a v = q
  · simp only [Flow.seq,guardTarget,ite_eq_left ht,Flow.leave,Flow.assign] at h
    change some (v.set d link,false) = some (w,b) at h
    cases h
    refine ⟨1,?_⟩
    intro n
    rw [Nat.add_comm, drive, step v ht]
    simp [Values.atPC,hp]
  · simp [Flow.seq,guardTarget,ht] at h

/-- Choose among simulations starting at the same PC. Selection consumes
    no instruction. Each arm proves the actual jump and the continuation,
    including the guard on the last possible destination. -/
theorem Sound.select {tick : Action} {pc exit back : Nat} {f g : Fn}
    {test : Values → Prop} [∀ v, Decidable (test v)]
    (yes : Sound tick pc exit back f) (no : Sound tick pc exit back g) :
    Sound tick pc exit back (Flow.fork test f g) := by
  intro v w b h
  unfold Flow.fork at h
  split at h
  · exact yes _ _ _ h
  · exact no _ _ _ h

namespace Layout

def Word.merge (x y : Word) : Word := if x = y then x else .unknown

theorem Word.merge_rep {x y : Word} {v n}
    (h : x.rep v n ∨ y.rep v n) : (x.merge y).rep v n := by
  unfold merge
  split
  next e => subst y; exact h.elim id id
  · trivial

/-- Keep only common register and cell facts. Every write on either path
    must be included in the frame, even if only one path performs the store. -/
def Store.merge (x y : Store) : Store where
  size := min x.size y.size
  reg r := (x.reg r).merge (y.reg r)
  cell p := (x.cell p).merge (y.cell p)
  writes := x.writes ++ y.writes

theorem Matches.merge {base x y v}
    (h : Matches base x v ∨ Matches base y v) : Matches base (x.merge y) v := by
  constructor
  · exact h.elim (fun l => Nat.le_trans (Nat.min_le_left ..) l.size)
      (fun r => Nat.le_trans (Nat.min_le_right ..) r.size)
  · intro i
    exact Word.merge_rep (h.imp (fun l => l.regs i) (fun r => r.regs i))
  · intro i sep
    rcases h with l|r
    · exact l.outside i (fun w hw => sep w (List.mem_append_left _ hw))
    · exact r.outside i (fun w hw => sep w (List.mem_append_right _ hw))
  · intro p lim
    exact Word.merge_rep (h.imp (fun l => l.memory p lim) (fun r => r.memory p lim))

  · simp [Store.merge]

namespace Cert

/-- If a predicate is unknown, both continuations must succeed and agree
    on whether control returns to the loop header. -/
def both {f g : Fn} (test : Values → Prop) [∀ v, Decidable (test v)]
    (yes : Cert f) (no : Cert g) : Cert (Flow.fork test f g) where
  effect := Effect.fork yes.effect no.effect
  check s := match yes.check s, no.check s with
    | some (x,b), some (y,c) => if b = c then some (x.merge y,b) else none
    | _, _ => none
  safe := by
    intro base s v t flag h e
    split at e
    next x b y c hx hy =>
      split at e
      next eq =>
        subst c
        cases e
        unfold Flow.fork
        split
        · obtain ⟨w,run,hw⟩ := yes.safe h hx
          exact ⟨w,run,Matches.merge (.inl hw)⟩
        · obtain ⟨w,run,hw⟩ := no.safe h hy
          exact ⟨w,run,Matches.merge (.inr hw)⟩
      · contradiction
    · contradiction

def branch {f g : Fn} (a b : Reg) (cond : Nat → Nat → Prop) [∀ x y, Decidable (cond x y)]
    (yes : Cert f) (no : Cert g) :
    Cert (Flow.fork (fun v => cond (v.get a) (v.get b)) f g) where
  effect := Effect.fork yes.effect no.effect
  check s := match s.operand a, s.operand b with
    | .known _, .known _ => (fork a b cond yes no).check s
    | _, _ => (both (fun v => cond (v.get a) (v.get b)) yes no).check s
  safe := by
    intro base s v t flag h e
    split at e
    · exact (fork a b cond yes no).safe h e
    · exact (both (fun v => cond (v.get a) (v.get b)) yes no).safe h e

end Cert
end Layout
end RV2Lean.Flow
