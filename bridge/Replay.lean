import Mixed

/-! Replacing the Sail decoder by RV2Lean's in any finite successful
    execution of a covered mixed-width image. Execution remains Sail's.
    Both runners fetch afresh at each PC, including after taken branches. -/
open Sail LeanRV32D.Functions Machine.RiscV RV2Lean.C
namespace Bridge.Mixed
noncomputable section
open Bridge.Maximum (put get)
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def Covered : Packet → Prop
  | .half lo hi => Decoder.HalfOK (lo.val + 256 * hi.val)
  | .full bytes => Decoder.WordOK (RV2Lean.word bytes)

def ValidIssue (width w : Nat) : Prop :=
  (width = 2 ∧ Decoder.HalfOK w) ∨ (width = 4 ∧ Decoder.WordOK w)

theorem locate_valid {packets : List Packet} (h : ∀ p ∈ packets, Covered p)
    {offset width w : Nat} (found : locate packets offset = some (width,w)) :
    ValidIssue width w := by
  induction packets generalizing offset with
  | nil => simp [locate] at found
  | cons p ps ih =>
    have hd := h p (by simp)
    have tail : ∀ q ∈ ps, Covered q := fun q hq => h q (by simp [hq])
    cases p <;> rw [locate] at found <;> split at found <;> try contradiction
    · split at found
      · cases found; exact Or.inl ⟨rfl,hd⟩
      · split at found
        · contradiction
        · exact ih tail found
    · split at found
      · cases found; exact Or.inr ⟨rfl,hd⟩
      · split at found
        · contradiction
        · exact ih tail found

def decodedIssue (width w : Nat) (s : CPU) : Option CPU := do
  let op ← if width = 2 then decode16 w else decode w
  match execute (Decoder.lower op) s with
  | .ok (.Retire_Success _) t => some t
  | _ => none

theorem issue_eq {s : CPU} (cfg : Decoder.Config s) {width w : Nat}
    (valid : ValidIssue width w) : issue width w s = decodedIssue width w s := by
  rcases valid with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · have ok := h.2.1
    have e := dispatchHalf h cfg
    cases hd : decode16 w with
    | none => simp [hd] at ok
    | some i =>
      rw [hd] at e
      simp only [issue,decodedIssue,e,hd]
      rfl
  · have ok := h.2.1
    have e := Decoder.dispatch h cfg
    cases hd : decode w with
    | none => simp [hd] at ok
    | some i =>
      rw [hd] at e
      simp only [issue,decodedIssue,sailStep,e,hd]
      rfl

/-- A check on the actual staged hart, with no hypothesis on the outcome
    of any instruction, branch, memory access or future step. -/
def configured (s : CPU) : Bool :=
  (match s.regs.get? .cur_privilege with | some .Machine => true | _ => false) &&
  (s.regs.get? .mseccfg == some 0#64) &&
  (s.regs.get? .misa == some 0x40001104#32)

theorem config_of_check {s : CPU} (h : configured s = true) : Decoder.Config s := by
  simp only [configured,Bool.and_eq_true,beq_iff_eq] at h
  have mode := h.1.1
  have hp : s.regs.get? .cur_privilege = some .Machine := by
    split at mode
    · assumption
    · contradiction
  exact ⟨⟨get _ _ _ hp,_,get _ _ _ h.1.2⟩,h.2⟩

def replay (image : Image) (fuel : Nat) (s : CPU) : Option CPU := do
  let pc ← s.regs.get? .PC
  if pc == 0#32 then return s
  match fuel with
  | 0 => none
  | n+1 =>
    let (width,w) ← fetch image pc
    let staged := put s .nextPC (pc + BitVec.ofNat 32 width)
    if configured staged then
      let t ← decodedIssue width w staged
      let dest ← t.regs.get? .nextPC
      replay image n (put t .PC dest)
    else none

/-- Equality of the entire final Sail state, for any number of steps.
    This is a decoder substitution theorem, not a comparison of RAM models. -/
theorem replay_sound (image : Image) (coverage : ∀ p ∈ image.text, Covered p)
    (fuel : Nat) (s t : CPU) (ok : replay image fuel s = some t) :
    run image fuel s = some t := by
  induction fuel generalizing s with
  | zero =>
    rw [replay] at ok
    rw [run]
    exact ok
  | succ n ih =>
    rw [replay] at ok
    rw [run]
    cases hp : s.regs.get? .PC with
    | none => simp [hp] at ok
    | some pc =>
      simp only [hp,Option.bind_eq_bind,Option.bind_some] at ok ⊢
      split at ok
      next h => rw [if_pos h]; exact ok
      next h =>
        rw [if_neg h]
        cases hf : fetch image pc with
        | none => simp [hf] at ok
        | some pair =>
          obtain ⟨width,w⟩ := pair
          have valid : ValidIssue width w := by
            unfold fetch at hf
            split at hf
            · exact locate_valid coverage hf
            · contradiction
          simp only [hf,Option.bind_some] at ok ⊢
          split at ok
          next enabled =>
            rw [issue_eq (config_of_check enabled) valid]
            cases hu : decodedIssue width w (put s .nextPC (pc + BitVec.ofNat 32 width)) with
            | none => simp [hu] at ok
            | some u =>
              simp only [hu,Option.bind_some] at ok ⊢
              cases hd : u.regs.get? .nextPC with
              | none => simp [hd] at ok
              | some dest =>
                simp only [hd,Option.bind_some] at ok ⊢
                exact ih _ ok
          · contradiction
end
end Bridge.Mixed

open Lean in
run_meta do
  let pinned ← collectAxioms ``Bridge.add_word
  for name in [``Bridge.Mixed.replay_sound,``Bridge.Mixed.issue_eq,``Bridge.Decoder.dispatch] do
    let actual ← collectAxioms name
    unless actual.all pinned.contains do
      throwError "Unexpected dependencies for {name} in {actual}"
    logInfo m!"{name} checked with {actual.size} transitive axioms"

namespace Bridge.Mixed
theorem cover_cons {p : Packet} {ps : List Packet} (hd : Covered p) (tl : ∀ q ∈ ps, Covered q) :
    ∀ q ∈ p::ps, Covered q := by
  intro q member
  rcases List.mem_cons.mp member with rfl | h
  · exact hd
  · exact tl q h
end Bridge.Mixed
