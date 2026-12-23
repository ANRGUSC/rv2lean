import RV2Lean.ESP32C3

/-!
Conservative open code composition for the C3 model. Each code window is
assumed to be separately bound to the input image. Unknown or overlapping
decodable windows fail, and there is no implicit external-call behavior.

The window algebra does not verify a loader, mutable instruction memory,
RTOS behavior, or application-specific callee contracts.
-/
namespace RV2Lean.C3Segments
open Machine.RiscV

def startsAt (image : C.Image) (pc : Nat) : Bool :=
  image.base ≤ pc && (C3.fetch image.text (pc - image.base)).isSome

def atPC (images : List C.Image) (pc : Nat) : Option C.Image :=
  match images.filter (fun image => startsAt image pc) with
  | [image] => some image
  | _ => none

private def unusedCode : C.Image := ⟨0, 0, []⟩

def step (images : List C.Image) (b : C3.Board) (input : C3.Input) : Option C3.Board :=
  match input with
  | .run => do
    let image ← atPC images b.cpu.pc
    C3.step image b .run
  | .irq vector => do
    let image ← atPC images vector
    C3.step image b (.irq vector)
  | .uartResult result => C3.step unusedCode b (.uartResult result)
  | .iret => C3.step unusedCode b .iret

theorem step_from_fetch (image : C.Image) (b : C3.Board) (w : Nat) (i : Instr)
    (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true)
    (inRange : (image.base ≤ b.cpu.pc && b.cpu.pc < modulus && b.cpu.pc % 2 == 0) = true)
    (resolved : C3.fetch image.text (b.cpu.pc - image.base) = some (w, i)) :
    C3.step image b .run = C3.execute b w i := by
  simp [C3.step, ready, inRange, resolved, guard]

theorem route_run (images : List C.Image) (b : C3.Board) (image : C.Image)
    (chosen : atPC images b.cpu.pc = some image) :
    step images b .run = C3.step image b .run := by
  simp [step, chosen]

theorem route_irq (images : List C.Image) (b : C3.Board) (image : C.Image) (v : Nat)
    (chosen : atPC images v = some image) :
    step images b (.irq v) = C3.step image b (.irq v) := by
  simp [step, chosen]

theorem reject_unknown_pc (images : List C.Image) (b : C3.Board)
    (absent : atPC images b.cpu.pc = none) : step images b .run = none := by
  simp [step, absent]

theorem reject_two_windows (images : List C.Image) (pc : Nat) (a b : C.Image)
    (rest : List C.Image)
    (overlap : images.filter (fun image => startsAt image pc) = a :: b :: rest) :
    atPC images pc = none := by
  simp [atPC, overlap]

def run (images : List C.Image) : C3.Board → List C3.Input → Option C3.Board
  | b, [] => some b
  | b, event :: more => do
    let next ← step images b event
    run images next more

theorem run_append (images : List C.Image) (b : C3.Board) (left right : List C3.Input) :
    run images b (left ++ right) = (run images b left).bind (fun middle => run images middle right) := by
  induction left generalizing b with
  | nil => rfl
  | cons event left ih =>
    simp only [List.cons_append, run]
    cases e : step images b event with
    | none => rfl
    | some next => exact ih next

theorem sequence (images : List C.Image) (b middle done : C3.Board)
    (before after : List C3.Input)
    (first : run images b before = some middle)
    (second : run images middle after = some done) :
    run images b (before ++ after) = some done := by
  rw [run_append, first]
  exact second

theorem execute_next_window_result (images : List C.Image) (b middle : C3.Board)
    (caller callee : C.Image)
    (before : atPC images b.cpu.pc = some caller)
    (edge : C3.step caller b .run = some middle)
    (after : atPC images middle.cpu.pc = some callee) :
    run images b [.run, .run] = C3.step callee middle .run := by
  change (step images b .run).bind (fun next => (step images next .run).bind some) = _
  rw [route_run images b caller before, edge]
  change (step images middle .run).bind some = _
  rw [route_run images middle callee after]
  cases C3.step callee middle .run <;> rfl

/-- An open transfer and callee run compose only with a checked handoff
state and a separately certified continuation. No call-return is fabricated. -/
theorem execute_next_window (images : List C.Image) (b middle done : C3.Board)
    (caller callee : C.Image)
    (before : atPC images b.cpu.pc = some caller)
    (edge : C3.step caller b .run = some middle)
    (after : atPC images middle.cpu.pc = some callee)
    (calleeStep : C3.step callee middle .run = some done) :
    run images b [.run, .run] = some done := by
  change (step images b .run).bind (fun next => (step images next .run).bind some) = _
  rw [route_run images b caller before, edge]
  change (step images middle .run).bind some = _
  rw [route_run images middle callee after, calleeStep] <;> rfl

end RV2Lean.C3Segments
