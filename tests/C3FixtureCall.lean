import RV2Lean.C3Segments

/-!
Regression for the actual compiled app_main -> merge_component call from
ESP-IDF artifact 17194221326. This is not an industrial benchmark obligation.
The companion artifact check must verify the call and function bytes before
using this proof as binary evidence. The archived pair is documented in
`benchmarks/firmware-c3/LINKED_FIXTURE.md`.
-/
open Machine.RiscV RV2Lean

namespace C3FixtureCall

def caller : C.Image := ⟨0x42004b50, 0x42004b50, [.half 0x1d 0x20]⟩
def callee : C.Image := ⟨0x42004b76, 0x42004b76,
  [.full (0x63, 0x73, 0xb5, 0x00), .half 0x2e 0x85, .half 0x82 0x80]⟩
def image := [caller, callee]

def setPC (b : C3.Board) (pc : Nat) : C3.Board := {b with cpu := {b.cpu with pc := pc}}

def link (b : C3.Board) := setPC {b with cpu := write b.cpu 1 0x42004b52} 0x42004b76

def takeMove (b : C3.Board) := setPC b 0x42004b7a

def skipMove (b : C3.Board) := setPC b 0x42004b7c

def doMove (b : C3.Board) := setPC {b with cpu := write b.cpu 10 (read b.cpu 11)} 0x42004b7c

def back (b : C3.Board) := setPC b 0x42004b52

def Ready (b : C3.Board) := b.cpu.halted = false ∧ b.cpu.trap = none

theorem routeCaller : C3Segments.atPC image 0x42004b50 = some caller := by
  have h₁ : C3Segments.startsAt caller 0x42004b50 = true := by decide +kernel
  have h₂ : C3Segments.startsAt callee 0x42004b50 = false := by decide +kernel
  simp [C3Segments.atPC, image, h₁, h₂]

theorem routeCompare : C3Segments.atPC image 0x42004b76 = some callee := by
  have h₁ : C3Segments.startsAt caller 0x42004b76 = false := by decide +kernel
  have h₂ : C3Segments.startsAt callee 0x42004b76 = true := by decide +kernel
  simp [C3Segments.atPC, image, h₁, h₂]

theorem routeMove : C3Segments.atPC image 0x42004b7a = some callee := by
  have h₁ : C3Segments.startsAt caller 0x42004b7a = false := by decide +kernel
  have h₂ : C3Segments.startsAt callee 0x42004b7a = true := by decide +kernel
  simp [C3Segments.atPC, image, h₁, h₂]

theorem routeReturn : C3Segments.atPC image 0x42004b7c = some callee := by
  have h₁ : C3Segments.startsAt caller 0x42004b7c = false := by decide +kernel
  have h₂ : C3Segments.startsAt callee 0x42004b7c = true := by decide +kernel
  simp [C3Segments.atPC, image, h₁, h₂]

private theorem pStep (b : C3.Board) (win : C.Image) (w p : Nat) (i : Instr)
    (rdy : Ready b) (atPC : b.cpu.pc = p)
    (route : C3Segments.atPC image p = some win)
    (bounds : (win.base ≤ p && p < modulus && p % 2 == 0) = true)
    (decode : C3.fetch win.text (p - win.base) = some (w, i)) :
    C3Segments.step image b .run = C3.execute b w i := by
  have chosen : C3Segments.atPC image b.cpu.pc = some win := by rwa [atPC]
  rw [C3Segments.route_run _ _ _ chosen]
  apply C3Segments.step_from_fetch
  · simp [rdy.1, rdy.2]
  · rwa [atPC]
  · rwa [atPC]

theorem linked (b : C3.Board) (rdy : Ready b) (pc : b.cpu.pc = 0x42004b50) :
    C3Segments.step image b .run = some (link b) := by
  rw [pStep b caller 2 0x42004b50 (.jal 1 38) rdy pc routeCaller (by decide +kernel) (by decide +kernel)]
  simp only [C3.execute, C.execute, C.jumpTo, pc] <;> rfl

theorem compared (b : C3.Board) (rdy : Ready b) (pc : b.cpu.pc = 0x42004b76) :
    C3Segments.step image b .run =
      some (if read b.cpu 10 < read b.cpu 11 then takeMove b else skipMove b) := by
  rw [pStep b callee 4 0x42004b76 (.bgeu 10 11 6) rdy pc routeCompare (by decide +kernel) (by decide +kernel)]
  by_cases br : read b.cpu 10 < read b.cpu 11
  · have h : ¬ (read b.cpu 10 ≥ read b.cpu 11) := Nat.not_le.mpr br
    simp [C3.execute, C.execute, C.choose, h, br, C.fall, takeMove, setPC, pc] <;> rfl
  · have h : read b.cpu 10 ≥ read b.cpu 11 := Nat.le_of_not_gt br
    simp [C3.execute, C.execute, C.choose, h, br, branch, skipMove, setPC, pc] <;> rfl

theorem moved (b : C3.Board) (rdy : Ready b) (pc : b.cpu.pc = 0x42004b7a) :
    C3Segments.step image b .run = some (doMove b) := by
  rw [pStep b callee 2 0x42004b7a (.add 10 0 11) rdy pc routeMove (by decide +kernel) (by decide +kernel)]
  change (C.data 2 b.cpu (exec (.add 10 0 11) b.cpu)).map (fun cpu => { b with cpu := cpu }) = _
  simp [C.data, exec, Machine.RiscV.read, write, next, pc, rdy.2, doMove, setPC, mask, modulus]

theorem returned (b : C3.Board) (rdy : Ready b) (pc : b.cpu.pc = 0x42004b7c)
    (ra : read b.cpu 1 = 0x42004b52) :
    C3Segments.step image b .run = some (back b) := by
  rw [pStep b callee 2 0x42004b7c (.jalr 0 1 0) rdy pc routeReturn (by decide +kernel) (by decide +kernel)]
  simp only [C3.execute, C.execute, C.jumpTo, addr, ra] <;> rfl

private theorem link_ready (b : C3.Board) (h : Ready b) : Ready (link b) := h
private theorem choose_ready (b : C3.Board) (h : Ready b) : Ready (takeMove b) := h
private theorem skip_ready (b : C3.Board) (h : Ready b) : Ready (skipMove b) := h
private theorem move_ready (b : C3.Board) (h : Ready b) : Ready (doMove b) := h

private theorem link_a0 (b : C3.Board) : read (link b).cpu 10 = read b.cpu 10 := rfl
private theorem link_a1 (b : C3.Board) : read (link b).cpu 11 = read b.cpu 11 := rfl
private theorem link_ra (b : C3.Board) : read (link b).cpu 1 = 0x42004b52 := rfl
private theorem move_ra (b : C3.Board) : read (doMove b).cpu 1 = read b.cpu 1 := rfl
private theorem move_a0 (b : C3.Board) : read (doMove b).cpu 10 = read b.cpu 11 := by
  simp [doMove, setPC, Machine.RiscV.read, write, mask]

/-- The real compressed caller, exact merge body and nonzero application
return address compose for both complete function paths and all argument
words. Runtime loading and execution without preemption during this
register-only call are premises of the board model, not device claims. -/
theorem linked_unsigned_max (b : C3.Board) (rdy : Ready b) (pc : b.cpu.pc = 0x42004b50) :
    ∃ out,
      C3Segments.run image b
        (if read b.cpu 10 < read b.cpu 11 then [.run, .run, .run, .run] else [.run, .run, .run]) = some out ∧
      out.cpu.pc = 0x42004b52 ∧
      read out.cpu 10 = max (read b.cpu 10) (read b.cpu 11) ∧
      out.cpu.memory = b.cpu.memory ∧ out.writes = b.writes ∧ out.io = b.io := by
  have call := linked b rdy pc
  have cmp := compared (link b) (link_ready b rdy) rfl
  rw [link_a0, link_a1] at cmp
  by_cases less : read b.cpu 10 < read b.cpu 11
  · have nextCmp : C3Segments.step image (link b) .run = some (takeMove (link b)) := by
      simpa [less] using cmp
    have nextMov := moved (takeMove (link b)) (choose_ready _ (link_ready b rdy)) rfl
    have nextRet := returned (doMove (takeMove (link b)))
      (move_ready _ (choose_ready _ (link_ready b rdy))) rfl
      (by rw [move_ra]; exact link_ra b)
    refine ⟨back (doMove (takeMove (link b))), ?_, rfl, ?_, rfl, rfl, rfl⟩
    · simp [less, C3Segments.run, call, nextCmp, nextMov, nextRet]
    · change read (doMove (takeMove (link b))).cpu 10 = _
      rw [move_a0]
      change read (link b).cpu 11 = _
      rw [link_a1, Nat.max_eq_right (Nat.le_of_lt less)]
  · have nextCmp : C3Segments.step image (link b) .run = some (skipMove (link b)) := by
      simpa [less] using cmp
    have nextRet := returned (skipMove (link b)) (skip_ready _ (link_ready b rdy)) rfl (link_ra b)
    refine ⟨back (skipMove (link b)), ?_, rfl, ?_, rfl, rfl, rfl⟩
    · simp [less, C3Segments.run, call, nextCmp, nextRet]
    · change read (link b).cpu 10 = _
      rw [link_a0, Nat.max_eq_left (Nat.le_of_not_gt less)]

/-- Prepare only the live argument registers and instruction controls.
All other board state comes from the caller. -/
def prepareCall (b : C3.Board) (x y : BitVec 32) : C3.Board :=
  { b with cpu := { b.cpu with
      pc := 0x42004b50
      halted := false
      trap := none
      regs := fun i => if i = 10 then x.toNat else if i = 11 then y.toNat else b.cpu.regs i } }

theorem caller_coverage (b : C3.Board) (x y : BitVec 32) :
    Ready (prepareCall b x y) ∧ (prepareCall b x y).cpu.pc = 0x42004b50 ∧
    read (prepareCall b x y).cpu 10 = x.toNat ∧
    read (prepareCall b x y).cpu 11 = y.toNat := by
  refine ⟨⟨rfl, rfl⟩, rfl, ?_, ?_⟩
  · change x.toNat % (2^32) = x.toNat
    exact Nat.mod_eq_of_lt x.isLt
  · change y.toNat % (2^32) = y.toNat
    exact Nat.mod_eq_of_lt y.isLt

/-- The external caller supplies any pair of unsigned words. Both paths
return an actual state. There are no path or memory preconditions. -/
theorem all_argument_pairs (b : C3.Board) (x y : BitVec 32) :
    ∃ out, C3Segments.run image (prepareCall b x y)
      (if x.toNat < y.toNat then [.run, .run, .run, .run] else [.run, .run, .run]) = some out ∧
      out.cpu.pc = 0x42004b52 ∧ read out.cpu 10 = max x.toNat y.toNat ∧
      out.cpu.memory = b.cpu.memory ∧ out.writes = b.writes ∧ out.io = b.io := by
  obtain ⟨ready, pc, ax, ay⟩ := caller_coverage b x y
  have result := linked_unsigned_max (prepareCall b x y) ready pc
  rw [ax, ay] at result
  exact result

#print axioms caller_coverage
#print axioms all_argument_pairs
end C3FixtureCall

