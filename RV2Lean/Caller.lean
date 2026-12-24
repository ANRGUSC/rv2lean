import RV2Lean.Rules

/-! Return to the actual caller, whoever that is.

    `Total` and `Correct` start with ra = 0 and stop at PC 0. A jump through a
    zero pointer reaches the same PC, so those statements can hold for code that
    never returns. `EveryCaller` lets the caller's address vary. One program and
    one set of remaining registers must return to all of them, so no fixed
    target can pass. Existing statements and generated proofs are unchanged. -/
open Machine.RiscV
namespace RV2Lean

/-- `Total` with an explicit continuation. -/
def TotalAt (tick : Action) (back : Nat) (s : State) (v : Nat) (m : List Byte)
    (log : List Event) : Prop :=
  ∃ n, observe (drive tick back n s) = some (v, frame s, m, log)

theorem totalAt_zero {tick : Action} {s : State} {v : Nat} {m : List Byte} {log : List Event} :
    TotalAt tick 0 s v m log ↔ Total tick s v m log := Iff.rfl

/-- The same entry state with the caller's address in ra. -/
def calledFrom (back : Nat) (s : State) : State :=
  {s with regs := fun r => if r = 1 then back else s.regs r}

/-- A possible return address: aligned, in range, and not itself an
    instruction of the program under proof. Use `align = 2` with compressed code. -/
structure Caller (tick : Action) (align back : Nat) : Prop where
  small : back < modulus
  aligned : back % align = 0
  outside : ∀ s : State, s.pc = back → tick s = none

/-- The run returns to every possible caller with one result. Final RAM and
    events may mention the return address, since a function can spill ra. -/
def EveryCaller (tick : Action) (align : Nat) (s : State) (v : Nat)
    (m : Nat → List Byte) (log : Nat → List Event) : Prop :=
  ∀ back, Caller tick align back → TotalAt tick back (calledFrom back s) v (m back) (log back)

/-- Every aligned address outside the text is a possible caller. -/
theorem Caller.of_image (rom : Image) {back : Nat} (small : back < modulus) (aligned : back % 4 = 0)
    (sep : back < rom.base ∨ rom.base + 4*rom.text.length ≤ back) : Caller (machine rom) 4 back where
  small := small
  aligned := aligned
  outside s pc := by
    unfold machine index
    rw [pc]
    rcases sep with h | h
    · rw [ite_eq_right (by omega)]; rfl
    · split
      · next hi =>
        cases hi
        have : rom.text[(back-rom.base)/4]? = none := List.getElem?_eq_none (by omega)
        simp [this]
      · rfl

/-- The existing statement is the instance with return address 0. -/
theorem EveryCaller.total {tick : Action} {align v : Nat} {s : State} {m : Nat → List Byte}
    {log : Nat → List Event} (h : EveryCaller tick align s v m log) (zero : Caller tick align 0) :
    Total tick (calledFrom 0 s) v (m 0) (log 0) := h 0 zero

theorem calledFrom_enter (pc x y z : Nat) (s : State) :
    calledFrom 0 (enter pc x y z s) = enter pc x y z s := by
  unfold calledFrom enter
  congr 1
  funext r
  by_cases h : r = 1 <;> simp [h]

/-- Recover the published scalar contract from the stronger statement. -/
theorem EveryCaller.correct {rom : Image} {pc x y z v : Nat} {s : State}
    (h : EveryCaller (machine rom) 4 (enter pc x y z s) v (fun _ => s.memory) (fun _ => s.events))
    (zero : Caller (machine rom) 4 0) : Correct rom (enter pc x y z s) v := by
  have t := h.total zero
  rw [calledFrom_enter] at t
  exact Total.correct t

/-- One step never crosses the caller, because the program has no code there. -/
theorem stepAt {tick : Action} {align back n : Nat} {s : State} (env : Caller tick align back)
    (t : State) (live : (s.halted || s.trap.isSome) = false) (step : tick s = some t) :
    drive tick back (n+1) s = drive tick back n t := by
  have ne : s.pc ≠ back := by
    intro e
    rw [env.outside s e] at step
    contradiction
  rw [drive, live, step]
  simp [ne]

theorem advanceAt {b n align back : Nat} {p : Plan} {s : State}
    (env : Caller (dispatch b p) align back) (pc i : Nat) (t : State)
    (live : (s.halted || s.trap.isSome) = false) (hp : s.pc = pc) (hi : index b pc = some i)
    (he : (p[i]?).bind (fun a => a s) = some t) :
    drive (dispatch b p) back (n+1) s = drive (dispatch b p) back n t := by
  apply stepAt env t live
  unfold dispatch
  rw [hp, hi]
  exact he

theorem arrived {tick : Action} {back n : Nat} {s : State}
    (live : (s.halted || s.trap.isSome) = false) (pc : s.pc = back) :
    observe (drive tick back n s) = some (read s 10, frame s, s.memory, s.events) := by
  cases n <;> simp [drive,live,pc,observe]

theorem clear_low {x : Nat} (small : x < modulus) (even : x % 2 = 0) : x &&& 0xfffffffe = x := by
  have h : ∀ y : BitVec 32, y &&& 1#32 = 0#32 → y &&& 0xfffffffe#32 = y := by
    intro y z
    have split : y &&& (1#32 ||| 0xfffffffe#32) = y := by
      rw [show 1#32 ||| 0xfffffffe#32 = BitVec.allOnes 32 from by decide, BitVec.and_allOnes]
    rw [BitVec.and_or_distrib_left, z, BitVec.zero_or] at split
    exact split
  have z : BitVec.ofNat 32 x &&& 1#32 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (1 % 2^32) = 2^1-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have n := congrArg BitVec.toNat (h _ z)
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at n
  unfold modulus at small
  rwa [Nat.mod_eq_of_lt small] at n

/-- `ret` with an arbitrary caller. -/
theorem ret_to {s : State} {back : Nat} (ra : read s 1 = back) (small : back < modulus)
    (aligned : back % 4 = 0) :
    jump s 0 (addr s 1 0 &&& 0xfffffffe) = some {s with pc := back} := by
  rw [addr_zero, ra, clear_low small (by omega)]
  simp only [jump, aligned, ite_true]
  rfl

/-- Reaching a different address without code there rules out a return. -/
theorem strays {tick : Action} {back n : Nat} {s : State}
    (h : (match drive tick back n s with | .outside _ => true | _ => false) = true)
    (v : Nat) (m : List Byte) (log : List Event) : ¬ TotalAt tick back s v m log := by
  have fixed : ∀ (n k : Nat) (s u t : State), drive tick back n s = .outside u →
      drive tick back k s ≠ .returned t := by
    intro n
    induction n with
    | zero =>
      intro k s u t e
      simp only [drive] at e
      split at e
      · contradiction
      · split at e <;> contradiction
    | succ n ih =>
      intro k s u t e r
      simp only [drive] at e
      split at e
      · contradiction
      next live =>
        split at e
        · contradiction
        next ne =>
          cases k with
          | zero => simp [drive,live,ne] at r
          | succ k =>
            simp only [drive,live,ne] at r
            split at e
            next none => simp [none] at r
            next w some =>
              simp only [some] at r
              exact ih k w u t e (by simpa using r)
  rintro ⟨k,run⟩
  cases e : drive tick back n s with
  | outside u =>
    cases r : drive tick back k s with
    | returned t => exact fixed n k s u t e r
    | _ => simp [r,observe] at run
  | _ => simp [e] at h
end RV2Lean
