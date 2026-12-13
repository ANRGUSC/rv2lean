import Machine.RiscV.Decode.Decode

/-! Single-hart RV32IM with an immutable instruction image and separate,
bounded, little-endian data RAM. A cell lists the four bytes in file order. -/
open Machine.RiscV

namespace RV2Lean
abbrev Byte := Fin 256
abbrev Cell := Byte × Byte × Byte × Byte
abbrev Action := State → Option State
abbrev Plan := List Action

structure Image where
  base : Nat
  entry : Nat
  text : List Cell

def word (c : Cell) : Nat :=
  c.1.val + 256*c.2.1.val + 65536*c.2.2.1.val + 16777216*c.2.2.2.val

def index (base pc : Nat) : Option Nat :=
  if base ≤ pc ∧ pc < modulus ∧ pc % 4 = 0 then some ((pc - base) / 4) else none

/-- The reference transition fetches bytes and invokes the upstream decoder. -/
def machine (rom : Image) (s : State) : Option State := do
  let i ← index rom.base s.pc
  let bytes ← rom.text[i]?
  let op ← decode (word bytes)
  exec op s

/-- The lifted code takes no instruction bytes or decoded instructions. -/
def dispatch (base : Nat) (p : Plan) (s : State) : Option State := do
  let i ← index base s.pc
  let action ← p[i]?
  action s

def expand (c : Cell) : Option Action := (decode (word c)).map exec

/-- Every cell must decode, even if it appears unreachable. -/
def Valid (rom : Image) (p : Plan) := rom.text.map expand = p.map some

theorem specialize {rom : Image} {p : Plan} (h : Valid rom p) :
    machine rom = dispatch rom.base p := by
  funext s
  unfold Valid at h
  simp only [machine, dispatch, bind, Option.bind]
  cases index rom.base s.pc with
  | none => rfl
  | some i =>
    have hi := congrArg (fun l => l[i]?) h
    simp only [List.getElem?_map] at hi
    cases hc : rom.text[i]? with
    | none =>
      cases hp : p[i]? <;> simp_all
    | some c =>
      cases hp : p[i]? with
      | none => simp [hc, hp] at hi
      | some a =>
        cases hd : decode (word c) with
        | none => simp [hc, hp, expand, hd] at hi
        | some op =>
          simp [hc, hp, expand, hd] at hi
          subst a
          simp [hc, hp, hd]

inductive Outcome where
  | returned (s : State)
  | exhausted (s : State)
  | fault (s : State)
  | outside (s : State)

/-- Stop before fetching at the caller's continuation PC. A trap always wins. -/
def drive (tick : Action) (stop : Nat) : Nat → State → Outcome
  | 0, s =>
    if s.halted || s.trap.isSome then .fault s
    else if s.pc = stop then .returned s else .exhausted s
  | n+1, s =>
    if s.halted || s.trap.isSome then .fault s
    else if s.pc = stop then .returned s
    else match tick s with
      | none => .outside s
      | some t => drive tick stop n t

/-- Finite execution, independent of the executable driver and without fuel. -/
inductive Returns (rom : Image) (stop : Nat) : State → State → Prop
  | here (s) : (s.halted || s.trap.isSome) = false → s.pc = stop → Returns rom stop s s
  | step {s t u} : (s.halted || s.trap.isSome) = false → s.pc ≠ stop →
      machine rom s = some t → Returns rom stop t u → Returns rom stop s u

theorem returns_of_drive {rom : Image} {stop n : Nat} {s u : State}
    (h : drive (machine rom) stop n s = .returned u) : Returns rom stop s u := by
  induction n generalizing s with
  | zero =>
    simp only [drive] at h
    split at h
    · contradiction
    next ha =>
      split at h
      next he => cases h; exact .here _ (by simpa using ha) he
      · contradiction
  | succ n ih =>
    simp only [drive] at h
    split at h
    · contradiction
    next ha =>
      split at h
      next he => cases h; exact .here _ (by simpa using ha) he
      next he =>
        split at h
        · contradiction
        next ht => exact .step (by simpa using ha) he ht (ih h)

def enter (pc x y z : Nat) (s : State) : State :=
  { s with
    pc := pc
    halted := false
    trap := none
    regs := fun r => if r = 1 then 0 else if r = 10 then x else
                     if r = 11 then y else if r = 12 then z else s.regs r }

/-- Observe a0 and a frame including sp, gp, tp, s0–s11, memory and event trace. -/
def frame (s : State) :=
  ([2,3,4,8,9,18,19,20,21,22,23,24,25,26,27] : List Reg).map (read s)

def observe : Outcome → Option (Nat × List Nat × List Byte × List Event)
  | .returned s => some (read s 10, frame s, s.memory, s.events)
  | _ => none

def Correct (rom : Image) (s : State) (v : Nat) : Prop :=
  ∃ t, Returns rom 0 s t ∧ read t 10 = v ∧ frame t = frame s ∧
       t.memory = s.memory ∧ t.events = s.events

theorem spec_of_observe {rom : Image} {n : Nat} {s : State} {v : Nat}
    (h : observe (drive (machine rom) 0 n s) = some (v, frame s, s.memory, s.events)) :
    Correct rom s v := by
  cases he : drive (machine rom) 0 n s with
  | returned t =>
    simp only [he, observe, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨t, returns_of_drive he, h⟩
  | _ => simp [he, observe] at h

end RV2Lean

namespace RV2Lean

theorem validate {rom : Image} {p : Plan} (ops : List Instr)
    (hd : rom.text.map (fun c => decode (word c)) = ops.map some)
    (hp : ops.map exec = p) : Valid rom p := by
  have h := congrArg (List.map (Option.map exec)) hd
  subst p
  unfold Valid expand
  simpa only [List.map_map, Function.comp_def, Option.map_some] using h

end RV2Lean

namespace RV2Lean
/-- Single instruction proof rule with the PC and table index explicit. -/
theorem advance {b n : Nat} {p : Plan} {s : State}
    (pc i : Nat) (t : State)
    (ha : (s.halted || s.trap.isSome) = false)
    (hp : s.pc = pc) (hne : pc ≠ 0)
    (hi : index b pc = some i)
    (he : (p[i]?).bind (fun a => a s) = some t) :
    drive (dispatch b p) 0 (n+1) s = drive (dispatch b p) 0 n t := by
  have h : dispatch b p s = some t := by
    unfold dispatch
    rw [hp, hi]
    exact he
  rw [drive, ha, hp, h]
  simp [hne]
end RV2Lean
