import RV2Lean.Ops

/-! RV32C integer encodings (Zca). Bit positions follow riscv/sail-riscv
model/extensions/C/zca_insts.sail at the revision in docs/upstream.lock.
Reject reserved encodings, floating point, traps and noncanonical hints. -/
open Machine.RiscV
namespace RV2Lean.C

def decode16 (w : Nat) : Option Instr :=
  let b := bits w
  let hi := b 12 1
  let rd := regOf (b 7 5)
  let rs := regOf (b 2 5)
  let a := regOf (8 + b 7 3)
  let d := regOf (8 + b 2 3)
  let sh := b 2 5
  let ci := sext 6 (hi * 32 + sh)
  let lw := b 5 1 * 64 + b 10 3 * 8 + b 6 1 * 4
  let cj := sext 12 (hi*2048 + b 8 1*1024 + b 9 2*256 + b 6 1*128 +
                      b 7 1*64 + b 2 1*32 + b 11 1*16 + b 3 3*2)
  let cb := sext 9 (hi*256 + b 5 2*64 + b 2 1*32 + b 10 2*8 + b 3 2*2)
  if w ≥ 65536 then none else
  match b 0 2, b 13 3 with
  | 0, 0 =>
    let n := b 7 4*64 + b 11 2*16 + b 5 1*8 + b 6 1*4
    if n = 0 then none else some (.addi d 2 (Int.ofNat n))
  | 0, 2 => some (.lw d a (Int.ofNat lw))
  | 0, 6 => some (.sw a d (Int.ofNat lw))
  | 1, 0 => if (rd = 0 ↔ ci = 0) then some (.addi rd rd ci) else none
  | 1, 1 => some (.jal 1 cj)
  | 1, 2 => if rd = 0 then none else some (.addi rd 0 ci)
  | 1, 3 =>
    if rd = 0 ∨ ci = 0 then none else
    if rd = 2 then
      some (.addi 2 2 (sext 10 (hi*512 + b 3 2*128 + b 5 1*64 + b 2 1*32 + b 6 1*16)))
    else some (.lui rd (unsigned ci % 1048576))
  | 1, 4 =>
    match b 10 2 with
    | 0 => if hi = 0 ∧ sh ≠ 0 then some (.srli a a sh) else none
    | 1 => if hi = 0 ∧ sh ≠ 0 then some (.srai a a sh) else none
    | 2 => some (.andi a a ci)
    | _ => if hi ≠ 0 then none else some (match b 5 2 with
      | 0 => .sub a a d
      | 1 => .xor a a d
      | 2 => .or a a d
      | _ => .and a a d)
  | 1, 5 => some (.jal 0 cj)
  | 1, 6 => some (.beq a 0 cb)
  | 1, 7 => some (.bne a 0 cb)
  | 2, 0 => if rd ≠ 0 ∧ hi = 0 ∧ sh ≠ 0 then some (.slli rd rd sh) else none
  | 2, 2 => if rd = 0 then none else
    some (.lw rd 2 (Int.ofNat (b 2 2*64 + hi*32 + b 4 3*4)))
  | 2, 4 =>
    if rd = 0 then none else
    if rs = 0 then some (.jalr (regOf hi) rd 0)
    else if hi = 0 then some (.add rd 0 rs) else some (.add rd rd rs)
  | 2, 6 => some (.sw 2 rs (Int.ofNat (b 7 2*64 + b 9 4*4)))
  | _, _ => none

/-- Bytes in file order. Width tags are checked against the low bits. -/
inductive Packet where
  | half (lo hi : Byte)
  | full (bytes : Cell)

def unpack : Packet → Option (Nat × Instr)
  | .half l h => (decode16 (l.val + 256*h.val)).map (2, ·)
  | .full bs => if bs.1.val % 4 = 3 then (decode (word bs)).map (4, ·) else none

structure Image where
  base : Nat
  entry : Nat
  text : List Packet

abbrev Plan := List (Nat × Action)

def fall (w : Nat) (s : State) : State := {s with pc := mask (s.pc+w)}

def data (w : Nat) (s : State) (result : Option State) : Option State :=
  if w = 4 then result else
  result.map fun t => if t.trap.isSome then t else {t with pc := mask (s.pc+w)}

def jumpTo (s : State) (w : Nat) (d : Reg) (pc : Nat) :=
  some (if pc % 2 = 0 then {write s d (s.pc+w) with pc := pc} else trapState s 6)

def choose (s : State) (w : Nat) (d : Int) (p : Prop) [Decidable p] :=
  some (if p then branch s d else fall w s)

/-- The integer semantics is shared. With C enabled, links use the actual
instruction length and halfword-aligned branch targets are legal. -/
def execute (w : Nat) (i : Instr) (s : State) : Option State :=
  match i with
  | .jal rd d => jumpTo s w rd (unsigned (Int.ofNat s.pc + d))
  | .jalr rd r d => jumpTo s w rd (addr s r d &&& 0xfffffffe)
  | .beq a b d => choose s w d (read s a = read s b)
  | .bne a b d => choose s w d (read s a ≠ read s b)
  | .blt a b d => choose s w d (signed32 (read s a) < signed32 (read s b))
  | .bge a b d => choose s w d (signed32 (read s a) ≥ signed32 (read s b))
  | .bltu a b d => choose s w d (read s a < read s b)
  | .bgeu a b d => choose s w d (read s a ≥ read s b)
  | _ => data w s (exec i s)

/-- This image model only fetches at instruction starts. A jump into the
second half of a full word is outside the supported control-flow graph. -/
def lookup : Plan → Nat → Option Action
  | [], _ => none
  | (w, a)::rest, offset =>
    if offset = 0 then some a else if offset < w then none else lookup rest (offset-w)

def dispatch (base : Nat) (p : Plan) (s : State) : Option State := do
  if base ≤ s.pc ∧ s.pc < modulus ∧ s.pc % 2 = 0 then
    let a ← lookup p (s.pc-base)
    a s
  else none

def compilePacket (p : Packet) : Option (Nat × Action) :=
  (unpack p).map fun (w,i) => (w, execute w i)

def machine (rom : Image) (s : State) : Option State := do
  let p ← rom.text.mapM compilePacket
  dispatch rom.base p s

def Valid (rom : Image) (p : Plan) := rom.text.mapM compilePacket = some p

theorem validate {rom : Image} {p : Plan} (ops : List (Nat × Instr))
    (hd : rom.text.mapM unpack = some ops)
    (hp : ops.map (fun (w,i) => (w, execute w i)) = p) : Valid rom p := by
  suffices h : ∀ l : List Packet, l.mapM compilePacket =
      (l.mapM unpack).map (List.map fun (w,i) => (w, execute w i)) by
    unfold Valid
    rw [h, hd, Option.map_some, hp]
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons, ih]
    unfold compilePacket
    cases unpack x <;> cases xs.mapM unpack <;> rfl

theorem specialize {rom : Image} {p : Plan} (h : Valid rom p) :
    machine rom = dispatch rom.base p := by
  funext s
  unfold Valid at h
  unfold machine
  rw [h]
  rfl

def Correct (rom : Image) (s : State) (v : Nat) :=
  ∃ n, observe (drive (machine rom) 0 n s) = some (v, frame s, s.memory, s.events)

theorem advance {b n : Nat} {p : Plan} {s : State} (pc : Nat) (t : State)
    (ha : (s.halted || s.trap.isSome) = false)
    (hp : s.pc = pc) (hne : pc ≠ 0)
    (he : (lookup p (pc-b)).bind (fun a => a s) = some t)
    (hi : b ≤ pc ∧ pc < modulus ∧ pc % 2 = 0) :
    drive (dispatch b p) 0 (n+1) s = drive (dispatch b p) 0 n t := by
  have h : dispatch b p s = some t := by
    unfold dispatch
    rw [hp, ite_eq_left hi]
    exact he
  rw [drive, ha, hp, h]
  simp [hne]

theorem taken (s : State) (pc : Nat) (d : Int) (dest : Nat)
    (hp : s.pc = pc) (ht : unsigned (Int.ofNat pc + d) = dest) :
    branch s d = {s with pc := dest} := by
  unfold branch
  rw [hp, ht]

theorem ret_zero (s : State) (w : Nat) (hr : read s 1 = 0) :
    jumpTo s w 0 (addr s 1 0 &&& 0xfffffffe) = some {s with pc := 0} := by
  unfold addr
  rw [hr]
  rfl

end RV2Lean.C
