import RV2Lean.Compressed
import RV2Lean.Memory

/-! An explicit board environment. The CPU is single-hart. Region permissions,
ROM return conventions and interrupt delivery are assumptions of this model. -/
namespace RV2Lean.C3
open Machine.RiscV

inductive Effect where
  | fifo (byte : Byte)
  | romTx (byte : Byte)
  | interrupt (vector : Nat)
  | resumeAt (pc : Nat)
  deriving DecidableEq, Repr

structure Board where
  cpu : State
  regions : List DataSegment
  writes : List (Nat × Byte) := []
  io : List Effect := []
  saved : Option State := none

def byteAt (b : Board) (p : Nat) : Option Byte :=
  (b.writes.lookup p).orElse fun _ => mappedByte b.regions p

def mapped (b : Board) (p n : Nat) (store : Bool) : Bool :=
  p % n == 0 && b.regions.any fun d =>
    d.region.base ≤ p && p+n ≤ d.region.base+d.region.size &&
    d.region.base+d.region.size ≤ modulus && (!store || d.region.writable)

def load (b : Board) (addr n : Nat) : Option Nat := do
  guard (mapped b addr n false)
  let bytes ← (List.range n).mapM (fun i => (byteAt b (addr+i)).map (fun x => x.val * 256^i))
  return bytes.sum

def tx (v : Nat) : Byte := ⟨v%256,by omega⟩

def store (b : Board) (p n v : Nat) : Option Board := do
  if p == 0x60000000 && n == 4 then
    return {b with io := b.io ++ [.fifo (tx v)]}
  guard (mapped b p n true)
  let changes := (List.range n).map fun i => (p+i,tx (v / 256^i))
  return {b with writes := changes ++ b.writes}

def readMem (b : Board) (width : Nat) (d a : Reg) (imm : Int) (n : Nat)
    (extend : Nat → Nat) : Option Board := do
  let p := addr b.cpu a imm
  let v ← load b p n
  let cpu := C.fall width (write b.cpu d (extend v))
  return {b with cpu := {cpu with events := cpu.events ++ [.load p n]}}

def writeMem (b : Board) (width : Nat) (a x : Reg) (imm : Int) (n : Nat) : Option Board := do
  let p := addr b.cpu a imm
  let v := read b.cpu x
  let t ← store b p n v
  let cpu := C.fall width t.cpu
  return {t with cpu := {cpu with events := cpu.events ++ [.store p n v]}}

def execute (b : Board) (width : Nat) (i : Instr) : Option Board :=
  match i with
  | .lb d a x => readMem b width d a x 1 (fun z => unsigned (sext 8 z))
  | .lbu d a x => readMem b width d a x 1 id
  | .lh d a x => readMem b width d a x 2 (fun z => unsigned (sext 16 z))
  | .lhu d a x => readMem b width d a x 2 id
  | .lw d a x => readMem b width d a x 4 id
  | .sw a d x => writeMem b width a d x 4
  | .sh a d x => writeMem b width a d x 2
  | .sb a d x => writeMem b width a d x 1
  | _ => (C.execute width i b.cpu).map fun cpu => {b with cpu := cpu}

def fetch : List C.Packet → Nat → Option (Nat × Instr)
  | [],_ => none
  | packet::rest,off => do
    let pair ← C.unpack packet
    if off = 0 then return pair
    guard (off ≥ pair.1)
    fetch rest (off-pair.1)

inductive Input where
  | run
  | uartResult (result : Nat)
  | irq (vector : Nat)
  | iret

/-- Only one ROM call and one FIFO register are modeled. Unknown effects,
    nested interrupts and absent or misaligned mappings fail explicitly. -/
def step (code : C.Image) (b : Board) (input : Input) : Option Board := do
  let pc := b.cpu.pc
  guard (!b.cpu.halted && b.cpu.trap.isNone)
  match input with
  | .run =>
    guard (code.base ≤ pc && pc < modulus && pc%2 == 0)
    let (width,i) ← fetch code.text (pc-code.base)
    execute b width i
  | .uartResult result =>
    guard (pc == 0x40000068)
    let cpu := write b.cpu 10 result
    return {b with cpu := {cpu with pc := read b.cpu 1 &&& 0xfffffffe},
                   io := b.io ++ [.romTx (tx (read b.cpu 10))]}
  | .irq vector =>
    guard (b.saved.isNone && vector%2 == 0 && vector ≥ code.base &&
      (fetch code.text (vector-code.base)).isSome)
    return {b with saved := some b.cpu, cpu := {b.cpu with pc := vector},
                   io := b.io ++ [.interrupt vector]}
  | .iret =>
    let old ← b.saved
    return {b with saved := none, cpu := {old with events := b.cpu.events},
                   io := b.io ++ [.resumeAt old.pc]}

def run (code : C.Image) (b : Board) (events : List Input) :=
  events.foldlM (step code) b

theorem write_protected (b : Board) (a n v : Nat)
    (outside : a ≠ 0x60000000) (denied : mapped b a n true = false) :
    store b a n v = none := by
  simp [store,outside,denied,guard]

theorem fifo_effect (b : Board) (v : Nat) :
    store b 0x60000000 4 v = some {b with io := b.io ++ [.fifo (tx v)]} := rfl

theorem interrupt_return (rom : C.Image) (b : Board) (v : Nat)
    (live : b.cpu.halted = false) (clean : b.cpu.trap = none) (noneYet : b.saved = none)
    (ok : v % 2 = 0) (base : rom.base ≤ v)
    (entry : (fetch rom.text (v-rom.base)).isSome = true) :
    run rom b [.irq v,.iret] =
      some {b with saved := none,io := (b.io ++ [.interrupt v]) ++ [.resumeAt b.cpu.pc]} := by
  simp [run,step,live,clean,noneYet,ok,base,entry,guard,Option.bind_eq_bind]
  rw [← live, ← clean]

end RV2Lean.C3
