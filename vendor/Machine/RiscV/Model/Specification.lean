import Logic.Model

/-!
An independent RV32IM machine model.

References used by the definitions below:
* RISC-V Unprivileged ISA, ratified 20191213, Volume I,
  https://github.com/riscv/riscv-isa-manual/releases/tag/20191213
* Current ratified RV32I instruction descriptions,
  https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html
* Current ratified M extension descriptions,
  https://docs.riscv.org/reference/isa/v20260120/unpriv/m-st-ext.html

The model intentionally has no dependency on `Machine.Wasm` or Core2.
-/
namespace Machine.RiscV

abbrev Word := Nat
abbrev Reg := Fin 32
def modulus : Nat := 2^32
def mask (x : Nat) : Nat := x % modulus
def sext (bits x : Nat) : Int :=
  let y := x % 2^bits
  if y < 2^(bits-1) then Int.ofNat y else Int.ofNat y - Int.ofNat (2^bits)
def unsigned (x : Int) : Nat := Int.toNat (x % Int.ofNat modulus)
def signed32 (x : Nat) : Int := sext 32 x

/- The official manual states that RV32I has 40 unique instructions. These
   lists are a review checklist for the constructors below, not a second
   execution semantics. -/
def rv32IMnemonics : List String :=
  ["LUI", "AUIPC", "JAL", "JALR", "BEQ", "BNE", "BLT", "BGE", "BLTU", "BGEU",
   "LB", "LH", "LW", "LBU", "LHU", "SB", "SH", "SW", "ADDI", "SLTI", "SLTIU",
   "XORI", "ORI", "ANDI", "SLLI", "SRLI", "SRAI", "ADD", "SUB", "SLL", "SLT",
   "SLTU", "XOR", "SRL", "SRA", "OR", "AND", "FENCE", "ECALL", "EBREAK",
   "MUL", "MULH", "MULHSU", "MULHU", "DIV", "DIVU", "REM", "REMU"]

theorem rv32ICount : (rv32IMnemonics.take 40).length = 40 := by decide
theorem rv32MCount : (rv32IMnemonics.drop 40).length = 8 := by decide

inductive Instr where
  -- RV32I, unprivileged ISA §2.4: upper-immediate and PC-relative arithmetic.
  | lui (rd : Reg) (imm : Nat) | auipc (rd : Reg) (imm : Nat)
  -- §2.4.1 and §2.5: direct and register-indirect jumps.
  | jal (rd : Reg) (imm : Int) | jalr (rd rs1 : Reg) (imm : Int)
  -- §2.5: conditional branches.
  | beq (rs1 rs2 : Reg) (imm : Int) | bne (rs1 rs2 : Reg) (imm : Int)
  | blt (rs1 rs2 : Reg) (imm : Int) | bge (rs1 rs2 : Reg) (imm : Int)
  | bltu (rs1 rs2 : Reg) (imm : Int) | bgeu (rs1 rs2 : Reg) (imm : Int)
  -- §2.6: loads and stores. The width is explicit to keep all RV32I forms visible.
  | lb (rd rs1 : Reg) (imm : Int) | lh (rd rs1 : Reg) (imm : Int)
  | lw (rd rs1 : Reg) (imm : Int) | lbu (rd rs1 : Reg) (imm : Int) | lhu (rd rs1 : Reg) (imm : Int)
  | sb (rs1 rs2 : Reg) (imm : Int) | sh (rs1 rs2 : Reg) (imm : Int) | sw (rs1 rs2 : Reg) (imm : Int)
  -- §2.4: immediate and register ALU operations.
  | addi (rd rs1 : Reg) (imm : Int) | slti (rd rs1 : Reg) (imm : Int)
  | sltiu (rd rs1 : Reg) (imm : Int) | xori (rd rs1 : Reg) (imm : Int)
  | ori (rd rs1 : Reg) (imm : Int) | andi (rd rs1 : Reg) (imm : Int)
  | slli (rd rs1 : Reg) (shamt : Nat) | srli (rd rs1 : Reg) (shamt : Nat)
  | srai (rd rs1 : Reg) (shamt : Nat)
  | add (rd rs1 rs2 : Reg) | sub (rd rs1 rs2 : Reg) | sll (rd rs1 rs2 : Reg)
  | slt (rd rs1 rs2 : Reg) | sltu (rd rs1 rs2 : Reg) | xor (rd rs1 rs2 : Reg)
  | srl (rd rs1 rs2 : Reg) | sra (rd rs1 rs2 : Reg) | or (rd rs1 rs2 : Reg) | and (rd rs1 rs2 : Reg)
  -- RV32I §2.7 and §2.8: ordering and environment instructions.
  | fence (fm pred succ : Nat) | ecall | ebreak
  -- RV32M, RISC-V ISA Volume I §7: multiply and divide/remainder operations.
  | mul (rd rs1 rs2 : Reg) | mulh (rd rs1 rs2 : Reg) | mulhsu (rd rs1 rs2 : Reg)
  | mulhu (rd rs1 rs2 : Reg) | div (rd rs1 rs2 : Reg) | divu (rd rs1 rs2 : Reg)
  | rem (rd rs1 rs2 : Reg) | remu (rd rs1 rs2 : Reg)
  deriving Repr, DecidableEq

inductive Event where
  | load (address width : Nat)
  | store (address width value : Nat)
  | fence (fm pred succ : Nat)
  deriving Repr, DecidableEq

structure State where
  pc : Nat
  regs : Reg → Word
  memory : List (Fin 256)
  events : List Event := []
  halted : Bool := false
  trap : Option Nat := none

def read (s : State) (r : Reg) : Word := if r = 0 then 0 else mask (s.regs r)
def write (s : State) (r : Reg) (v : Word) : State :=
  if r = 0 then s else {s with regs := fun x => if x = r then mask v else s.regs x}
def loadByte (s : State) (a : Nat) : Option Nat := (s.memory[a]?).map Fin.val
def storeByte (s : State) (a v : Nat) : Option State :=
  if h : a < s.memory.length then some {s with memory := s.memory.set a ⟨v % 256, by omega⟩} else none
def loadLE (s : State) (a n : Nat) : Option Nat :=
  if (List.range n).all (fun j => mask (a+j) < s.memory.length) then
    some ((List.range n).map (fun j => ((s.memory[mask (a+j)]?).getD ⟨0, by decide⟩).val * 256^j) |>.sum)
  else none
def storeLE (s : State) (a n v : Nat) : Option State :=
  if (List.range n).all (fun j => mask (a+j) < s.memory.length) then
    some {s with memory := (List.range n).foldl (fun m i => m.set (mask (a+i)) ⟨(v / 256^i) % 256, by omega⟩) s.memory}
  else none
def trapState (s : State) (code : Nat) : State := {s with trap := some code}
def next (s : State) := {s with pc := mask (s.pc + 4)}
def loadResult (s : State) (a n : Nat) (k : Nat → State) : Option State :=
  some (match loadLE s a n with
    | some v => let t := k v; {t with events := t.events ++ [.load a n]}
    | none => trapState s 1)
def storeResult (s : State) (a n v : Nat) : Option State :=
  some (match storeLE (next s) a n v with
    | some t => {t with events := t.events ++ [.store a n v]}
    | none => trapState s 1)
def branch (s : State) (d : Int) := {s with pc := unsigned (Int.ofNat s.pc + d)}
def branchOrTrap (s : State) (d : Int) :=
  let target := unsigned (Int.ofNat s.pc + d)
  if target % 4 = 0 then {s with pc := target} else trapState s 6
def addr (s : State) (r : Reg) (i : Int) := unsigned (signed32 (read s r) + i)

/- Decoded instruction semantics, RV32I v2.1 and M v2.0. Arithmetic wraps
   modulo 2^32 and x0 reads as zero. This low-level evaluator uses little-endian
   memory and permits misaligned data accesses. System.execMemory and the EEI
   policy implement configurable data endianness, alignment and permissions.
   FENCE advances the PC and emits an event; RVWMO order is enforced by
   WeakMemory.ProgramExecution. ECALL/EBREAK here use default terminal traps;
   Environment.decodedStep dispatches through the supplied EEI instead.
   https://docs.riscv.org/reference/isa/v20240411/unpriv/rv32.html
   https://docs.riscv.org/reference/isa/v20240411/unpriv/m-st-ext.html -/
def exec (i : Instr) (s : State) : Option State :=
  let w := fun r v => next (write s r v)
  match i with
  | .lui rd imm => some (w rd (imm * 4096))
  | .auipc rd imm => some (w rd (s.pc + imm * 4096))
  | .jal rd imm => let t := write s rd (s.pc+4); some (if (unsigned (Int.ofNat t.pc + imm)) % 4 = 0 then {t with pc := unsigned (Int.ofNat t.pc + imm)} else trapState s 6)
  | .jalr rd rs1 imm => let t := write s rd (s.pc+4); let target := addr s rs1 imm &&& 0xfffffffe; some (if target % 4 = 0 then {t with pc := target} else trapState s 6)
  | .beq a b d => some (if read s a = read s b then branchOrTrap s d else next s)
  | .bne a b d => some (if read s a ≠ read s b then branchOrTrap s d else next s)
  | .blt a b d => some (if signed32 (read s a) < signed32 (read s b) then branchOrTrap s d else next s)
  | .bge a b d => some (if signed32 (read s a) ≥ signed32 (read s b) then branchOrTrap s d else next s)
  | .bltu a b d => some (if read s a < read s b then branchOrTrap s d else next s)
  | .bgeu a b d => some (if read s a ≥ read s b then branchOrTrap s d else next s)
  | .lb rd r d => loadResult s (addr s r d) 1 (fun x => w rd (unsigned (sext 8 x)))
  | .lh rd r d => loadResult s (addr s r d) 2 (fun x => w rd (unsigned (sext 16 x)))
  | .lw rd r d => loadResult s (addr s r d) 4 (fun x => w rd x)
  | .lbu rd r d => loadResult s (addr s r d) 1 (w rd)
  | .lhu rd r d => loadResult s (addr s r d) 2 (w rd)
  | .sb r x d => storeResult s (addr s r d) 1 (read s x)
  | .sh r x d => storeResult s (addr s r d) 2 (read s x)
  | .sw r x d => storeResult s (addr s r d) 4 (read s x)
  | .addi rd r x => some (w rd (signed32 (read s r) + x |> unsigned))
  | .slti rd r x => some (w rd (if signed32 (read s r) < x then 1 else 0))
  | .sltiu rd r x => some (w rd (if read s r < unsigned x then 1 else 0))
  | .xori rd r x => some (w rd (read s r ^^^ unsigned x))
  | .ori rd r x => some (w rd (read s r ||| unsigned x))
  | .andi rd r x => some (w rd (read s r &&& unsigned x))
  | .slli rd r n => some (w rd (read s r * 2^n))
  | .srli rd r n => some (w rd (read s r / 2^n))
  | .srai rd r n => some (w rd (unsigned (signed32 (read s r) / 2^n)))
  | .add rd a b => some (w rd (read s a + read s b))
  | .sub rd a b => some (w rd (read s a + modulus - read s b))
  | .sll rd a b => some (w rd (read s a * 2^(read s b % 32)))
  | .slt rd a b => some (w rd (if signed32 (read s a) < signed32 (read s b) then 1 else 0))
  | .sltu rd a b => some (w rd (if read s a < read s b then 1 else 0))
  | .xor rd a b => some (w rd (read s a ^^^ read s b))
  | .srl rd a b => some (w rd (read s a / 2^(read s b % 32)))
  | .sra rd a b => some (w rd (unsigned (signed32 (read s a) / 2^(read s b % 32))))
  | .or rd a b => some (w rd (read s a ||| read s b))
  | .and rd a b => some (w rd (read s a &&& read s b))
  | .fence fm pred succ => let t := next s; some {t with events := t.events ++ [.fence fm pred succ]}
  | .ecall => some (trapState s 2)
  | .ebreak => some (trapState s 3)
  | .mul rd a b => some (w rd (read s a * read s b))
  | .mulh rd a b => some (w rd (unsigned ((signed32 (read s a) * signed32 (read s b)) / 2^32)))
  | .mulhsu rd a b => some (w rd (unsigned ((signed32 (read s a) * Int.ofNat (read s b)) / 2^32)))
  | .mulhu rd a b => some (w rd ((read s a * read s b) / 2^32))
  | .div rd a b => if read s b = 0 then some (w rd (modulus-1)) else some (w rd (unsigned (Int.tdiv (signed32 (read s a)) (signed32 (read s b)))))
  | .divu rd a b => some (w rd (if read s b = 0 then modulus-1 else read s a / read s b))
  | .rem rd a b => if read s b = 0 then some (w rd (read s a)) else some (w rd (unsigned (Int.tmod (signed32 (read s a)) (signed32 (read s b)))))
  | .remu rd a b => some (w rd (if read s b = 0 then read s a else read s a % read s b))

def Step (i : Instr) (s t : State) : Prop :=
  (¬ (s.halted || s.trap.isSome)) ∧ exec i s = some t
def model : Logic.Model Instr State where
  step := Step
  halted := fun _ s => s.halted || s.trap.isSome
  faulted := fun _ s => s.trap.isSome
  haltedTerminal := by intro i s h t hs; exact hs.1 h

end Machine.RiscV
