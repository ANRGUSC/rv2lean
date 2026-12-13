import Machine.RiscV.Model.Specification

namespace Machine.RiscV

/-!
RV32I/RV32M decoding. The field positions and immediate layouts are those of
the RISC-V Unprivileged ISA, Volume I, §§2.2–2.3 and §§2.4–2.7:
https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html
The decoder accepts exactly one 32-bit instruction word and rejects unknown or
reserved opcode/funct combinations.
-/
def bits (w lo width : Nat) : Nat := (w / 2^lo) % 2^width
def regOf (n : Nat) : Reg := ⟨n % 32, by omega⟩
def signedImm (width raw : Nat) : Int := sext width raw
def iImm (w : Nat) : Int := signedImm 12 (bits w 20 12)
def sImm (w : Nat) : Int := signedImm 12 (bits w 7 5 + bits w 25 7 * 2^5)
def bImm (w : Nat) : Int := signedImm 13
  (bits w 31 1 * 2^12 + bits w 7 1 * 2^11 + bits w 25 6 * 2^5 + bits w 8 4 * 2)
def jImm (w : Nat) : Int := signedImm 21
  (bits w 31 1 * 2^20 + bits w 12 8 * 2^12 + bits w 20 1 * 2^11 + bits w 21 10 * 2)
def uImm (w : Nat) : Nat := bits w 12 20

def signedRaw (width : Nat) (x : Int) : Option Nat :=
  if -Int.ofNat (2^(width-1)) ≤ x ∧ x < Int.ofNat (2^(width-1)) then
    some (Int.toNat (x % Int.ofNat (2^width))) else none
def unsignedRaw (width : Nat) (x : Nat) : Option Nat :=
  if x < 2^width then some x else none
def encR (f7 f3 : Nat) (rd rs1 rs2 : Reg) : Nat :=
  f7 * 2^25 + rs2.val * 2^20 + rs1.val * 2^15 + f3 * 2^12 + rd.val * 2^7 + 0x33
def encI (f3 : Nat) (rd rs1 : Reg) (imm : Nat) : Nat :=
  imm * 2^20 + rs1.val * 2^15 + f3 * 2^12 + rd.val * 2^7 + 0x13
def encLoad (f3 : Nat) (rd rs1 : Reg) (imm : Nat) : Nat :=
  imm * 2^20 + rs1.val * 2^15 + f3 * 2^12 + rd.val * 2^7 + 3
def encS (f3 : Nat) (rs1 rs2 : Reg) (imm : Nat) : Nat :=
  (imm / 2^5) * 2^25 + rs2.val * 2^20 + rs1.val * 2^15 + f3 * 2^12 + (imm % 2^5) * 2^7 + 0x23
def encB (f3 : Nat) (rs1 rs2 : Reg) (imm : Nat) : Nat :=
  (imm / 2^12) * 2^31 + ((imm / 2^5) % 2^6) * 2^25 + rs2.val * 2^20 +
  rs1.val * 2^15 + f3 * 2^12 + ((imm / 2) % 2^4) * 2^8 + ((imm / 2^11) % 2) * 2^7 + 0x63
def encJ (rd : Reg) (imm : Nat) : Nat :=
  (imm / 2^20) * 2^31 + ((imm / 2^12) % 2^8) * 2^12 +
  ((imm / 2^11) % 2) * 2^20 + ((imm / 2) % 2^10) * 2^21 + rd.val * 2^7 + 0x6f

def encode (i : Instr) : Option Word :=
  match i with
  | .lui rd imm => (unsignedRaw 20 imm).map (fun x => x * 2^12 + rd.val * 2^7 + 0x37)
  | .auipc rd imm => (unsignedRaw 20 imm).map (fun x => x * 2^12 + rd.val * 2^7 + 0x17)
  | .jal rd imm => (signedRaw 21 imm).bind (fun x => if x % 2 = 0 then some (encJ rd x) else none)
  | .jalr rd rs1 imm => (signedRaw 12 imm).map (fun x => x * 2^20 + rs1.val * 2^15 + rd.val * 2^7 + 0x67)
  | .beq a b d => (signedRaw 13 d).bind (fun x => if x % 2 = 0 then some (encB 0 a b x) else none)
  | .bne a b d => (signedRaw 13 d).bind (fun x => if x % 2 = 0 then some (encB 1 a b x) else none)
  | .blt a b d => (signedRaw 13 d).bind (fun x => if x % 2 = 0 then some (encB 4 a b x) else none)
  | .bge a b d => (signedRaw 13 d).bind (fun x => if x % 2 = 0 then some (encB 5 a b x) else none)
  | .bltu a b d => (signedRaw 13 d).bind (fun x => if x % 2 = 0 then some (encB 6 a b x) else none)
  | .bgeu a b d => (signedRaw 13 d).bind (fun x => if x % 2 = 0 then some (encB 7 a b x) else none)
  | .lb rd r d => (signedRaw 12 d).map (encLoad 0 rd r)
  | .lh rd r d => (signedRaw 12 d).map (encLoad 1 rd r)
  | .lw rd r d => (signedRaw 12 d).map (encLoad 2 rd r)
  | .lbu rd r d => (signedRaw 12 d).map (encLoad 4 rd r)
  | .lhu rd r d => (signedRaw 12 d).map (encLoad 5 rd r)
  | .sb r x d => (signedRaw 12 d).map (encS 0 r x)
  | .sh r x d => (signedRaw 12 d).map (encS 1 r x)
  | .sw r x d => (signedRaw 12 d).map (encS 2 r x)
  | .addi rd r x => (signedRaw 12 x).map (encI 0 rd r)
  | .slti rd r x => (signedRaw 12 x).map (encI 2 rd r)
  | .sltiu rd r x => (signedRaw 12 x).map (encI 3 rd r)
  | .xori rd r x => (signedRaw 12 x).map (encI 4 rd r)
  | .ori rd r x => (signedRaw 12 x).map (encI 6 rd r)
  | .andi rd r x => (signedRaw 12 x).map (encI 7 rd r)
  | .slli rd r n => if n < 32 then some (n * 2^20 + r.val * 2^15 + rd.val * 2^7 + 0x13 + 2^12) else none
  | .srli rd r n => if n < 32 then some (n * 2^20 + r.val * 2^15 + rd.val * 2^7 + 0x13 + 5 * 2^12) else none
  | .srai rd r n => if n < 32 then some (0x20 * 2^25 + n * 2^20 + r.val * 2^15 + rd.val * 2^7 + 5 * 2^12 + 0x13) else none
  | .add rd a b => some (encR 0 0 rd a b) | .sub rd a b => some (encR 0x20 0 rd a b)
  | .sll rd a b => some (encR 0 1 rd a b) | .slt rd a b => some (encR 0 2 rd a b)
  | .sltu rd a b => some (encR 0 3 rd a b) | .xor rd a b => some (encR 0 4 rd a b)
  | .srl rd a b => some (encR 0 5 rd a b) | .sra rd a b => some (encR 0x20 5 rd a b)
  | .or rd a b => some (encR 0 6 rd a b) | .and rd a b => some (encR 0 7 rd a b)
  | .fence fm pred succ => if fm < 16 ∧ pred < 16 ∧ succ < 16 then some (fm * 2^28 + pred * 2^24 + succ * 2^20 + 0x0f) else none
  | .ecall => some 0x73 | .ebreak => some (2^20 + 0x73)
  | .mul rd a b => some (encR 1 0 rd a b) | .mulh rd a b => some (encR 1 1 rd a b)
  | .mulhsu rd a b => some (encR 1 2 rd a b) | .mulhu rd a b => some (encR 1 3 rd a b)
  | .div rd a b => some (encR 1 4 rd a b) | .divu rd a b => some (encR 1 5 rd a b)
  | .rem rd a b => some (encR 1 6 rd a b) | .remu rd a b => some (encR 1 7 rd a b)

def decode (w : Word) : Option Instr :=
  if _h : w < 2^32 then
    let opcode := bits w 0 7
    let rd := regOf (bits w 7 5)
    let rs1 := regOf (bits w 15 5)
    let rs2 := regOf (bits w 20 5)
    let f3 := bits w 12 3
    let f7 := bits w 25 7
    match opcode with
    | 0x37 => some (.lui rd (uImm w))
    | 0x17 => some (.auipc rd (uImm w))
    | 0x6f => some (.jal rd (jImm w))
    | 0x67 => if f3 = 0 then some (.jalr rd rs1 (iImm w)) else none
    | 0x63 => match f3 with
      | 0 => some (.beq rs1 rs2 (bImm w)) | 1 => some (.bne rs1 rs2 (bImm w))
      | 4 => some (.blt rs1 rs2 (bImm w)) | 5 => some (.bge rs1 rs2 (bImm w))
      | 6 => some (.bltu rs1 rs2 (bImm w)) | 7 => some (.bgeu rs1 rs2 (bImm w)) | _ => none
    | 0x03 => match f3 with
      | 0 => some (.lb rd rs1 (iImm w)) | 1 => some (.lh rd rs1 (iImm w))
      | 2 => some (.lw rd rs1 (iImm w)) | 4 => some (.lbu rd rs1 (iImm w))
      | 5 => some (.lhu rd rs1 (iImm w)) | _ => none
    | 0x23 => match f3 with
      | 0 => some (.sb rs1 rs2 (sImm w)) | 1 => some (.sh rs1 rs2 (sImm w))
      | 2 => some (.sw rs1 rs2 (sImm w)) | _ => none
    | 0x13 => match f3 with
      | 0 => some (.addi rd rs1 (iImm w)) | 2 => some (.slti rd rs1 (iImm w))
      | 3 => some (.sltiu rd rs1 (iImm w)) | 4 => some (.xori rd rs1 (iImm w))
      | 6 => some (.ori rd rs1 (iImm w)) | 7 => some (.andi rd rs1 (iImm w))
      | 1 => if f7 = 0 then some (.slli rd rs1 (bits w 20 5)) else none
      | 5 => if f7 = 0 then some (.srli rd rs1 (bits w 20 5))
             else if f7 = 0x20 then some (.srai rd rs1 (bits w 20 5)) else none
      | _ => none
    | 0x33 => if f7 = 0x01 then match f3 with
      | 0 => some (.mul rd rs1 rs2) | 1 => some (.mulh rd rs1 rs2)
      | 2 => some (.mulhsu rd rs1 rs2) | 3 => some (.mulhu rd rs1 rs2)
      | 4 => some (.div rd rs1 rs2) | 5 => some (.divu rd rs1 rs2)
      | 6 => some (.rem rd rs1 rs2) | 7 => some (.remu rd rs1 rs2) | _ => none
      else if f7 = 0 then match f3 with
      | 0 => some (.add rd rs1 rs2) | 1 => some (.sll rd rs1 rs2)
      | 2 => some (.slt rd rs1 rs2) | 3 => some (.sltu rd rs1 rs2)
      | 4 => some (.xor rd rs1 rs2) | 5 => some (.srl rd rs1 rs2)
      | 6 => some (.or rd rs1 rs2) | 7 => some (.and rd rs1 rs2) | _ => none
      else if f7 = 0x20 then match f3 with
      | 0 => some (.sub rd rs1 rs2) | 5 => some (.sra rd rs1 rs2) | _ => none
      else none
    | 0x0f => if f3 = 0 then some (.fence (bits w 28 4) (bits w 24 4) (bits w 20 4)) else none
    | 0x73 => if f3 = 0 ∧ rd.val = 0 ∧ rs1.val = 0 then
        if bits w 20 12 = 0 then some .ecall
        else if bits w 20 12 = 1 then some .ebreak else none
      else none
    | _ => none
  else none

def fetch (s : State) : Option Instr :=
  if h : s.pc % 4 = 0 ∧ s.pc + 4 ≤ s.memory.length then
    let w := ((s.memory[s.pc]?).getD ⟨0, by decide⟩).val +
      ((s.memory[s.pc+1]?).getD ⟨0, by decide⟩).val * 256 +
      ((s.memory[s.pc+2]?).getD ⟨0, by decide⟩).val * 65536 +
      ((s.memory[s.pc+3]?).getD ⟨0, by decide⟩).val * 16777216
    decode w
  else none

/- Instruction fetch and decode faults are reported by the instruction that
   cannot be fetched or decoded. The numeric causes are model-local trap tags.
   The architectural distinction follows RV32I §1.1.2 and §2.3. -/
def StepWord (s t : State) : Prop :=
  if s.halted || s.trap.isSome then False
  else if s.pc % 4 ≠ 0 || s.pc + 4 > s.memory.length then
    t = trapState s (if s.pc % 4 ≠ 0 then 6 else 4)
  else match fetch s with
    | some i => Step i s t
    | none => t = trapState s 5

def wordModel : Logic.Model PUnit State where
  step := fun _ => StepWord
  halted := fun _ s => s.halted || s.trap.isSome
  faulted := fun _ s => s.trap.isSome
  haltedTerminal := by
    intro _ s h t hs
    simp_all [StepWord]

end Machine.RiscV
