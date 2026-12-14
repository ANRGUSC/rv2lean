import Maximum
import RV2Lean.Compressed

/-! Relate the actual Sail decoder (including compressed expansion) to the
    RV2Lean decoder. Individual code words are supplied as untrusted data. -/
open Sail LeanRV32D.Functions Machine.RiscV
namespace Bridge.Decoder
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 4000000

/-- Canonical Sail instruction for each local decoded operation. -/
def lower : Instr → instruction
  | .lui d n => .UTYPE (BitVec.ofNat 20 n,idx d,.LUI)
  | .auipc d n => .UTYPE (BitVec.ofNat 20 n,idx d,.AUIPC)
  | .jal d i => .JAL (BitVec.ofInt 21 i,idx d)
  | .jalr d a i => .JALR (BitVec.ofInt 12 i,idx a,idx d)
  | .beq a b i => .BTYPE (BitVec.ofInt 13 i,idx b,idx a,.BEQ)
  | .bne a b i => .BTYPE (BitVec.ofInt 13 i,idx b,idx a,.BNE)
  | .blt a b i => .BTYPE (BitVec.ofInt 13 i,idx b,idx a,.BLT)
  | .bge a b i => .BTYPE (BitVec.ofInt 13 i,idx b,idx a,.BGE)
  | .bltu a b i => .BTYPE (BitVec.ofInt 13 i,idx b,idx a,.BLTU)
  | .bgeu a b i => .BTYPE (BitVec.ofInt 13 i,idx b,idx a,.BGEU)
  | .lb d a i => .LOAD (BitVec.ofInt 12 i,idx a,idx d,false,1)
  | .lh d a i => .LOAD (BitVec.ofInt 12 i,idx a,idx d,false,2)
  | .lw d a i => .LOAD (BitVec.ofInt 12 i,idx a,idx d,false,4)
  | .lbu d a i => .LOAD (BitVec.ofInt 12 i,idx a,idx d,true,1)
  | .lhu d a i => .LOAD (BitVec.ofInt 12 i,idx a,idx d,true,2)
  | .sb a b i => .STORE (BitVec.ofInt 12 i,idx b,idx a,1)
  | .sh a b i => .STORE (BitVec.ofInt 12 i,idx b,idx a,2)
  | .sw a b i => .STORE (BitVec.ofInt 12 i,idx b,idx a,4)
  | .addi d a i => .ITYPE (BitVec.ofInt 12 i,idx a,idx d,.ADDI)
  | .slti d a i => .ITYPE (BitVec.ofInt 12 i,idx a,idx d,.SLTI)
  | .sltiu d a i => .ITYPE (BitVec.ofInt 12 i,idx a,idx d,.SLTIU)
  | .xori d a i => .ITYPE (BitVec.ofInt 12 i,idx a,idx d,.XORI)
  | .ori d a i => .ITYPE (BitVec.ofInt 12 i,idx a,idx d,.ORI)
  | .andi d a i => .ITYPE (BitVec.ofInt 12 i,idx a,idx d,.ANDI)
  | .slli d a n => .SHIFTIOP (BitVec.ofNat 6 n,idx a,idx d,.SLLI)
  | .srli d a n => .SHIFTIOP (BitVec.ofNat 6 n,idx a,idx d,.SRLI)
  | .srai d a n => .SHIFTIOP (BitVec.ofNat 6 n,idx a,idx d,.SRAI)
  | .add d a b => .RTYPE (idx b,idx a,idx d,.ADD)
  | .sub d a b => .RTYPE (idx b,idx a,idx d,.SUB)
  | .sll d a b => .RTYPE (idx b,idx a,idx d,.SLL)
  | .slt d a b => .RTYPE (idx b,idx a,idx d,.SLT)
  | .sltu d a b => .RTYPE (idx b,idx a,idx d,.SLTU)
  | .xor d a b => .RTYPE (idx b,idx a,idx d,.XOR)
  | .srl d a b => .RTYPE (idx b,idx a,idx d,.SRL)
  | .sra d a b => .RTYPE (idx b,idx a,idx d,.SRA)
  | .or d a b => .RTYPE (idx b,idx a,idx d,.OR)
  | .and d a b => .RTYPE (idx b,idx a,idx d,.AND)
  | .mul d a b => .MUL (idx b,idx a,idx d,⟨.Low,.Signed,.Signed⟩)
  | .mulh d a b => .MUL (idx b,idx a,idx d,⟨.High,.Signed,.Signed⟩)
  | .mulhu d a b => .MUL (idx b,idx a,idx d,⟨.High,.Unsigned,.Unsigned⟩)
  | .mulhsu d a b => .MUL (idx b,idx a,idx d,⟨.High,.Signed,.Unsigned⟩)
  | .div d a b => .DIV (idx b,idx a,idx d,false)
  | .divu d a b => .DIV (idx b,idx a,idx d,true)
  | .rem d a b => .REM (idx b,idx a,idx d,false)
  | .remu d a b => .REM (idx b,idx a,idx d,true)
  | .ecall => .ECALL ()
  | .ebreak => .EBREAK ()
  | .fence fm p q => .FENCE (BitVec.ofNat 4 fm,BitVec.ofNat 4 p,BitVec.ofNat 4 q,idx 0,idx 0)

structure Config (s : CPU) : Prop extends Configured s where
  isa : s.regs.get? .misa = some 0x40001104#32

theorem enabledM (s : CPU) (h : Config s) : currentlyEnabled .Ext_M s = .ok true s := by
  rw [currentlyEnabled]
  simp only [bind,EStateM.bind,Maximum.get _ _ _ h.isa,pure,EStateM.pure]
  rw [hartSupports]
  rfl

theorem enabledMul (s : CPU) (h : Config s) : currentlyEnabled .Ext_Zmmul s = .ok true s := by
  rw [currentlyEnabled]
  simp only [bind,EStateM.bind,enabledM s h,pure,EStateM.pure]
  rw [hartSupports]
  rfl

def WordOK (w : Nat) : Prop :=
  w < modulus ∧ (decode w).isSome = true ∧
  ∀ s, Config s → encdec_backwards (BitVec.ofNat 32 w) s =
    .ok (lower ((decode w).getD .ebreak)) s

def expandHalf (w : Nat) : SailM ExecutionResult := do
  let i ← encdec_compressed_backwards (BitVec.ofNat 16 w)
  execute i

def HalfOK (w : Nat) : Prop :=
  w < 65536 ∧ (RV2Lean.C.decode16 w).isSome = true ∧
  ∀ s, Config s → expandHalf w s =
    .ok (.ExecuteAs (lower ((RV2Lean.C.decode16 w).getD .ebreak))) s

theorem dispatch {w : Nat} (h : WordOK w) {s : CPU} (cfg : Config s) :
    retireWord w s = execute (lower ((decode w).getD .ebreak)) s := by
  simp only [retireWord, bind, EStateM.bind, h.2.2 s cfg]

end
end Bridge.Decoder
