import RV2Lean.Compressed

/-! Symbolic runs of exact RV32IMC bytes.

`tick` fetches bytes at the PC, decodes them with the repo's two decoders and runs the
shared integer semantics. A symbolic state (`Sym`) holds one `Nat` term per register and,
for each memory object, the bytes written so far. `Goal E P σ` says: under the path
condition `P`, every machine state described by `σ` runs to the caller and ends in `E.Q`.
Each lemma below moves a `Goal` over one instruction. A tactic applies them, the kernel
checks the result, and nothing about the tactic is trusted. -/
open Machine.RiscV
namespace RV2Lean.Contract

/-! ## Code -/

/-- Bytes in one little-endian number, so the kernel can read them with its own arithmetic. -/
structure Seg where
  base : Nat
  size : Nat
  bits : Nat
  deriving Inhabited

def Seg.byte (g : Seg) (j : Nat) : Nat := g.bits >>> (8 * j) % 256

def half (g : Seg) (pc : Nat) : Option Nat :=
  cond (Nat.ble g.base pc && Nat.ble (pc + 2) (g.base + g.size))
    (some (g.bits >>> (8 * (pc - g.base)) % 65536)) none

/-- Two bytes, or four if the low bits say so. -/
def fetch (g : Seg) (pc : Nat) : Option (Nat × Instr) :=
  if pc % 2 = 0 ∧ pc < modulus then
    match half g pc with
    | none => none
    | some lo =>
      if lo % 4 = 3 then
        match half g (pc + 2) with
        | none => none
        | some hi => (decode (lo + 65536 * hi)).map (4, ·)
      else (C.decode16 lo).map (2, ·)
  else none

def tick (g : Seg) (s : State) : Option State :=
  match fetch g s.pc with
  | none => none
  | some (w, i) => C.execute w i s

/-- A finite run that ends at the first arrival at `stop`. No fuel, no trap on the way. -/
inductive Run (tick : State → Option State) (stop : Nat) : State → State → Prop
  | here (s) : (s.halted || s.trap.isSome) = false → s.pc = stop → Run tick stop s s
  | step {s t u} : (s.halted || s.trap.isSome) = false → s.pc ≠ stop →
      tick s = some t → Run tick stop t u → Run tick stop s u

/-! ## Word arithmetic on numbers below 2^32 -/
namespace V
def add (a b : Nat) := (a + b) % 4294967296
def sub (a b : Nat) := (4294967296 + a - b) % 4294967296
def and (a b : Nat) := a &&& b
def or (a b : Nat) := a ||| b
def xor (a b : Nat) := a ^^^ b
def shl (a b : Nat) := a * 2 ^ (b % 32) % 4294967296
def shr (a b : Nat) := a / 2 ^ (b % 32)
def sra (a b : Nat) :=
  if a < 2147483648 then a / 2 ^ (b % 32) else 4294967295 - (4294967295 - a) / 2 ^ (b % 32)
def ltu (a b : Nat) : Prop := a < b
def lts (a b : Nat) : Prop := (a + 2147483648) % 4294967296 < (b + 2147483648) % 4294967296
instance (a b : Nat) : Decidable (ltu a b) := by unfold ltu; infer_instance
instance (a b : Nat) : Decidable (lts a b) := by unfold lts; infer_instance
def sltu (a b : Nat) := if ltu a b then 1 else 0
def slt (a b : Nat) := if lts a b then 1 else 0
def int (a : Nat) : Int := if a < 2147483648 then (a : Int) else (a : Int) - 4294967296
def nat (x : Int) : Nat := (x % 4294967296).toNat
def slti (a : Nat) (x : Int) := if int a < x then 1 else 0
def mul (a b : Nat) := a * b % 4294967296
def mulhu (a b : Nat) := a * b / 4294967296
def mulh (a b : Nat) := nat (int a * int b / 4294967296)
def mulhsu (a b : Nat) := nat (int a * (b : Int) / 4294967296)
def div (a b : Nat) := if b = 0 then 4294967295 else nat (Int.tdiv (int a) (int b))
def divu (a b : Nat) := if b = 0 then 4294967295 else a / b
def rem (a b : Nat) := if b = 0 then a else nat (Int.tmod (int a) (int b))
def remu (a b : Nat) := if b = 0 then a else a % b
/-- Four bytes, low byte first. Only the low eight bits of each argument count. -/
def cat (a b c d : Nat) := a % 256 + 256 * (b % 256) + 65536 * (c % 256) + 16777216 * (d % 256)
/-- Byte `k` of a word. -/
def byte (x k : Nat) := x / 256 ^ k % 256
def sx8 (x : Nat) := if x < 128 then x else x + 4294967040
def sx16 (x : Nat) := if x < 32768 then x else x + 4294901760

theorem int_eq {a : Nat} (h : a < 4294967296) : signed32 a = int a := by
  unfold signed32 sext int
  rw [show (2:Nat)^32 = 4294967296 by decide, show (2:Nat)^(32-1) = 2147483648 by decide,
    Nat.mod_eq_of_lt h]
  rfl

theorem nat_eq (x : Int) : unsigned x = nat x := by
  unfold unsigned nat
  rw [show Int.ofNat modulus = 4294967296 by simp [modulus]]

theorem add_eq {a : Nat} (d : Int) (h : a < 4294967296) :
    unsigned (signed32 a + d) = add a (unsigned d) := by
  rw [int_eq h]
  unfold unsigned add int modulus
  simp only [Int.ofNat_eq_natCast]
  split <;> omega

theorem lts_eq {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) :
    (signed32 a < signed32 b) = lts a b := by
  rw [int_eq ha, int_eq hb]
  unfold int lts
  apply propext
  split <;> split <;> omega

theorem sra_eq {a : Nat} (n : Nat) (h : a < 4294967296) :
    unsigned (signed32 a / 2 ^ n) = (if a < 2147483648 then a / 2 ^ n
      else 4294967295 - (4294967295 - a) / 2 ^ n) := by
  rw [int_eq h]
  unfold int unsigned modulus
  have hp : (0:Int) < 2 ^ n := by exact_mod_cast Nat.two_pow_pos n
  split
  · have : ((a : Int) / 2 ^ n) = ((a / 2 ^ n : Nat) : Int) := by push_cast; rfl
    rw [this]
    have le := Nat.div_le_self a (2 ^ n)
    generalize a / 2 ^ n = q at le ⊢
    simp only [Int.ofNat_eq_natCast]
    omega
  · have e : ((a : Int) - 4294967296) = -(((4294967295 - a : Nat) : Int) + 1) := by omega
    have q : ((a : Int) - 4294967296) / 2 ^ n = -(((4294967295 - a) / 2 ^ n : Nat) : Int) - 1 := by
      rw [e]
      generalize 4294967295 - a = m
      have d := Int.emod_add_mul_ediv (m : Int) (2 ^ n)
      have r0 := Int.emod_nonneg (m : Int) (Int.ne_of_gt hp)
      have r1 := Int.emod_lt_of_pos (m : Int) hp
      have c : ((m / 2 ^ n : Nat) : Int) = (m : Int) / 2 ^ n := by push_cast; rfl
      rw [c]
      refine (Int.ediv_emod_unique hp (r := 2 ^ n - 1 - (m : Int) % 2 ^ n) (q := -((m : Int) / 2 ^ n) - 1)).mpr ⟨?_, ?_, ?_⟩ |>.1
      · rw [Int.mul_sub, Int.mul_neg]; omega
      · omega
      · omega
    rw [q]
    have le := Nat.div_le_self (4294967295 - a) (2 ^ n)
    generalize (4294967295 - a) / 2 ^ n = q at le ⊢
    simp only [Int.ofNat_eq_natCast]
    omega
end V

/-! ## Instructions as functions of register values -/

/-- Destination and value of an instruction that only writes a register. -/
def alu (g : Nat → Nat) (pc : Nat) : Instr → Option (Nat × Nat)
  | .lui rd n => some (rd.val, n * 4096 % 4294967296)
  | .auipc rd n => some (rd.val, (pc + n * 4096) % 4294967296)
  | .addi rd a x => some (rd.val, V.add (g a.val) (unsigned x))
  | .slti rd a x => some (rd.val, V.slti (g a.val) x)
  | .sltiu rd a x => some (rd.val, V.sltu (g a.val) (unsigned x))
  | .xori rd a x => some (rd.val, V.xor (g a.val) (unsigned x))
  | .ori rd a x => some (rd.val, V.or (g a.val) (unsigned x))
  | .andi rd a x => some (rd.val, V.and (g a.val) (unsigned x))
  | .slli rd a n => cond (Nat.ble 32 n) none (some (rd.val, V.shl (g a.val) n))
  | .srli rd a n => cond (Nat.ble 32 n) none (some (rd.val, V.shr (g a.val) n))
  | .srai rd a n => cond (Nat.ble 32 n) none (some (rd.val, V.sra (g a.val) n))
  | .add rd a b => some (rd.val, V.add (g a.val) (g b.val))
  | .sub rd a b => some (rd.val, V.sub (g a.val) (g b.val))
  | .sll rd a b => some (rd.val, V.shl (g a.val) (g b.val))
  | .slt rd a b => some (rd.val, V.slt (g a.val) (g b.val))
  | .sltu rd a b => some (rd.val, V.sltu (g a.val) (g b.val))
  | .xor rd a b => some (rd.val, V.xor (g a.val) (g b.val))
  | .srl rd a b => some (rd.val, V.shr (g a.val) (g b.val))
  | .sra rd a b => some (rd.val, V.sra (g a.val) (g b.val))
  | .or rd a b => some (rd.val, V.or (g a.val) (g b.val))
  | .and rd a b => some (rd.val, V.and (g a.val) (g b.val))
  | .mul rd a b => some (rd.val, V.mul (g a.val) (g b.val))
  | .mulh rd a b => some (rd.val, V.mulh (g a.val) (g b.val))
  | .mulhsu rd a b => some (rd.val, V.mulhsu (g a.val) (g b.val))
  | .mulhu rd a b => some (rd.val, V.mulhu (g a.val) (g b.val))
  | .div rd a b => some (rd.val, V.div (g a.val) (g b.val))
  | .divu rd a b => some (rd.val, V.divu (g a.val) (g b.val))
  | .rem rd a b => some (rd.val, V.rem (g a.val) (g b.val))
  | .remu rd a b => some (rd.val, V.remu (g a.val) (g b.val))
  | _ => none

/-- Condition and offset of a conditional branch. -/
def branch? (g : Nat → Nat) : Instr → Option (Prop × Nat)
  | .beq a b d => some (g a.val = g b.val, unsigned d)
  | .bne a b d => some (g a.val ≠ g b.val, unsigned d)
  | .blt a b d => some (V.lts (g a.val) (g b.val), unsigned d)
  | .bge a b d => some (¬ V.lts (g a.val) (g b.val), unsigned d)
  | .bltu a b d => some (V.ltu (g a.val) (g b.val), unsigned d)
  | .bgeu a b d => some (¬ V.ltu (g a.val) (g b.val), unsigned d)
  | _ => none

/-- Destination, address, width and extension of a load. -/
def load? (g : Nat → Nat) : Instr → Option (Nat × Nat × Nat × (Nat → Nat))
  | .lb rd a d => some (rd.val, V.add (g a.val) (unsigned d), 1, V.sx8)
  | .lh rd a d => some (rd.val, V.add (g a.val) (unsigned d), 2, V.sx16)
  | .lw rd a d => some (rd.val, V.add (g a.val) (unsigned d), 4, fun x => x)
  | .lbu rd a d => some (rd.val, V.add (g a.val) (unsigned d), 1, fun x => x)
  | .lhu rd a d => some (rd.val, V.add (g a.val) (unsigned d), 2, fun x => x)
  | _ => none

/-- Address, width and value of a store. -/
def store? (g : Nat → Nat) : Instr → Option (Nat × Nat × Nat)
  | .sb a x d => some (V.add (g a.val) (unsigned d), 1, g x.val)
  | .sh a x d => some (V.add (g a.val) (unsigned d), 2, g x.val)
  | .sw a x d => some (V.add (g a.val) (unsigned d), 4, g x.val)
  | _ => none

theorem read_lt (s : State) (r : Reg) : Machine.RiscV.read s r < 4294967296 := by
  unfold Machine.RiscV.read mask modulus
  split
  · decide
  · exact Nat.mod_lt _ (by decide)

theorem unsigned_lt (x : Int) : unsigned x < 4294967296 := by
  unfold unsigned modulus; simp only [Int.ofNat_eq_natCast]; omega

theorem write_mod (s : State) (d : Reg) (v : Nat) : write s d (v % 4294967296) = write s d v := by
  have : mask (v % 4294967296) = mask v := by unfold mask modulus; omega
  unfold write; simp only [this]

def jumped (s : State) (d : Reg) (v pc : Nat) : State := {write s d v with pc := pc}

@[simp] theorem write_pc (s : State) (d : Reg) (v : Nat) : (write s d v).pc = s.pc := by
  unfold write; split <;> rfl
@[simp] theorem write_trap (s : State) (d : Reg) (v : Nat) : (write s d v).trap = s.trap := by
  unfold write; split <;> rfl
@[simp] theorem write_halted (s : State) (d : Reg) (v : Nat) : (write s d v).halted = s.halted := by
  unfold write; split <;> rfl
@[simp] theorem write_memory (s : State) (d : Reg) (v : Nat) : (write s d v).memory = s.memory := by
  unfold write; split <;> rfl

theorem data_write {s : State} (ht : s.trap = none) (w : Nat) (hw : w = 2 ∨ w = 4) (d : Reg) (v : Nat) :
    C.data w s (some (next (write s d v))) = some (jumped s d v (V.add s.pc w)) := by
  have e : mask (s.pc + w) = V.add s.pc w := rfl
  rcases hw with rfl | rfl <;> simp [C.data, next, jumped, ht, e]

theorem alu_sound {s : State} {i : Instr} {w rd v : Nat} (ht : s.trap = none)
    (hw : w = 2 ∨ w = 4)
    (h : alu (fun r => read s (regOf r)) s.pc i = some (rd, v)) :
    rd < 32 ∧ C.execute w i s = some (jumped s (regOf rd) v (V.add s.pc w)) := by
  have rr (a : Reg) : regOf a.val = a := by unfold regOf; ext; exact Nat.mod_eq_of_lt a.isLt
  have L := read_lt s
  have fin (d : Reg) (x y : Nat) (e : write s d x = write s d y) :
      C.data w s (some (next (write s d x))) = some (jumped s d y (V.add s.pc w)) := by
    rw [e]; exact data_write ht w hw d y
  have same (d : Reg) (x y : Nat) (e : x = y) : write s d x = write s d y := by rw [e]
  cases i <;> simp only [alu, rr, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  case slli d a n =>
    by_cases hn : 32 ≤ n
    · rw [Nat.ble_eq_true_of_le hn] at h; cases h
    rw [Bool.eq_false_iff.mpr (fun c => hn (Nat.le_of_ble_eq_true c))] at h
    simp only [Bool.cond_false, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Fin.isLt _, ?_⟩
    rw [rr]
    refine fin _ _ _ ?_
    unfold V.shl; rw [Nat.mod_eq_of_lt (by omega : n < 32), write_mod]
  case srli d a n =>
    by_cases hn : 32 ≤ n
    · rw [Nat.ble_eq_true_of_le hn] at h; cases h
    rw [Bool.eq_false_iff.mpr (fun c => hn (Nat.le_of_ble_eq_true c))] at h
    simp only [Bool.cond_false, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Fin.isLt _, ?_⟩
    rw [rr]
    refine fin _ _ _ ?_
    unfold V.shr; rw [Nat.mod_eq_of_lt (by omega : n < 32)]
  case srai d a n =>
    by_cases hn : 32 ≤ n
    · rw [Nat.ble_eq_true_of_le hn] at h; cases h
    rw [Bool.eq_false_iff.mpr (fun c => hn (Nat.le_of_ble_eq_true c))] at h
    simp only [Bool.cond_false, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Fin.isLt _, ?_⟩
    rw [rr]
    refine fin _ _ _ ?_
    unfold V.sra; rw [Nat.mod_eq_of_lt (by omega : n < 32), V.sra_eq _ (L _)]
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Fin.isLt _, ?_⟩
    rw [rr]
  case lui => exact fin _ _ _ (write_mod _ _ _).symm
  case auipc => exact fin _ _ _ (write_mod _ _ _).symm
  case addi => exact fin _ _ _ (same _ _ _ (V.add_eq _ (L _)))
  case slti => exact fin _ _ _ (same _ _ _ (by unfold V.slti; rw [V.int_eq (L _)]))
  case sltiu => exact fin _ _ _ (same _ _ _ (by unfold V.sltu V.ltu; rfl))
  case xori => exact fin _ _ _ (same _ _ _ (by unfold V.xor; rfl))
  case ori => exact fin _ _ _ (same _ _ _ (by unfold V.or; rfl))
  case andi => exact fin _ _ _ (same _ _ _ (by unfold V.and; rfl))
  case add => exact fin _ _ _ (write_mod _ _ _).symm
  case sub => exact fin _ _ _ (by unfold V.sub modulus; rw [write_mod, Nat.add_comm])
  case sll => exact fin _ _ _ (by unfold V.shl; rw [write_mod])
  case slt => exact fin _ _ _ (same _ _ _ (by unfold V.slt; simp only [V.lts_eq (L _) (L _)]))
  case sltu => exact fin _ _ _ (same _ _ _ (by unfold V.sltu V.ltu; rfl))
  case xor => exact fin _ _ _ (same _ _ _ (by unfold V.xor; rfl))
  case srl => exact fin _ _ _ (same _ _ _ (by unfold V.shr; rfl))
  case sra => exact fin _ _ _ (same _ _ _ (by unfold V.sra; rw [V.sra_eq _ (L _)]))
  case or => exact fin _ _ _ (same _ _ _ (by unfold V.or; rfl))
  case and => exact fin _ _ _ (same _ _ _ (by unfold V.and; rfl))
  case mul => exact fin _ _ _ (write_mod _ _ _).symm
  case mulh =>
    exact fin _ _ _ (same _ _ _ (by unfold V.mulh; rw [V.int_eq (L _), V.int_eq (L _), V.nat_eq]; rfl))
  case mulhsu =>
    exact fin _ _ _ (same _ _ _ (by unfold V.mulhsu; rw [V.int_eq (L _), V.nat_eq]; rfl))
  case mulhu => exact fin _ _ _ (same _ _ _ (by unfold V.mulhu; rfl))
  case div =>
    unfold C.execute exec
    dsimp only
    unfold V.div
    split
    · exact fin _ _ _ rfl
    · exact fin _ _ _ (same _ _ _ (by rw [V.int_eq (L _), V.int_eq (L _), V.nat_eq]))
  case divu => exact fin _ _ _ (same _ _ _ (by unfold V.divu modulus; rfl))
  case rem =>
    unfold C.execute exec
    dsimp only
    unfold V.rem
    split
    · exact fin _ _ _ rfl
    · exact fin _ _ _ (same _ _ _ (by rw [V.int_eq (L _), V.int_eq (L _), V.nat_eq]))
  case remu => exact fin _ _ _ (same _ _ _ (by unfold V.remu; rfl))

/-! ## Symbolic states -/

/-- A sparse map from numbers. Key 0 sits at the root, odd keys go left. -/
inductive Tr where
  | nil
  | node (l : Tr) (v : Option Nat) (r : Tr)

noncomputable def Tr.get (t : Tr) : Nat → Option Nat :=
  Tr.rec (fun _ => none) (fun _ v _ il ir k =>
    cond (Nat.beq k 0) v (cond (Nat.beq (k % 2) 1) (il (k / 2)) (ir (k / 2 - 1)))) t

noncomputable def Tr.left (t : Tr) : Tr := Tr.rec .nil (fun l _ _ _ _ => l) t
noncomputable def Tr.right (t : Tr) : Tr := Tr.rec .nil (fun _ _ r _ _ => r) t
noncomputable def Tr.top (t : Tr) : Option Nat := Tr.rec none (fun _ v _ _ _ => v) t

/-- The first argument bounds the depth. Twenty levels hold every key below a million. -/
noncomputable def Tr.put (n : Nat) : Tr → Nat → Nat → Tr :=
  Nat.rec (fun t _ _ => t) (fun _ ih t k x =>
    cond (Nat.beq k 0) (.node t.left (some x) t.right)
      (cond (Nat.beq (k % 2) 1) (.node (ih t.left (k / 2) x) t.top t.right)
        (.node t.left t.top (ih t.right (k / 2 - 1) x)))) n

theorem Tr.get_node (l v r k) : (Tr.node l v r).get k =
    cond (Nat.beq k 0) v (cond (Nat.beq (k % 2) 1) (l.get (k / 2)) (r.get (k / 2 - 1))) := rfl

theorem Tr.get_eta (t : Tr) (k : Nat) : t.get k =
    cond (Nat.beq k 0) t.top (cond (Nat.beq (k % 2) 1) (t.left.get (k / 2)) (t.right.get (k / 2 - 1))) := by
  cases t with
  | nil => change none = _; cases Nat.beq k 0 <;> cases Nat.beq (k % 2) 1 <;> rfl
  | node => rfl

theorem Tr.put_succ (n t k x) : Tr.put (n + 1) t k x =
    cond (Nat.beq k 0) (.node t.left (some x) t.right)
      (cond (Nat.beq (k % 2) 1) (.node (Tr.put n t.left (k / 2) x) t.top t.right)
        (.node t.left t.top (Tr.put n t.right (k / 2 - 1) x))) := rfl

theorem Tr.get_put (n : Nat) : ∀ (t : Tr) (k x j : Nat), k + 1 < 2 ^ n →
    (Tr.put n t k x).get j = if j = k then some x else t.get j := by
  induction n with
  | zero => intro t k x j h; simp at h
  | succ n ih =>
    intro t k x j h
    rw [Nat.pow_succ] at h
    rw [Tr.put_succ, Tr.get_eta t j]
    by_cases k0 : k = 0
    · subst k0
      simp only [Nat.beq_refl, Bool.cond_true, Tr.get_node]
      by_cases j0 : j = 0
      · subst j0; simp
      · rw [show Nat.beq j 0 = false from Bool.eq_false_iff.mpr (fun c => j0 (Nat.eq_of_beq_eq_true c))]
        simp [j0]
    · rw [show Nat.beq k 0 = false from Bool.eq_false_iff.mpr (fun c => k0 (Nat.eq_of_beq_eq_true c))]
      simp only [Bool.cond_false]
      rcases Nat.mod_two_eq_zero_or_one k with e | e
      · rw [e, show Nat.beq 0 1 = false from rfl]
        simp only [Bool.cond_false, Tr.get_node]
        by_cases j0 : j = 0
        · subst j0; simp [Ne.symm k0]
        · rw [show Nat.beq j 0 = false from Bool.eq_false_iff.mpr (fun c => j0 (Nat.eq_of_beq_eq_true c))]
          simp only [Bool.cond_false]
          rcases Nat.mod_two_eq_zero_or_one j with f | f
          · rw [f, show Nat.beq 0 1 = false from rfl]
            simp only [Bool.cond_false]
            rw [ih _ _ _ _ (by omega)]
            by_cases q : j = k
            · simp [q]
            · rw [ite_eq_right q, ite_eq_right (by omega)]
          · rw [f, show Nat.beq 1 1 = true from rfl]
            simp only [Bool.cond_true]
            rw [ite_eq_right (by omega)]
      · rw [e, show Nat.beq 1 1 = true from rfl]
        simp only [Bool.cond_true, Tr.get_node]
        by_cases j0 : j = 0
        · subst j0; simp [Ne.symm k0]
        · rw [show Nat.beq j 0 = false from Bool.eq_false_iff.mpr (fun c => j0 (Nat.eq_of_beq_eq_true c))]
          simp only [Bool.cond_false]
          rcases Nat.mod_two_eq_zero_or_one j with f | f
          · rw [f, show Nat.beq 0 1 = false from rfl]
            simp only [Bool.cond_false]
            rw [ite_eq_right (by omega)]
          · rw [f, show Nat.beq 1 1 = true from rfl]
            simp only [Bool.cond_true]
            rw [ih _ _ _ _ (by omega)]
            by_cases q : j = k
            · simp [q]
            · rw [ite_eq_right q, ite_eq_right (by omega)]

/-- Register `r`. Register 0 is never written. -/
noncomputable abbrev reg (t : Tr) (r : Nat) : Nat := Option.rec 0 (fun x => x) (t.get r)
noncomputable def setReg (t : Tr) (r v : Nat) : Tr := cond (Nat.beq r 0) t (Tr.put 20 t r v)

/-- One block of memory. `start j` is byte `j` at the call. -/
structure Obj where
  base : Nat
  len : Nat
  start : Nat → Nat

/-- What stays fixed during a run. -/
structure Env where
  code : Seg
  back : Nat
  objs : List Obj
  first : State
  Q : State → Prop

/-- Blocks share no byte. An empty block may lie anywhere. -/
def Apart (a b : Obj) : Prop :=
  a.len = 0 ∨ b.len = 0 ∨ a.base + a.len ≤ b.base ∨ b.base + b.len ≤ a.base

structure Env.Ok (E : Env) : Prop where
  back : ∀ pc w i, fetch E.code pc = some (w, i) → pc ≠ E.back
  inside : ∀ o ∈ E.objs, o.len = 0 ∨ o.base + o.len ≤ E.first.memory.length
  apart : E.objs.Pairwise Apart
  size : E.first.memory.length ≤ 4294967296

structure Sym where
  pc : Nat
  regs : Tr
  mem : List Tr

/-- Byte `j` of a block now. Its low eight bits count. -/
noncomputable abbrev cell (t : Tr) (start : Nat → Nat) (j : Nat) : Nat :=
  Option.rec (start j) (fun x => x) (t.get j)

noncomputable def nth (l : List Tr) (i : Nat) : Tr :=
  List.rec (fun _ => .nil) (fun t _ ih i => Nat.rec t (fun n _ => ih n) i) l i
noncomputable def setNth (l : List Tr) (i : Nat) (x : Tr) : List Tr :=
  List.rec (fun _ => []) (fun t ts ih i => Nat.rec (x :: ts) (fun n _ => t :: ih n) i) l i

def byteAt (m : List Byte) (a : Nat) : Nat := (m[a]?.getD 0).val

structure Rep (E : Env) (σ : Sym) (s : State) : Prop where
  halted : s.halted = false
  trap : s.trap = none
  pc : s.pc = σ.pc
  regs : ∀ r : Reg, Machine.RiscV.read s r = reg σ.regs r.val
  size : s.memory.length = E.first.memory.length
  count : σ.mem.length = E.objs.length
  cells : ∀ i o, E.objs[i]? = some o → ∀ j < o.len,
    byteAt s.memory (o.base + j) = cell (nth σ.mem i) o.start j % 256
  frame : ∀ a, (∀ o ∈ E.objs, ¬ (o.base ≤ a ∧ a < o.base + o.len)) →
    byteAt s.memory a = byteAt E.first.memory a

/-- Every state described by `σ` runs to the caller and ends well, if `P` holds. -/
def Goal (E : Env) (P : Prop) (σ : Sym) : Prop :=
  P → ∀ s, Rep E σ s → ∃ t, Run (tick E.code) E.back s t ∧ E.Q t

theorem reg_set (t : Tr) (r v k : Nat) (hr : r < 32) :
    reg (setReg t r v) k = if k = r ∧ r ≠ 0 then v else reg t k := by
  unfold reg setReg
  by_cases r0 : r = 0
  · subst r0; simp
  · rw [show Nat.beq r 0 = false from Bool.eq_false_iff.mpr (fun c => r0 (Nat.eq_of_beq_eq_true c))]
    simp only [Bool.cond_false]
    rw [Tr.get_put 20 t r v k (by omega)]
    by_cases q : k = r <;> simp [q, r0]

theorem read_write (s : State) (d r : Reg) (v : Nat) (hv : v < 4294967296) :
    Machine.RiscV.read (write s d v) r =
      if r.val = d.val ∧ d.val ≠ 0 then v else Machine.RiscV.read s r := by
  have m : mask v = v := Nat.mod_eq_of_lt hv
  unfold Machine.RiscV.read write
  by_cases d0 : d = 0
  · subst d0; simp
  · have d1 : d.val ≠ 0 := fun h => d0 (Fin.ext h)
    rw [ite_eq_right d0]
    by_cases r0 : r = 0
    · subst r0; simp [Ne.symm d1]
    · by_cases q : r = d
      · subst q; simp [r0, d1, m]
      · have : r.val ≠ d.val := fun h => q (Fin.ext h)
        simp [r0, q, this]

theorem Goal.move {E : Env} {P : Prop} {σ τ : Sym} (ok : E.Ok) {w : Nat} {i : Instr}
    (hf : fetch E.code σ.pc = some (w, i))
    (step : P → ∀ s, Rep E σ s → ∃ t, C.execute w i s = some t ∧ Rep E τ t)
    (k : Goal E P τ) : Goal E P σ := by
  intro p s r
  obtain ⟨t, e, r'⟩ := step p s r
  obtain ⟨u, run, q⟩ := k p t r'
  refine ⟨u, .step ?_ ?_ ?_ run, q⟩
  · simp [r.halted, r.trap]
  · rw [r.pc]; exact ok.back _ _ _ hf
  · unfold tick; rw [r.pc, hf]; exact e

theorem fetch_width {g : Seg} {pc w : Nat} {i : Instr} (h : fetch g pc = some (w, i)) :
    w = 2 ∨ w = 4 := by
  unfold fetch at h
  split at h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl, _⟩ := h; exact .inr rfl
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨_, _, rfl, _⟩ := h; exact .inl rfl
  · cases h

theorem Rep.jump {E : Env} {σ : Sym} {s : State} (r : Rep E σ s) (d v pc : Nat)
    (hd : d < 32) (hv : v < 4294967296) :
    Rep E ⟨pc, setReg σ.regs d v, σ.mem⟩ (jumped s (regOf d) v pc) := by
  have dv : (regOf d).val = d := Nat.mod_eq_of_lt hd
  refine ⟨?_, ?_, rfl, ?_, ?_, r.count, ?_, ?_⟩
  · simp [jumped, r.halted]
  · simp [jumped, r.trap]
  · intro x
    rw [reg_set _ _ _ _ hd]
    change Machine.RiscV.read (write s (regOf d) v) x = _
    rw [read_write _ _ _ _ hv, dv, r.regs x]
  · simp [jumped, r.size]
  · simp only [jumped, write_memory]; exact r.cells
  · simp only [jumped, write_memory]; exact r.frame

theorem Rep.sameRegs {E : Env} {σ : Sym} {s : State} (r : Rep E σ s) (pc : Nat) :
    Rep E ⟨pc, σ.regs, σ.mem⟩ {s with pc := pc} :=
  ⟨r.halted, r.trap, rfl, r.regs, r.size, r.count, r.cells, r.frame⟩

theorem alu_congr {g h : Nat → Nat} (e : ∀ a : Reg, g a.val = h a.val) (pc : Nat) (i : Instr) :
    alu g pc i = alu h pc i := by cases i <;> simp only [alu, e]

theorem V.shr_lt {a : Nat} (b : Nat) (h : a < 4294967296) : V.shr a b < 4294967296 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h
theorem V.sra_lt {a : Nat} (b : Nat) (h : a < 4294967296) : V.sra a b < 4294967296 := by
  unfold V.sra; split
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h
  · generalize (4294967295 - a) / 2 ^ (b % 32) = q; omega
theorem V.xor_lt {a b : Nat} (h : a < 4294967296) (k : b < 4294967296) : V.xor a b < 4294967296 :=
  Nat.xor_lt_two_pow (n := 32) h k
theorem V.or_lt {a b : Nat} (h : a < 4294967296) (k : b < 4294967296) : V.or a b < 4294967296 :=
  Nat.or_lt_two_pow (n := 32) h k
theorem V.and_lt {a : Nat} (b : Nat) (h : a < 4294967296) : V.and a b < 4294967296 :=
  Nat.lt_of_le_of_lt Nat.and_le_left h
theorem V.nat_lt (x : Int) : V.nat x < 4294967296 := by unfold V.nat; omega
theorem V.mod_lt (x : Nat) : x % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
theorem V.mulhu_lt {a b : Nat} (h : a < 4294967296) (k : b < 4294967296) :
    V.mulhu a b < 4294967296 := by
  unfold V.mulhu
  apply Nat.div_lt_of_lt_mul
  exact Nat.mul_lt_mul'' h k

theorem alu_lt {g : Nat → Nat} (L : ∀ a, g a < 4294967296) {pc : Nat} {i : Instr} {rd v : Nat}
    (h : alu g pc i = some (rd, v)) : v < 4294967296 := by
  cases i <;> simp only [alu, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  case slli | srli | srai =>
    revert h
    cases Nat.ble 32 _ <;> intro h <;>
      simp only [Bool.cond_true, Bool.cond_false, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨_, rfl⟩ := h
    first | exact V.mod_lt _ | exact V.shr_lt _ (L _) | exact V.sra_lt _ (L _)
  all_goals obtain ⟨_, rfl⟩ := h
  case xori => exact V.xor_lt (L _) (unsigned_lt _)
  case ori => exact V.or_lt (L _) (unsigned_lt _)
  case andi => exact V.and_lt _ (L _)
  case xor => exact V.xor_lt (L _) (L _)
  case or => exact V.or_lt (L _) (L _)
  case and => exact V.and_lt _ (L _)
  case srl => exact V.shr_lt _ (L _)
  case sra => exact V.sra_lt _ (L _)
  case mulhu => exact V.mulhu_lt (L _) (L _)
  case slti => unfold V.slti; split <;> decide
  case sltiu => unfold V.sltu; split <;> decide
  case slt => unfold V.slt; split <;> decide
  case sltu => unfold V.sltu; split <;> decide
  case mulh => exact V.nat_lt _
  case mulhsu => exact V.nat_lt _
  case div => unfold V.div; split; decide; exact V.nat_lt _
  case rem => unfold V.rem; split; exact L _; exact V.nat_lt _
  case divu =>
    unfold V.divu; split; decide; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (L _)
  case remu =>
    unfold V.remu; split; exact L _; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (L _)
  all_goals exact V.mod_lt _

theorem Rep.read {E : Env} {σ : Sym} {s : State} (r : Rep E σ s) (a : Reg) :
    Machine.RiscV.read s (regOf a.val) = reg σ.regs a.val := by
  have rr : regOf a.val = a := by unfold regOf; ext; exact Nat.mod_eq_of_lt a.isLt
  rw [rr, r.regs]

theorem Rep.lt {E : Env} {σ : Sym} {s : State} (r : Rep E σ s) (a : Reg) :
    reg σ.regs a.val < 4294967296 := by rw [← r.regs]; exact read_lt _ _

/-- An instruction that writes one register. `v` may be any term equal to the value. -/
theorem Goal.alu {E : Env} {P : Prop} {pc : Nat} {R : Tr} {M : List Tr} (ok : E.Ok)
    {w : Nat} {i : Instr} {rd u v : Nat}
    (hf : fetch E.code pc = some (w, i)) (ha : Contract.alu (reg R) pc i = some (rd, u))
    (hv : P → u = v) (k : Goal E P ⟨V.add pc w, setReg R rd v, M⟩) : Goal E P ⟨pc, R, M⟩ := by
  refine Goal.move ok hf ?_ k
  intro p s r
  have L : ∀ a, (fun a => Machine.RiscV.read s (regOf a)) a < 4294967296 := fun a => read_lt _ _
  have ha' : Contract.alu (fun a => Machine.RiscV.read s (regOf a)) s.pc i = some (rd, u) := by
    rw [alu_congr (h := reg R) (fun a => r.read a), r.pc]; exact ha
  obtain ⟨hd, e⟩ := alu_sound r.trap (fetch_width hf) ha'
  have hl := alu_lt L ha'
  rw [hv p] at e hl
  refine ⟨_, e, ?_⟩
  rw [r.pc]
  exact r.jump rd v _ hd hl

/-- Destination and target of a jump. -/
def jump? (g : Nat → Nat) (pc : Nat) : Instr → Option (Nat × Nat)
  | .jal rd d => some (rd.val, V.add pc (unsigned d))
  | .jalr rd a d => some (rd.val, V.and (V.add (g a.val) (unsigned d)) 4294967294)
  | _ => none

theorem pc_add (pc : Nat) (d : Int) :
    unsigned (Int.ofNat pc + d) = V.add pc (unsigned d) := by
  unfold unsigned V.add modulus
  simp only [Int.ofNat_eq_natCast]
  omega

theorem fetch_lt {g : Seg} {pc w : Nat} {i : Instr} (h : fetch g pc = some (w, i)) :
    pc < 4294967296 := by
  unfold fetch at h
  split at h
  · rename_i c; exact c.2
  · cases h

/-- A direct jump or call, or an indirect one whose target is known. -/
theorem Goal.jump {E : Env} {P : Prop} {pc : Nat} {R : Tr} {M : List Tr} (ok : E.Ok)
    {w : Nat} {i : Instr} {rd u t : Nat}
    (hf : fetch E.code pc = some (w, i)) (hj : jump? (reg R) pc i = some (rd, u))
    (hu : P → u = t ∧ t % 2 = 0)
    (k : Goal E P ⟨t, setReg R rd (V.add pc w), M⟩) : Goal E P ⟨pc, R, M⟩ := by
  refine Goal.move ok hf ?_ k
  intro p s r
  have lt := fetch_lt hf
  obtain ⟨e, even⟩ := hu p
  have rr (a : Reg) : regOf a.val = a := by unfold regOf; ext; exact Nat.mod_eq_of_lt a.isLt
  have ew (d : Reg) : write s d (pc + w) = write s d (V.add pc w) := (write_mod _ _ _).symm
  have R' (d : Reg) := r.jump d.val (V.add pc w) t d.isLt (V.mod_lt _)
  cases i <;> simp only [jump?, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hj
  case jal d x =>
    obtain ⟨rfl, rfl⟩ := hj
    refine ⟨_, ?_, R' d⟩
    have hp : s.pc = pc := r.pc
    simp only [C.execute, C.jumpTo, hp, pc_add, e, even, ite_true, rr, ew, jumped]
  case jalr d a x =>
    obtain ⟨rfl, rfl⟩ := hj
    refine ⟨_, ?_, R' d⟩
    have hp : s.pc = pc := r.pc
    have ha : addr s a x = V.add (reg R a.val) (unsigned x) := by
      unfold addr; rw [V.add_eq _ (read_lt _ _), r.regs]
    unfold V.and at e
    simp only [C.execute, C.jumpTo, hp, ha, e, even, ite_true, rr, ew, jumped]

/-- Arrival at the caller. -/
theorem Goal.done {E : Env} {P : Prop} {R : Tr} {M : List Tr}
    (q : P → ∀ s, Rep E ⟨E.back, R, M⟩ s → E.Q s) : Goal E P ⟨E.back, R, M⟩ := by
  intro p s r
  exact ⟨s, .here _ (by simp [r.halted, r.trap]) r.pc, q p s r⟩

theorem choose_eq {s : State} {pc : Nat} (hp : s.pc = pc) (w : Nat) (d : Int)
    (c : Prop) [Decidable c] : C.choose s w d c =
      some {s with pc := if c then V.add pc (unsigned d) else V.add pc w} := by
  unfold C.choose
  split
  · unfold branch; rw [hp, pc_add]
  · unfold C.fall; rw [hp]; rfl

theorem branch_sound {g : Nat → Nat} {s : State} {pc w : Nat} {i : Instr} {c : Prop} {d : Nat}
    (hp : s.pc = pc) (hg : ∀ a : Reg, Machine.RiscV.read s a = g a.val)
    (h : branch? g i = some (c, d)) :
    (c → C.execute w i s = some {s with pc := V.add pc d}) ∧
    (¬ c → C.execute w i s = some {s with pc := V.add pc w}) := by
  have L (a : Reg) : g a.val < 4294967296 := by rw [← hg]; exact read_lt _ _
  cases i <;> simp only [branch?, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    simp only [C.execute, choose_eq hp, hg]
  case beq => exact ⟨fun c => by rw [ite_eq_left c], fun c => by rw [ite_eq_right c]⟩
  case bne => exact ⟨fun c => by rw [ite_eq_left c], fun c => by rw [ite_eq_right c]⟩
  case blt =>
    simp only [V.lts_eq (L _) (L _)]
    exact ⟨fun c => by rw [ite_eq_left c], fun c => by rw [ite_eq_right c]⟩
  case bge =>
    simp only [ge_iff_le, ← Int.not_lt, V.lts_eq (L _) (L _)]
    exact ⟨fun c => by rw [ite_eq_left c], fun c => by rw [ite_eq_right c]⟩
  case bltu =>
    unfold V.ltu
    exact ⟨fun c => by rw [ite_eq_left c], fun c => by rw [ite_eq_right c]⟩
  case bgeu =>
    unfold V.ltu
    simp only [ge_iff_le, ← Nat.not_lt]
    exact ⟨fun c => by rw [ite_eq_left c], fun c => by rw [ite_eq_right c]⟩

/-- A branch that `P` sends one way. -/
theorem Goal.taken {E : Env} {P : Prop} {pc : Nat} {R : Tr} {M : List Tr} (ok : E.Ok)
    {w : Nat} {i : Instr} {c : Prop} {d : Nat}
    (hf : fetch E.code pc = some (w, i)) (hb : branch? (reg R) i = some (c, d)) (hc : P → c)
    (k : Goal E P ⟨V.add pc d, R, M⟩) : Goal E P ⟨pc, R, M⟩ :=
  Goal.move ok hf (fun p _ r => ⟨_, (branch_sound r.pc r.regs hb).1 (hc p), r.sameRegs _⟩) k

theorem Goal.passed {E : Env} {P : Prop} {pc : Nat} {R : Tr} {M : List Tr} (ok : E.Ok)
    {w : Nat} {i : Instr} {c : Prop} {d : Nat}
    (hf : fetch E.code pc = some (w, i)) (hb : branch? (reg R) i = some (c, d)) (hc : P → ¬ c)
    (k : Goal E P ⟨V.add pc w, R, M⟩) : Goal E P ⟨pc, R, M⟩ :=
  Goal.move ok hf (fun p _ r => ⟨_, (branch_sound r.pc r.regs hb).2 (hc p), r.sameRegs _⟩) k

/-- Both ways, each with its fact. `a` and `b` may be rewritten forms of the condition. -/
theorem Goal.either {E : Env} {P : Prop} {pc : Nat} {R : Tr} {M : List Tr} (ok : E.Ok)
    {w : Nat} {i : Instr} {c a b : Prop} {d : Nat}
    (hf : fetch E.code pc = some (w, i)) (hb : branch? (reg R) i = some (c, d))
    (ha : P → c → a) (hn : P → ¬ c → b)
    (k : Goal E (P ∧ a) ⟨V.add pc d, R, M⟩) (n : Goal E (P ∧ b) ⟨V.add pc w, R, M⟩) :
    Goal E P ⟨pc, R, M⟩ := by
  intro p
  by_cases h : c
  · exact Goal.taken ok hf hb (fun _ => h) (fun _ => k ⟨p, ha p h⟩) p
  · exact Goal.passed ok hf hb (fun _ => h) (fun _ => n ⟨p, hn p h⟩) p

/-- A fence does nothing on one hart. -/
theorem Goal.fence {E : Env} {P : Prop} {pc : Nat} {R : Tr} {M : List Tr} (ok : E.Ok)
    {w a b c : Nat} (hf : fetch E.code pc = some (w, .fence a b c))
    (k : Goal E P ⟨V.add pc w, R, M⟩) : Goal E P ⟨pc, R, M⟩ := by
  refine Goal.move ok hf (fun p s r => ?_) k
  have hp : s.pc = pc := r.pc
  refine ⟨{s with pc := V.add pc w, events := s.events ++ [.fence a b c]}, ?_,
    ⟨r.halted, r.trap, rfl, r.regs, r.size, r.count, r.cells, r.frame⟩⟩
  have e : mask (s.pc + w) = V.add pc w := by rw [hp]; rfl
  rcases fetch_width hf with rfl | rfl <;> simp [C.execute, C.data, exec, next, r.trap, e]

/-- Split on a fact that no branch asks about, such as the value of an index. -/
theorem Goal.cases {E : Env} {P : Prop} {σ : Sym} (a : Prop)
    (k : Goal E (P ∧ a) σ) (n : Goal E (P ∧ ¬ a) σ) : Goal E P σ := by
  intro p; by_cases h : a
  · exact k ⟨p, h⟩
  · exact n ⟨p, h⟩

theorem Goal.absurd {E : Env} {P : Prop} {σ : Sym} (h : P → False) : Goal E P σ := fun p => (h p).elim

theorem Goal.weaken {E : Env} {P Q : Prop} {σ : Sym} (h : P → Q) (k : Goal E Q σ) : Goal E P σ :=
  fun p => k (h p)

/-- Replace a register's term by an equal one. -/
theorem Goal.name {E : Env} {P : Prop} {pc : Nat} {R : Tr} {M : List Tr} (r v : Nat) (hr : r < 32)
    (h : P → reg R r = v) (k : Goal E P ⟨pc, setReg R r v, M⟩) : Goal E P ⟨pc, R, M⟩ := by
  intro p s q
  refine k p s ⟨q.halted, q.trap, q.pc, ?_, q.size, q.count, q.cells, q.frame⟩
  intro x
  rw [reg_set _ _ _ _ hr, q.regs x]
  split
  · rename_i c; change reg R x.val = v; rw [c.1, h p]
  · rfl

/-! ## Memory -/

/-- `n` bytes from `j` on as one number. Written with a recursor so that the kernel reaches
`V.cat` before it looks inside. -/
noncomputable abbrev word (n : Nat) (f : Nat → Nat) (j : Nat) : Nat :=
  Bool.rec (Bool.rec (V.cat (f j) (f (j + 1)) (f (j + 2)) (f (j + 3)))
    (V.cat (f j) (f (j + 1)) 0 0) (Nat.beq n 2)) (V.cat (f j) 0 0 0) (Nat.beq n 1)

noncomputable def putWord (n : Nat) (t : Tr) (j a b c d : Nat) : Tr :=
  cond (Nat.beq n 1) (Tr.put 20 t j a)
    (cond (Nat.beq n 2) (Tr.put 20 (Tr.put 20 t j a) (j + 1) b)
      (Tr.put 20 (Tr.put 20 (Tr.put 20 (Tr.put 20 t j a) (j + 1) b) (j + 2) c) (j + 3) d))

theorem byteAt_lt (m : List Byte) (a : Nat) : byteAt m a < 256 := Fin.isLt _

theorem V.cat_lt (a b c d : Nat) : V.cat a b c d < 4294967296 := by unfold V.cat; omega

theorem word_one (f : Nat → Nat) (j : Nat) : word 1 f j = V.cat (f j) 0 0 0 := rfl
theorem word_two (f : Nat → Nat) (j : Nat) : word 2 f j = V.cat (f j) (f (j + 1)) 0 0 := rfl
theorem word_four (f : Nat → Nat) (j : Nat) :
    word 4 f j = V.cat (f j) (f (j + 1)) (f (j + 2)) (f (j + 3)) := rfl

theorem word_mod {f g : Nat → Nat} (n j : Nat) (h : ∀ k < n, f (j + k) = g (j + k) % 256)
    (hn : n = 1 ∨ n = 2 ∨ n = 4) : word n f j = word n g j := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  rcases hn with rfl | rfl | rfl <;>
    simp only [word_one, word_two, word_four, V.cat] <;> simp at h0 h1 h2 h3 <;> omega

theorem sum_one (f : Nat → Nat) : ((List.range 1).map f).sum = f 0 := by simp [List.range_succ]
theorem sum_two (f : Nat → Nat) : ((List.range 2).map f).sum = f 0 + f 1 := by
  simp [List.range_succ]
theorem sum_four (f : Nat → Nat) : ((List.range 4).map f).sum = f 0 + f 1 + f 2 + f 3 := by
  simp [List.range_succ]; omega
theorem cat_eq {a b c d : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    a * 256 ^ 0 + b * 256 ^ 1 + c * 256 ^ 2 + d * 256 ^ 3 = V.cat a b c d := by
  unfold V.cat; omega
theorem cat_eq_two {a b : Nat} (ha : a < 256) (hb : b < 256) :
    a * 256 ^ 0 + b * 256 ^ 1 = V.cat a b 0 0 := by unfold V.cat; omega
theorem cat_eq_one {a : Nat} (ha : a < 256) : a * 256 ^ 0 = V.cat a 0 0 0 := by unfold V.cat; omega

theorem load_word {s : State} {a n : Nat} (hn : n = 1 ∨ n = 2 ∨ n = 4)
    (h : a + n ≤ s.memory.length) (l : s.memory.length ≤ 4294967296) :
    loadLE s a n = some (word n (byteAt s.memory) a) := by
  have m (k : Nat) (hk : k < n) : mask (a + k) = a + k := Nat.mod_eq_of_lt (by unfold modulus; omega)
  have all : (List.range n).all (fun j => mask (a + j) < s.memory.length) = true := by
    rw [List.all_eq_true]; intro k hk; rw [List.mem_range] at hk; rw [m k hk]; simp; omega
  have e : (List.range n).map (fun j => ((s.memory[mask (a+j)]?).getD ⟨0, by decide⟩).val * 256^j) =
      (List.range n).map (fun j => byteAt s.memory (a + j) * 256 ^ j) := by
    apply List.map_congr_left
    intro j hj
    rw [m j (List.mem_range.mp hj)]
    rfl
  unfold loadLE
  rw [ite_eq_left all, e]
  have L := byteAt_lt s.memory
  rcases hn with rfl | rfl | rfl
  · rw [sum_one, word_one, ← cat_eq_one (L _)]; rfl
  · rw [sum_two, word_two, ← cat_eq_two (L _) (L _)]; rfl
  · rw [sum_four, word_four, ← cat_eq (L _) (L _) (L _) (L _)]; rfl

theorem load_exec {g : Nat → Nat} {s : State} {i : Instr} {w rd a n : Nat} {ext : Nat → Nat} {x : Nat}
    (ht : s.trap = none) (hw : w = 2 ∨ w = 4) (hg : ∀ r : Reg, Machine.RiscV.read s r = g r.val)
    (h : load? g i = some (rd, a, n, ext)) (hx : loadLE s a n = some x) (small : x < 256 ^ n) :
    rd < 32 ∧ (n = 1 ∨ n = 2 ∨ n = 4) ∧ ext x < 4294967296 ∧ ∃ ev,
      C.execute w i s = some {jumped s (regOf rd) (ext x) (V.add s.pc w) with events := ev} := by
  have rr (a : Reg) : regOf a.val = a := by unfold regOf; ext; exact Nat.mod_eq_of_lt a.isLt
  have ad (a : Reg) (d : Int) : addr s a d = V.add (g a.val) (unsigned d) := by
    unfold addr; rw [V.add_eq _ (read_lt _ _), hg]
  have fin (d : Reg) (y : Nat) (ev : List Event) :
      C.data w s (some {next (write s d y) with events := ev}) =
        some {jumped s d y (V.add s.pc w) with events := ev} := by
    have e : mask (s.pc + w) = V.add s.pc w := rfl
    rcases hw with rfl | rfl <;> simp [C.data, next, jumped, ht, e]
  have s8 (y : Nat) (hy : y < 256) : unsigned (sext 8 y) = V.sx8 y := by
    unfold sext V.sx8 unsigned modulus
    simp only [Int.ofNat_eq_natCast]
    split <;> split <;> omega
  have s16 (y : Nat) (hy : y < 65536) : unsigned (sext 16 y) = V.sx16 y := by
    unfold sext V.sx16 unsigned modulus
    simp only [Int.ofNat_eq_natCast]
    split <;> split <;> omega
  cases i <;> simp only [load?, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨Fin.isLt _, by omega, ?_, ?_⟩
  case lb.refine_1 => unfold V.sx8; split <;> omega
  case lh.refine_1 => unfold V.sx16; split <;> omega
  case lw.refine_1 => show x < 4294967296; omega
  case lbu.refine_1 => show x < 4294967296; omega
  case lhu.refine_1 => show x < 4294967296; omega
  all_goals simp only [C.execute, exec, loadResult, ad, hx, rr]
  case lb.refine_2 => rw [s8 x small]; exact ⟨_, fin _ _ _⟩
  case lh.refine_2 => rw [s16 x small]; exact ⟨_, fin _ _ _⟩
  all_goals exact ⟨_, fin _ _ _⟩

theorem word_lt (n : Nat) (f : Nat → Nat) (j : Nat) (hn : n = 1 ∨ n = 2 ∨ n = 4) :
    word n f j < 256 ^ n := by
  rcases hn with rfl | rfl | rfl <;> simp only [word_one, word_two, word_four, V.cat] <;> omega

theorem load_width {g : Nat → Nat} {i : Instr} {rd a n : Nat} {ext : Nat → Nat}
    (h : load? g i = some (rd, a, n, ext)) : n = 1 ∨ n = 2 ∨ n = 4 := by
  cases i <;> simp only [load?, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals obtain ⟨_, _, rfl, _⟩ := h; omega

/-- A load from a known place `j` in block `o`. -/
theorem Goal.load {E : Env} {P : Prop} {pc : Nat} {R : Tr} {M : List Tr} (ok : E.Ok)
    {w : Nat} {i : Instr} {rd a n u v : Nat} {ext : Nat → Nat} (o : Nat) {b : Obj} (j : Nat)
    (hf : fetch E.code pc = some (w, i)) (hl : load? (reg R) i = some (rd, a, n, ext))
    (ho : E.objs[o]? = some b) (ha : P → a = b.base + j) (hb : P → j + n ≤ b.len)
    (hc : word n (cell (nth M o) b.start) j = u) (hv : P → ext u = v)
    (k : Goal E P ⟨V.add pc w, setReg R rd v, M⟩) : Goal E P ⟨pc, R, M⟩ := by
  refine Goal.move ok hf ?_ k
  intro p s r
  have hn := load_width hl
  have mem : b ∈ E.objs := List.mem_of_getElem? ho
  have ins := ok.inside b mem
  have len := r.size
  have fit : a + n ≤ s.memory.length := by rw [ha p, r.size]; have := hb p; omega
  have e : loadLE s a n = some u := by
    rw [load_word hn fit (by rw [r.size]; exact ok.size), ← hc]
    congr 1
    have : ∀ k < n, byteAt s.memory (a + k) = cell (nth M o) b.start (j + k) % 256 := by
      intro k hk
      rw [ha p, Nat.add_assoc]
      exact r.cells o b ho (j + k) (by have := hb p; omega)
    have h0 := this 0
    have h1 := this 1
    have h2 := this 2
    have h3 := this 3
    rcases hn with rfl | rfl | rfl <;>
      simp only [word_one, word_two, word_four, V.cat] <;> simp at h0 h1 h2 h3 <;> omega
  obtain ⟨hd, _, small, ev, x⟩ := load_exec r.trap (fetch_width hf) r.regs hl e
    (by rw [← hc]; exact word_lt _ _ _ hn)
  rw [hv p] at x small
  refine ⟨_, x, ?_⟩
  have q := r.jump rd v (V.add pc w) hd small
  have hp : s.pc = pc := r.pc
  rw [hp]
  exact ⟨q.halted, q.trap, q.pc, q.regs, q.size, q.count, q.cells, q.frame⟩

theorem byteAt_set (m : List Byte) (i a : Nat) (v : Byte) (h : i < m.length) :
    byteAt (m.set i v) a = if a = i then v.val else byteAt m a := by
  unfold byteAt
  rw [List.getElem?_set]
  by_cases q : i = a
  · subst q; simp [h]
  · simp [q, Ne.symm q]

theorem store_word {s : State} {a n x : Nat}
    (h : a + n ≤ s.memory.length) (l : s.memory.length ≤ 4294967296) :
    ∃ m, storeLE s a n x = some {s with memory := m} ∧ m.length = s.memory.length ∧
      ∀ b, byteAt m b = if a ≤ b ∧ b < a + n then x / 256 ^ (b - a) % 256 else byteAt s.memory b := by
  have m (k : Nat) (hk : k < n) : mask (a + k) = a + k := Nat.mod_eq_of_lt (by unfold modulus; omega)
  have all : (List.range n).all (fun j => mask (a + j) < s.memory.length) = true := by
    rw [List.all_eq_true]; intro k hk; rw [List.mem_range] at hk; rw [m k hk]; simp; omega
  unfold storeLE
  rw [ite_eq_left all]
  refine ⟨_, rfl, ?_⟩
  have g : ∀ q ≤ n, ((List.range q).foldl (fun m i => m.set (mask (a+i)) ⟨(x / 256^i) % 256, by omega⟩) s.memory).length
        = s.memory.length ∧
      ∀ b, byteAt ((List.range q).foldl (fun m i => m.set (mask (a+i)) ⟨(x / 256^i) % 256, by omega⟩) s.memory) b =
        if a ≤ b ∧ b < a + q then x / 256 ^ (b - a) % 256 else byteAt s.memory b := by
    intro q
    induction q with
    | zero => intro _; exact ⟨rfl, fun b => by rw [ite_eq_right (by omega)]; rfl⟩
    | succ q ih =>
      intro hq
      obtain ⟨i1, i2⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      refine ⟨by rw [List.length_set, i1], fun b => ?_⟩
      rw [m q (by omega), byteAt_set _ _ _ _ (by rw [i1]; omega), i2]
      by_cases c : b = a + q
      · subst c
        rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.add_sub_cancel_left]
      · rw [ite_eq_right c]
        by_cases c2 : a ≤ b ∧ b < a + q
        · rw [ite_eq_left c2, ite_eq_left (by omega)]
        · rw [ite_eq_right c2, ite_eq_right (by omega)]
  exact g n (Nat.le_refl _)

theorem store_width {g : Nat → Nat} {i : Instr} {a n x : Nat}
    (h : store? g i = some (a, n, x)) : n = 1 ∨ n = 2 ∨ n = 4 := by
  cases i <;> simp only [store?, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals obtain ⟨_, rfl, _⟩ := h; omega

theorem store_exec {g : Nat → Nat} {s : State} {i : Instr} {w a n x : Nat} {m : List Byte}
    (ht : s.trap = none) (hw : w = 2 ∨ w = 4) (hg : ∀ r : Reg, Machine.RiscV.read s r = g r.val)
    (h : store? g i = some (a, n, x)) (hx : storeLE (next s) a n x = some {next s with memory := m}) :
    ∃ ev, C.execute w i s = some {s with pc := V.add s.pc w, memory := m, events := ev} := by
  have ad (a : Reg) (d : Int) : addr s a d = V.add (g a.val) (unsigned d) := by
    unfold addr; rw [V.add_eq _ (read_lt _ _), hg]
  have e : mask (s.pc + w) = V.add s.pc w := rfl
  have fin (ev : List Event) : C.data w s (some {next s with memory := m, events := ev}) =
      some {s with pc := V.add s.pc w, memory := m, events := ev} := by
    rcases hw with rfl | rfl <;> simp [C.data, next, ht, e]
  cases i <;> simp only [store?, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [C.execute, exec, storeResult, ad, hg, hx]
    exact ⟨_, fin _⟩

theorem nth_setNth (l : List Tr) (i k : Nat) (x : Tr) (h : i < l.length) :
    nth (setNth l i x) k = if k = i then x else nth l k := by
  induction l generalizing i k with
  | nil => simp at h
  | cons t ts ih =>
    cases i with
    | zero => cases k <;> rfl
    | succ i =>
      cases k with
      | zero => rfl
      | succ k =>
        change nth (setNth ts i x) k = _
        rw [ih i k (by simpa using h)]
        simp only [Nat.add_right_cancel_iff]
        rfl

theorem length_setNth (l : List Tr) (i : Nat) (x : Tr) : (setNth l i x).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons t ts ih => cases i with
    | zero => rfl
    | succ i => change (t :: setNth ts i x).length = _; simp [ih]

theorem cell_put {n j : Nat} (t : Tr) (a b c d : Nat) (st : Nat → Nat) (hj : j ≤ 1000000)
    (hn : n = 1 ∨ n = 2 ∨ n = 4) (k : Nat) :
    cell (putWord n t j a b c d) st k % 256 = if j ≤ k ∧ k < j + n then
      V.cat a b c d / 256 ^ (k - j) % 256 else cell t st k % 256 := by
  have P (t : Tr) (i x k : Nat) (h : i ≤ 1000003) :
      cell (Tr.put 20 t i x) st k = if k = i then x else cell t st k := by
    unfold cell; rw [Tr.get_put 20 t i x k (by omega)]; split <;> rfl
  rcases hn with rfl | rfl | rfl
  · simp only [putWord, show Nat.beq 1 1 = true from rfl, Bool.cond_true]
    rw [P _ _ _ _ (by omega)]
    by_cases q : k = j
    · subst q; rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.sub_self]; unfold V.cat; omega
    · rw [ite_eq_right q, ite_eq_right (by omega)]
  · simp only [putWord, show Nat.beq 2 1 = false from rfl, show Nat.beq 2 2 = true from rfl, Bool.cond_true, Bool.cond_false]
    rw [P _ _ _ _ (by omega), P _ _ _ _ (by omega)]
    by_cases q1 : k = j + 1
    · subst q1; rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.add_sub_cancel_left]; unfold V.cat; omega
    · rw [ite_eq_right q1]
      by_cases q : k = j
      · subst q; rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.sub_self]; unfold V.cat; omega
      · rw [ite_eq_right q, ite_eq_right (by omega)]
  · simp only [putWord, show Nat.beq 4 1 = false from rfl, show Nat.beq 4 2 = false from rfl, Bool.cond_false]
    rw [P _ _ _ _ (by omega), P _ _ _ _ (by omega), P _ _ _ _ (by omega), P _ _ _ _ (by omega)]
    by_cases q3 : k = j + 3
    · subst q3; rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.add_sub_cancel_left]; unfold V.cat; omega
    rw [ite_eq_right q3]
    by_cases q2 : k = j + 2
    · subst q2; rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.add_sub_cancel_left]; unfold V.cat; omega
    rw [ite_eq_right q2]
    by_cases q1 : k = j + 1
    · subst q1; rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.add_sub_cancel_left]; unfold V.cat; omega
    rw [ite_eq_right q1]
    by_cases q : k = j
    · subst q; rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.sub_self]; unfold V.cat; omega
    · rw [ite_eq_right q, ite_eq_right (by omega)]

/-- The low `n` bytes of `x` are `a`, `b`, `c`, `d`. -/
def Splits (n x a b c d : Nat) : Prop := ∀ k < n, x / 256 ^ k % 256 = V.cat a b c d / 256 ^ k % 256

/-- A store to a known place `j` in block `o`. -/
theorem Goal.store {E : Env} {P : Prop} {pc : Nat} {R : Tr} {M : List Tr} (ok : E.Ok)
    {w : Nat} {i : Instr} {a n x c0 c1 c2 c3 : Nat} (o : Nat) {b : Obj} (j : Nat)
    (hf : fetch E.code pc = some (w, i)) (hs : store? (reg R) i = some (a, n, x))
    (ho : E.objs[o]? = some b) (hj : Nat.ble j 1000000 = true)
    (ha : P → a = b.base + j) (hb : P → j + n ≤ b.len) (hx : P → Splits n x c0 c1 c2 c3)
    (k : Goal E P ⟨V.add pc w, R, setNth M o (putWord n (nth M o) j c0 c1 c2 c3)⟩) :
    Goal E P ⟨pc, R, M⟩ := by
  refine Goal.move ok hf ?_ k
  intro p s r
  have hn := store_width hs
  have hj := Nat.le_of_ble_eq_true hj
  have mem : b ∈ E.objs := List.mem_of_getElem? ho
  have ins := ok.inside b mem
  have le := hb p
  have ap := ha p
  have nm : (next s).memory = s.memory := rfl
  have fit : a + n ≤ (next s).memory.length := by rw [nm, ha p, r.size]; omega
  obtain ⟨m, e, ml, mb⟩ := store_word (x := x) fit (by rw [nm, r.size]; exact ok.size)
  rw [nm] at ml mb
  obtain ⟨ev, x'⟩ := store_exec r.trap (fetch_width hf) r.regs hs e
  have hp : s.pc = pc := r.pc
  have oi : o < E.objs.length := (List.getElem?_eq_some_iff.mp ho).1
  have oM : o < M.length := by have := r.count; simp only at this; omega
  refine ⟨_, x', r.halted, r.trap, by rw [hp], r.regs, ml.trans r.size, ?_, ?_, ?_⟩
  · change (setNth M o _).length = _; rw [length_setNth]; exact r.count
  · intro i' o' h' j' hj'
    simp only
    rw [nth_setNth _ _ _ _ oM, mb]
    by_cases c : i' = o
    · subst c
      rw [ho] at h'; cases h'
      rw [ite_eq_left rfl, cell_put _ _ _ _ _ _ hj hn]
      by_cases q : j ≤ j' ∧ j' < j + n
      · rw [ite_eq_left q, ite_eq_left (by omega), hx p _ (by omega),
          show b.base + j' - a = j' - j by omega]
      · rw [ite_eq_right q, ite_eq_right (by omega)]
        exact r.cells i' b ho j' hj'
    · rw [ite_eq_right c]
      have sep : Apart b o' ∨ Apart o' b := by
        obtain ⟨oi', e'⟩ := List.getElem?_eq_some_iff.mp h'
        obtain ⟨_, e0⟩ := List.getElem?_eq_some_iff.mp ho
        have pw := List.pairwise_iff_getElem.mp ok.apart
        rcases Nat.lt_or_gt_of_ne c with lt | gt
        · right; rw [← e', ← e0]; exact pw i' o oi' oi lt
        · left; rw [← e', ← e0]; exact pw o i' oi oi' gt
      unfold Apart at sep
      rw [ite_eq_right (by omega)]
      exact r.cells i' o' h' j' hj'
  · intro q hq
    simp only
    rw [mb, ite_eq_right (by have := hq b mem; omega)]
    exact r.frame q hq
end RV2Lean.Contract
