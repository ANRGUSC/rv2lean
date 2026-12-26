import RV2Lean.LinkMemory
import RV2Lean.Joined

/-! From return address 0 to every caller.

    Existing proofs start with ra = 0 and stop at PC 0. This file runs the same
    bytes a second time with an arbitrary return address and shows that the two
    runs stay in step. The check follows the caller's address through registers
    and the stack. It accepts only if the run ends in a jump to exactly that
    address. Any other use of it is refused, and so is a jump to a zero that did
    not come from the caller. No existing definition or proof changes. -/
open Machine.RiscV
namespace RV2Lean.Return
noncomputable section

/-! ### Instructions, grouped by what they do with the caller's address -/

inductive Kind where
  | pure (d a b : Reg) (f : Nat → Nat → Nat → Nat)
  | move (d a : Reg)
  | jal (d : Reg) (off : Int)
  | jalr (d r : Reg) (off : Int)
  | br (a b : Reg) (p : Nat → Nat → Bool) (off : Int)
  | lw (d r : Reg) (off : Int)
  | load (d r : Reg) (off : Int) (n : Nat) (ext : Nat → Nat)
  | store (r x : Reg) (off : Int) (n : Nat)
  | other

def kind : Instr → Kind
  | .lui d i => .pure d 0 0 fun _ _ _ => i*4096
  | .auipc d i => .pure d 0 0 fun pc _ _ => pc + i*4096
  | .jal d i => .jal d i
  | .jalr d r i => .jalr d r i
  | .beq a b d => .br a b (fun x y => Nat.beq x y) d
  | .bne a b d => .br a b (fun x y => !Nat.beq x y) d
  | .blt a b d => .br a b (fun x y => decide (signed32 x < signed32 y)) d
  | .bge a b d => .br a b (fun x y => decide (signed32 x ≥ signed32 y)) d
  | .bltu a b d => .br a b (fun x y => decide (x < y)) d
  | .bgeu a b d => .br a b (fun x y => decide (x ≥ y)) d
  | .lb d r i => .load d r i 1 fun x => unsigned (sext 8 x)
  | .lh d r i => .load d r i 2 fun x => unsigned (sext 16 x)
  | .lw d r i => .lw d r i
  | .lbu d r i => .load d r i 1 id
  | .lhu d r i => .load d r i 2 id
  | .sb r x i => .store r x i 1
  | .sh r x i => .store r x i 2
  | .sw r x i => .store r x i 4
  | .addi d r x => if x = 0 then .move d r else .pure d r 0 fun _ a _ => unsigned (signed32 a + x)
  | .slti d r x => .pure d r 0 fun _ a _ => if signed32 a < x then 1 else 0
  | .sltiu d r x => .pure d r 0 fun _ a _ => if a < unsigned x then 1 else 0
  | .xori d r x => .pure d r 0 fun _ a _ => a ^^^ unsigned x
  | .ori d r x => .pure d r 0 fun _ a _ => a ||| unsigned x
  | .andi d r x => .pure d r 0 fun _ a _ => a &&& unsigned x
  | .slli d r n => .pure d r 0 fun _ a _ => a * 2^n
  | .srli d r n => .pure d r 0 fun _ a _ => a / 2^n
  | .srai d r n => .pure d r 0 fun _ a _ => unsigned (signed32 a / 2^n)
  | .add d a b => if a = 0 then .move d b else if b = 0 then .move d a else .pure d a b fun _ x y => x + y
  | .sub d a b => .pure d a b fun _ x y => x + modulus - y
  | .sll d a b => .pure d a b fun _ x y => x * 2^(y%32)
  | .slt d a b => .pure d a b fun _ x y => if signed32 x < signed32 y then 1 else 0
  | .sltu d a b => .pure d a b fun _ x y => if x < y then 1 else 0
  | .xor d a b => .pure d a b fun _ x y => x ^^^ y
  | .srl d a b => .pure d a b fun _ x y => x / 2^(y%32)
  | .sra d a b => .pure d a b fun _ x y => unsigned (signed32 x / 2^(y%32))
  | .or d a b => .pure d a b fun _ x y => x ||| y
  | .and d a b => .pure d a b fun _ x y => x &&& y
  | .mul d a b => .pure d a b fun _ x y => x * y
  | .mulh d a b => .pure d a b fun _ x y => unsigned ((signed32 x * signed32 y) / 2^32)
  | .mulhsu d a b => .pure d a b fun _ x y => unsigned ((signed32 x * Int.ofNat y) / 2^32)
  | .mulhu d a b => .pure d a b fun _ x y => (x * y) / 2^32
  | .div d a b => .pure d a b fun _ x y => if y = 0 then modulus-1 else unsigned (Int.tdiv (signed32 x) (signed32 y))
  | .divu d a b => .pure d a b fun _ x y => if y = 0 then modulus-1 else x / y
  | .rem d a b => .pure d a b fun _ x y => if y = 0 then x else unsigned (Int.tmod (signed32 x) (signed32 y))
  | .remu d a b => .pure d a b fun _ x y => if y = 0 then x else x % y
  | .fence .. => .other
  | .ecall => .other
  | .ebreak => .other

/-- Instruction size and legal target alignment of the two instruction sets. -/
structure Isa where
  compressed : Bool

def Isa.align (c : Isa) : Nat := if c.compressed then 2 else 4
def Isa.step (c : Isa) (w : Nat) (op : Instr) (s : State) : Option State :=
  if c.compressed then C.execute w op s else exec op s
def Isa.Width (c : Isa) (w : Nat) : Prop := w = 4 ∨ (c.compressed = true ∧ w = 2)

def onward' (w : Nat) (s : State) : State := {s with pc := mask (s.pc+w)}

/-- Fault-free effect of an instruction. `none` covers every fault. -/
def Kind.act (al w : Nat) (k : Kind) (s : State) : Option State :=
  match k with
  | .pure d a b f => some (onward' w (write s d (f s.pc (read s a) (read s b))))
  | .move d a => some (onward' w (write s d (read s a)))
  | .jal d off =>
    let t := unsigned (Int.ofNat s.pc + off)
    if t % al = 0 then some {write s d (s.pc+w) with pc := t} else none
  | .jalr d r off =>
    let t := unsigned (signed32 (read s r) + off) &&& 0xfffffffe
    if t % al = 0 then some {write s d (s.pc+w) with pc := t} else none
  | .br a b p off =>
    if p (read s a) (read s b) then
      let t := unsigned (Int.ofNat s.pc + off)
      if t % al = 0 then some {s with pc := t} else none
    else some (onward' w s)
  | .lw d r off =>
    let p := unsigned (signed32 (read s r) + off)
    if p+4 ≤ s.memory.length ∧ p+4 ≤ modulus then
      some {onward' w (write s d (Stride.fetch s.memory p 4)) with events := s.events ++ [.load p 4]}
    else none
  | .load d r off n ext =>
    let p := unsigned (signed32 (read s r) + off)
    if p+n ≤ s.memory.length ∧ p+n ≤ modulus then
      some {onward' w (write s d (ext (Stride.fetch s.memory p n))) with events := s.events ++ [.load p n]}
    else none
  | .store r x off n =>
    let p := unsigned (signed32 (read s r) + off)
    if p+n ≤ s.memory.length ∧ p+n ≤ modulus then
      some {onward' w s with memory := Stride.put s.memory p n (read s x), events := s.events ++ [.store p n (read s x)]}
    else none
  | .other => none

theorem write_pc (s : State) (d : Reg) (x : Nat) : (write s d x).pc = s.pc := by
  unfold write; split <;> rfl
theorem write_events (s : State) (d : Reg) (x : Nat) : (write s d x).events = s.events := by
  unfold write; split <;> rfl
theorem write_memory (s : State) (d : Reg) (x : Nat) : (write s d x).memory = s.memory := by
  unfold write; split <;> rfl
theorem write_trap (s : State) (d : Reg) (x : Nat) : (write s d x).trap = s.trap := by
  unfold write; split <;> rfl
theorem write_halted (s : State) (d : Reg) (x : Nat) : (write s d x).halted = s.halted := by
  unfold write; split <;> rfl

theorem plus_zero (s : State) (r : Reg) : unsigned (signed32 (read s r) + 0) = read s r :=
  addr_zero s r

private theorem takes {s t : State} {al w : Nat} {off : Int} {b : Bool} {p : Prop} [Decidable p]
    (e : b = true ↔ p)
    (h : (if b then
      let t := unsigned (Int.ofNat s.pc + off)
      if t % al = 0 then some {s with pc := t} else none
    else some (onward' w s)) = some t) :
    (p ∧ unsigned (Int.ofNat s.pc + off) % al = 0 ∧ t = {s with pc := unsigned (Int.ofNat s.pc + off)}) ∨
    (¬p ∧ t = onward' w s) := by
  split at h
  next c =>
    dsimp only at h
    split at h
    next ok => exact Or.inl ⟨e.mp c, ok, (Option.some.inj h).symm⟩
    · contradiction
  next c => exact Or.inr ⟨fun a => c (e.mpr a), (Option.some.inj h).symm⟩

private theorem branches {s t : State} {off : Int} {b : Bool} {p : Prop} [Decidable p]
    (e : b = true ↔ p)
    (h : (if b then
      let t := unsigned (Int.ofNat s.pc + off)
      if t % 4 = 0 then some {s with pc := t} else none
    else some (onward' 4 s)) = some t) :
    some (if p then branchOrTrap s off else next s) = some t := by
  rcases takes e h with ⟨c,ok,rfl⟩ | ⟨c,rfl⟩
  · rw [ite_eq_left c]
    unfold branchOrTrap
    simp only [ok,ite_true]
  · rw [ite_eq_right c]; rfl

private theorem chooses {s t : State} {al w : Nat} {off : Int} {b : Bool} {p : Prop} [Decidable p]
    (e : b = true ↔ p)
    (h : (if b then
      let t := unsigned (Int.ofNat s.pc + off)
      if t % al = 0 then some {s with pc := t} else none
    else some (onward' w s)) = some t) :
    C.choose s w off p = some t := by
  unfold C.choose
  rcases takes e h with ⟨c,ok,rfl⟩ | ⟨c,rfl⟩
  · rw [ite_eq_left c]; rfl
  · rw [ite_eq_right c]; rfl

private theorem beq_iff (x y : Nat) : Nat.beq x y = true ↔ x = y :=
  ⟨Nat.eq_of_beq_eq_true, fun e => e ▸ Nat.beq_refl x⟩
private theorem bne_iff (x y : Nat) : (!Nat.beq x y) = true ↔ x ≠ y := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, beq_iff]

def Kind.straight : Kind → Bool
  | .pure .. | .move .. | .lw .. | .load .. | .store .. => true
  | _ => false

/-- Every fault-free effect is the machine's own step. -/
theorem act_exec {op : Instr} {s t : State} (h : (kind op).act 4 4 s = some t) : exec op s = some t := by
  cases op
  case addi d r x =>
    simp only [kind] at h
    split at h
    next z =>
      subst z
      rw [← h]
      simp only [exec,Kind.act,onward',next,plus_zero]
    next => exact h
  case add d a b =>
    simp only [kind] at h
    split at h
    next z =>
      subst z
      rw [← h]
      simp only [exec,Kind.act,onward',next]
      rw [show read s 0 = 0 from rfl, Nat.zero_add]
    split at h
    next z =>
      subst z
      rw [← h]
      simp only [exec,Kind.act,onward',next]
      simp only [show read s 0 = 0 from rfl, Nat.add_zero]
    next => exact h
  case div d a b =>
    rw [← h]
    simp only [exec,kind,Kind.act]
    split <;> rfl
  case rem d a b =>
    rw [← h]
    simp only [exec,kind,Kind.act]
    split <;> rfl
  case fence | ecall | ebreak => contradiction
  case jal d i =>
    simp only [kind,Kind.act] at h
    split at h
    next ok =>
      rw [← h]
      simp only [exec,write_pc]
      rw [ite_eq_left ok]
    · contradiction
  case jalr d r i =>
    simp only [kind,Kind.act] at h
    split at h
    next ok =>
      rw [← h]
      change (addr s r i &&& 0xfffffffe) % 4 = 0 at ok
      change some (if (addr s r i &&& 0xfffffffe) % 4 = 0 then _ else _) = _
      rw [ite_eq_left ok]
      rfl
    · contradiction
  case beq => exact branches (beq_iff _ _) h
  case bne => exact branches (bne_iff _ _) h
  case blt | bge | bltu | bgeu => exact branches decide_eq_true_iff h
  case lb d r i | lh d r i | lw d r i | lbu d r i | lhu d r i =>
    simp only [kind,Kind.act] at h
    split at h
    next ok =>
      rw [← h]
      simp only [exec,loadResult,addr]
      rw [Stride.fetch_ok s s.memory _ _ rfl ok]
      simp [onward',next,write_events,write_pc]
    · contradiction
  case sb r x i | sh r x i | sw r x i =>
    simp only [kind,Kind.act] at h
    split at h
    next ok =>
      rw [← h]
      simp only [exec,storeResult,addr]
      rw [Stride.put_ok (next s) s.memory _ _ _ rfl ok]
      rfl
    · contradiction
  all_goals exact h

private theorem straight_act {k : Kind} {al w : Nat} {s t : State} (st : k.straight = true)
    (h : k.act al w s = some t) : ∃ u, k.act 4 4 s = some u ∧ t = {u with pc := mask (s.pc+w)} ∧
      u.pc = mask (s.pc+4) ∧ u.trap = s.trap := by
  cases k <;> try contradiction
  all_goals simp only [Kind.act] at h ⊢
  case pure =>
    cases h
    exact ⟨_,rfl,by simp [onward',write_pc],by simp [onward',write_pc],by simp [onward',write_trap]⟩
  case move =>
    cases h
    exact ⟨_,rfl,by simp [onward',write_pc],by simp [onward',write_pc],by simp [onward',write_trap]⟩
  all_goals
    split at h
    next ok =>
      cases h
      rw [ite_eq_left ok]
      exact ⟨_,rfl,by simp [onward',write_pc],by simp [onward',write_pc],by simp [onward',write_trap]⟩
    · contradiction

private theorem data_step {op : Instr} {w : Nat} {s t : State} (hw : w = 4 ∨ w = 2)
    (st : (kind op).straight = true) (live : s.trap = none)
    (h : (kind op).act 2 w s = some t) : C.data w s (exec op s) = some t := by
  obtain ⟨u,hu,rfl,pc,tr⟩ := straight_act st h
  rw [act_exec hu]
  unfold C.data
  split
  next e => subst e; rw [← pc]
  next => rw [Option.map_some, tr, live]; rfl

theorem act_step (c : Isa) {w : Nat} {op : Instr} {s t : State} (hw : c.Width w)
    (live : s.trap = none) (h : (kind op).act c.align w s = some t) : c.step w op s = some t := by
  obtain ⟨c⟩ := c
  cases c with
  | false =>
    rcases hw with rfl | ⟨a,_⟩
    · exact act_exec h
    · contradiction
  | true =>
    have wide : w = 4 ∨ w = 2 := by
      rcases hw with a | a
      · exact Or.inl a
      · exact Or.inr a.2
    change (kind op).act 2 w s = some t at h
    change C.execute w op s = some t
    cases op
    case jal d i =>
      simp only [kind,Kind.act] at h
      split at h
      next ok =>
        rw [← h]
        change some (if unsigned (Int.ofNat s.pc + i) % 2 = 0 then _ else _) = _
        rw [ite_eq_left ok]
      · contradiction
    case jalr d r i =>
      simp only [kind,Kind.act] at h
      split at h
      next ok =>
        rw [← h]
        change (addr s r i &&& 0xfffffffe) % 2 = 0 at ok
        change some (if (addr s r i &&& 0xfffffffe) % 2 = 0 then _ else _) = _
        rw [ite_eq_left ok]
        rfl
      · contradiction
    case beq => exact chooses (beq_iff _ _) h
    case bne => exact chooses (bne_iff _ _) h
    case blt | bge | bltu | bgeu => exact chooses decide_eq_true_iff h
    case addi d r x => exact data_step wide (by simp only [kind]; split <;> rfl) live h
    case add d a b => exact data_step wide (by simp only [kind]; split <;> (try split) <;> rfl) live h
    case fence | ecall | ebreak => contradiction
    all_goals exact data_step wide rfl live h

/-! ### The two-run state -/

structure Abs where
  pc : Nat
  size : Nat
  regs : Trie Val
  mem : Cells

def Abs.reg (a : Abs) (r : Reg) : Val :=
  bif Nat.beq r.val 0 then .num 0 else (a.regs.get r.val).getD .same

def Abs.setReg (a : Abs) (pc : Nat) (d : Reg) (v : Val) : Abs :=
  bif Nat.beq d.val 0 then {a with pc} else {a with pc, regs := a.regs.set 6 d.val v}

/-- An event without the stored value. -/
def outline : Event → Nat × Nat × Nat
  | .load p n => (0,p,n)
  | .store p n _ => (1,p,n)
  | .fence a b c => (2,a,b+16*c)

structure Pair (back : Nat) (a : Abs) (s t : State) : Prop where
  sl : s.halted = false ∧ s.trap = none
  tl : t.halted = false ∧ t.trap = none
  regs : ∀ r, (a.reg r).Ok back (read s r) (read t r)
  mem : Mem back a.mem a.size s.memory t.memory
  events : t.events.map outline = s.events.map outline

inductive Res where
  | next (a : Abs)
  /-- Data decides the branch. Both sides have to return. -/
  | split (a b : Abs)
  | done (a : Abs)
  | bad

/-- Evaluate a number before it is stored. -/
def force {β : Type} (n : Nat) (k : Nat → β) : β :=
  match n with
  | 0 => k 0
  | m+1 => k (m+1)

theorem force_eq {β : Type} (n : Nat) (k : Nat → β) : force n k = k n := by cases n <;> rfl

/-- `setReg` with evaluated fields. -/
def Abs.assign (a : Abs) (pc : Nat) (d : Reg) (v : Val) : Res :=
  force pc fun pc =>
  bif Nat.beq d.val 0 then .next {a with pc} else
  match v with
  | .num x => force x fun x => Trie.put 6 a.regs d.val (.num x) fun regs => .next {a with pc, regs}
  | v => Trie.put 6 a.regs d.val v fun regs => .next {a with pc, regs}

theorem assign_eq (a : Abs) (pc : Nat) (d : Reg) (v : Val) :
    a.assign pc d v = .next (a.setReg pc d v) := by
  unfold Abs.assign Abs.setReg
  cases Nat.beq d.val 0 <;> cases v <;> simp [force_eq,Trie.put_eq]

def Slot.toVal : Option Slot → Option Val
  | some (.num x) => some (.num x)
  | some .link => some .link
  | some .dirty => none
  | none => some .same
  | some (.part ..) => none

/-- Read `n` bytes. Only an aligned word can return the caller's address. -/
def Abs.fetch (a : Abs) (p n : Nat) : Option Val :=
  let slow := (gather a.mem p n).map Val.of
  if n = 4 ∧ p%4 = 0 then
    match a.mem.get (p/4) with
    | some .link => some .link
    | _ => slow
  else slow

def Abs.store (a : Abs) (pc p n : Nat) (v : Val) : Res :=
  if n = 4 ∧ p%4 = 0 then
    Trie.put 32 a.mem (p/4) v.slot fun mem => .next {a with pc, mem}
  else bif v.plain then .next {a with pc, mem := storeBytes a.mem p v n} else .bad

def Kind.check (al w : Nat) (k : Kind) (a : Abs) : Res :=
  match k with
  | .pure d x y f =>
    match a.reg x, a.reg y with
    | .num u, .num v => a.assign (mask (a.pc+w)) d (.num (mask (f a.pc u v)))
    | p, q => bif p.plain && q.plain then a.assign (mask (a.pc+w)) d .same else .bad
  | .move d x => a.assign (mask (a.pc+w)) d (a.reg x)
  | .jal d off =>
    force (unsigned (Int.ofNat a.pc + off)) fun t =>
    if t % al = 0 then a.assign t d (.num (mask (a.pc+w))) else .bad
  | .jalr d r off =>
    match a.reg r with
    | .num x =>
      force (unsigned (signed32 x + off) &&& 0xfffffffe) fun t =>
      if t % al = 0 then a.assign t d (.num (mask (a.pc+w))) else .bad
    | .link => if d = 0 ∧ off = 0 then .done a else .bad
    | _ => .bad
  | .br x y p off =>
    match a.reg x, a.reg y with
    | .num u, .num v =>
      if p u v then
        force (unsigned (Int.ofNat a.pc + off)) fun t =>
        if t % al = 0 then .next {a with pc := t} else .bad
      else force (mask (a.pc+w)) fun t => .next {a with pc := t}
    | u, v =>
      bif u.plain && v.plain then
        force (unsigned (Int.ofNat a.pc + off)) fun t =>
        if t % al = 0 then force (mask (a.pc+w)) fun q => .split {a with pc := q} {a with pc := t} else .bad
      else .bad
  | .lw d r off =>
    match a.reg r with
    | .num x =>
      force (unsigned (signed32 x + off)) fun p =>
      if p+4 ≤ a.size ∧ p+4 ≤ modulus then
        match a.fetch p 4 with
        | none => .bad
        | some (.num x) => a.assign (mask (a.pc+w)) d (.num (mask x))
        | some v => a.assign (mask (a.pc+w)) d v
      else .bad
    | _ => .bad
  | .load d r off n ext =>
    match a.reg r with
    | .num x =>
      force (unsigned (signed32 x + off)) fun p =>
      if p+n ≤ a.size ∧ p+n ≤ modulus then
        match gather a.mem p n with
        | none => .bad
        | some (some x) => a.assign (mask (a.pc+w)) d (.num (mask (ext x)))
        | some none => a.assign (mask (a.pc+w)) d .same
      else .bad
    | _ => .bad
  | .store r x off n =>
    match a.reg r with
    | .num u =>
      force (unsigned (signed32 u + off)) fun p =>
      if 0 < n ∧ p+n ≤ a.size ∧ p+n ≤ modulus then force (mask (a.pc+w)) fun pc => a.store pc p n (a.reg x) else .bad
    | _ => .bad
  | .other => .bad

/-! ### The same check, arranged for kernel evaluation

    Every state is built from evaluated parts, and arithmetic uses the `Nat`
    primitives of the kernel. `fast_eq` states that nothing else changes. -/

def add32 (x : Nat) : Int → Nat
  | .ofNat n => Nat.mod (Nat.add x n) 4294967296
  | .negSucc n =>
    bif Nat.blt n 4294967296 then Nat.mod (Nat.add x (Nat.sub 4294967295 n)) 4294967296
    else unsigned (signed32 x + .negSucc n)

theorem add32_eq (x : Nat) (i : Int) : add32 x i = unsigned (signed32 x + i) := by
  cases i with
  | ofNat n =>
    change (x+n) % 4294967296 = _
    unfold unsigned signed32 sext modulus
    simp only [Int.ofNat_eq_natCast, Int.natCast_pow]
    split <;> omega
  | negSucc n =>
    simp only [add32]
    cases h : Nat.blt n 4294967296 with
    | false => rfl
    | true =>
      have lt : n < 4294967296 := Nat.blt_eq.mp h
      change (x+(4294967295-n)) % 4294967296 = _
      unfold unsigned signed32 sext modulus
      simp only [Int.ofNat_eq_natCast, Int.natCast_pow]
      split <;> omega

theorem add32_pc (x : Nat) (i : Int) : add32 x i = unsigned (Int.ofNat x + i) := by
  rw [add32_eq]
  unfold unsigned signed32 sext modulus
  simp only [Int.ofNat_eq_natCast, Int.natCast_pow]
  split <;> omega

def step32 (x w : Nat) : Nat := Nat.mod (Nat.add x w) 4294967296
theorem step32_eq (x w : Nat) : step32 x w = mask (x+w) := rfl

def Abs.goto (a : Abs) (pc : Nat) : Res :=
  force pc fun pc => Abs.casesOn (motive := fun _ => Res) a fun _ size regs mem => .next ⟨pc,size,regs,mem⟩

theorem goto_eq (a : Abs) (pc : Nat) : a.goto pc = .next {a with pc} := by
  unfold Abs.goto; rw [force_eq]

def Abs.put (a : Abs) (pc : Nat) (d : Reg) (v : Val) : Res :=
  bif Nat.beq d.val 0 then a.goto pc else
  force pc fun pc => Abs.casesOn (motive := fun _ => Res) a fun _ size regs mem =>
    match v with
    | .num x => force x fun x => Trie.put 6 regs d.val (.num x) fun regs => .next ⟨pc,size,regs,mem⟩
    | v => Trie.put 6 regs d.val v fun regs => .next ⟨pc,size,regs,mem⟩

theorem put_assign (a : Abs) (pc : Nat) (d : Reg) (v : Val) : a.put pc d v = a.assign pc d v := by
  rw [assign_eq]
  unfold Abs.put Abs.setReg
  cases Nat.beq d.val 0 <;> cases v <;> simp [force_eq,goto_eq,Trie.put_eq]

def forceByte {β : Type} (o : Option Nat) (k : Option Nat → β) : β :=
  match o with
  | none => k none
  | some x => force x fun x => k (some x)

theorem forceByte_eq {β : Type} (o : Option Nat) (k : Option Nat → β) : forceByte o k = k o := by
  cases o <;> simp [forceByte,force_eq]

def forceSlot {β : Type} (s : Slot) (k : Slot → β) : β :=
  match s with
  | .num x => force x fun x => k (.num x)
  | .part a b c d => forceByte a fun a => forceByte b fun b => forceByte c fun c => forceByte d fun d => k (.part a b c d)
  | .link => k .link
  | .dirty => k .dirty

theorem forceSlot_eq {β : Type} (s : Slot) (k : Slot → β) : forceSlot s k = k s := by
  cases s <;> simp [forceSlot,force_eq,forceByte_eq]

def putBytes {β : Type} (m : Cells) (p : Nat) (v : Val) (n : Nat) (k : Cells → β) : β :=
  Nat.rec (motive := fun _ => (Cells → β) → β) (fun k => k m)
    (fun n go k => go fun m =>
      force (Nat.add p n) fun i =>
      force (Nat.div i 4) fun w =>
      forceSlot (Slot.patch (m.get w) (Nat.mod i 4) (v.octet n)) fun s => Trie.put 32 m w s k) n k

theorem putBytes_eq {β : Type} (m : Cells) (p : Nat) (v : Val) (n : Nat) (k : Cells → β) :
    putBytes m p v n k = k (storeBytes m p v n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    refine (ih _).trans ?_
    simp only [force_eq,forceSlot_eq,Trie.put_eq]
    rfl

def Abs.put4 (a : Abs) (pc p n : Nat) (v : Val) : Res :=
  Abs.casesOn (motive := fun _ => Res) a fun _ size regs mem =>
  bif Nat.beq n 4 && Nat.beq (Nat.mod p 4) 0 then
    forceSlot v.slot fun s => Trie.put 32 mem (Nat.div p 4) s fun mem => .next ⟨pc,size,regs,mem⟩
  else bif v.plain then putBytes mem p v n fun mem => .next ⟨pc,size,regs,mem⟩ else .bad

theorem put4_eq (a : Abs) (pc p n : Nat) (v : Val) : a.put4 pc p n v = a.store pc p n v := by
  unfold Abs.put4 Abs.store
  simp only [forceSlot_eq,Trie.put_eq,putBytes_eq]
  rw [show Nat.mod p 4 = p%4 from rfl, show Nat.div p 4 = p/4 from rfl]
  cases h : Nat.beq n 4 && Nat.beq (p%4) 0 with
  | true =>
    have h := Bool.and_eq_true_iff.mp h
    rw [ite_eq_left ⟨Nat.eq_of_beq_eq_true h.1,Nat.eq_of_beq_eq_true h.2⟩]; rfl
  | false =>
    rw [ite_eq_right]
    · rfl
    · rintro ⟨rfl,z⟩
      rw [z] at h
      contradiction

/-- An aligned word that is stored as one number needs no byte assembly. -/
def Abs.word (a : Abs) (p : Nat) : Option Val :=
  bif Nat.beq (Nat.mod p 4) 0 then
    match a.mem.get (Nat.div p 4) with
    | none => some .same
    | some (.num x) => some (.num (Nat.mod x 4294967296))
    | some .link => some .link
    | some .dirty => none
    | some (.part ..) => a.fetch p 4
  else a.fetch p 4

theorem word_eq (a : Abs) (p : Nat) : a.word p = a.fetch p 4 := by
  unfold Abs.word
  rw [show Nat.mod p 4 = p%4 from rfl, show Nat.div p 4 = p/4 from rfl]
  cases h : Nat.beq (p%4) 0 with
  | false => rfl
  | true =>
    have z := Nat.eq_of_beq_eq_true h
    have at' (k : Nat) (hk : k < 4) : view a.mem (p+k) = shown (a.mem.get (p/4)) k := by
      unfold view
      rw [show (p+k)/4 = p/4 by omega, show (p+k)%4 = k by omega]
      cases a.mem.get (p/4) <;> rfl
    have g : gather a.mem p 4 = gather a.mem p (0+1+1+1+1) := rfl
    simp only [Bool.cond_true]
    unfold Abs.fetch
    dsimp only
    rw [ite_eq_left ⟨rfl,z⟩, g]
    simp only [gather]
    rw [show p+0 = p from rfl] at *
    have a0 := at' 0 (by decide)
    have a1 := at' 1 (by decide)
    have a2 := at' 2 (by decide)
    have a3 := at' 3 (by decide)
    rw [show p+0 = p from rfl] at a0
    simp only [a0,a1,a2,a3]
    cases a.mem.get (p/4) with
    | none => rfl
    | some s =>
      cases s with
      | num x =>
        simp only [shown,Slot.view,Option.map_some,Val.of]
        congr 2
        change x % 4294967296 = _
        simp only [Nat.reducePow]
        omega
      | part => rfl
      | link => rfl
      | dirty => rfl

def Kind.fast (al w : Nat) (k : Kind) (a : Abs) : Res :=
  match k with
  | .pure d x y f =>
    match a.reg x, a.reg y with
    | .num u, .num v => a.put (step32 a.pc w) d (.num (Nat.mod (f a.pc u v) 4294967296))
    | p, q => bif p.plain && q.plain then a.put (step32 a.pc w) d .same else .bad
  | .move d x => a.put (step32 a.pc w) d (a.reg x)
  | .jal d off =>
    force (add32 a.pc off) fun t =>
    bif Nat.beq (Nat.mod t al) 0 then a.put t d (.num (step32 a.pc w)) else .bad
  | .jalr d r off =>
    match a.reg r with
    | .num x =>
      force (Nat.land (add32 x off) 0xfffffffe) fun t =>
      bif Nat.beq (Nat.mod t al) 0 then a.put t d (.num (step32 a.pc w)) else .bad
    | .link => if d = 0 ∧ off = 0 then .done a else .bad
    | _ => .bad
  | .br x y p off =>
    match a.reg x, a.reg y with
    | .num u, .num v =>
      bif p u v then force (add32 a.pc off) fun t => bif Nat.beq (Nat.mod t al) 0 then a.goto t else .bad
      else a.goto (step32 a.pc w)
    | u, v =>
      bif u.plain && v.plain then
        force (add32 a.pc off) fun t =>
        bif Nat.beq (Nat.mod t al) 0 then force (step32 a.pc w) fun q =>
          Abs.casesOn (motive := fun _ => Res) a fun _ size regs mem => .split ⟨q,size,regs,mem⟩ ⟨t,size,regs,mem⟩
        else .bad
      else .bad
  | .lw d r off =>
    match a.reg r with
    | .num x =>
      force (add32 x off) fun p =>
      bif Nat.ble (Nat.add p 4) a.size && Nat.ble (Nat.add p 4) 4294967296 then
        match a.word p with
        | none => .bad
        | some (.num x) => a.put (step32 a.pc w) d (.num (Nat.mod x 4294967296))
        | some v => a.put (step32 a.pc w) d v
      else .bad
    | _ => .bad
  | .load d r off n ext =>
    match a.reg r with
    | .num x =>
      force (add32 x off) fun p =>
      bif Nat.ble (Nat.add p n) a.size && Nat.ble (Nat.add p n) 4294967296 then
        match gather a.mem p n with
        | none => .bad
        | some (some x) => a.put (step32 a.pc w) d (.num (Nat.mod (ext x) 4294967296))
        | some none => a.put (step32 a.pc w) d .same
      else .bad
    | _ => .bad
  | .store r x off n =>
    match a.reg r with
    | .num u =>
      force (add32 u off) fun p =>
      bif Nat.blt 0 n && (Nat.ble (Nat.add p n) a.size && Nat.ble (Nat.add p n) 4294967296) then
        force (step32 a.pc w) fun pc => a.put4 pc p n (a.reg x)
      else .bad
    | _ => .bad
  | .other => .bad

theorem bif_ite {α : Type} {b : Bool} {p : Prop} [Decidable p] (e : b = true ↔ p) (x y : α) :
    (bif b then x else y) = if p then x else y := by
  cases b
  · rw [ite_eq_right (fun h => Bool.noConfusion (e.mpr h))]; rfl
  · rw [ite_eq_left (e.mp rfl)]; rfl

private theorem zero_iff (t al : Nat) : Nat.beq (Nat.mod t al) 0 = true ↔ t % al = 0 := beq_iff _ _

private theorem fits_iff (p n size : Nat) :
    (Nat.ble (Nat.add p n) size && Nat.ble (Nat.add p n) 4294967296) = true ↔ p+n ≤ size ∧ p+n ≤ modulus := by
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; rfl

private theorem same32 (x : Nat) (i : Int) : unsigned (Int.ofNat x + i) = unsigned (signed32 x + i) :=
  (add32_pc x i).symm.trans (add32_eq x i)

theorem fast_eq (al w : Nat) (k : Kind) (a : Abs) : k.fast al w a = k.check al w a := by
  cases k <;> simp only [Kind.fast,Kind.check,put_assign,force_eq,add32_eq,same32,step32_eq,word_eq,put4_eq,goto_eq]
  case pure d x y f =>
    cases a.reg x <;> cases a.reg y <;> rfl
  case jal => exact bif_ite (zero_iff _ _) _ _
  case jalr d r off =>
    cases a.reg r <;> simp only []
    exact bif_ite (zero_iff _ _) _ _
  case br x y p off =>
    have b (yes no : Res) : (bif Nat.beq (Nat.mod (unsigned (signed32 a.pc + off)) al) 0 then yes else no) =
        if unsigned (signed32 a.pc + off) % al = 0 then yes else no := bif_ite (zero_iff _ _) _ _
    cases a.reg x <;> cases a.reg y <;> simp only [b,Val.plain,Bool.and_true,Bool.and_false,Bool.cond_true,Bool.cond_false]
    exact bif_ite Iff.rfl _ _
  case lw d r off =>
    cases a.reg r <;> simp only []
    rw [bif_ite (fits_iff _ _ _)]; rfl
  case load d r off n ext =>
    cases a.reg r <;> simp only []
    rw [bif_ite (fits_iff _ _ _)]; rfl
  case store r x off n =>
    cases a.reg r <;> simp only []
    refine bif_ite ?_ _ _
    rw [Bool.and_eq_true, fits_iff, Nat.blt_eq]

theorem reg_set (a : Abs) (pc : Nat) (d r : Reg) (v : Val) :
    (a.setReg pc d v).reg r = if d = 0 then a.reg r else if r = d then v else a.reg r := by
  unfold Abs.setReg
  cases h : Nat.beq d.val 0
  · have dz : d ≠ 0 := by rintro rfl; contradiction
    rw [ite_eq_right dz]
    simp only [Bool.cond_false,Abs.reg]
    cases hr : Nat.beq r.val 0
    · rw [Bool.cond_false, Trie.get_set _ _ _ _ _ (by omega)]
      by_cases e : r = d
      · simp [e]
      · rw [ite_eq_right (fun x => e (Fin.ext x)), ite_eq_right e]; rfl
    · have rz : r = 0 := Fin.ext (Nat.eq_of_beq_eq_true hr)
      subst r
      rw [ite_eq_right (fun e => dz e.symm)]; rfl
  · have dz : d = 0 := Fin.ext (Nat.eq_of_beq_eq_true h)
    rw [ite_eq_left dz]; rfl

theorem read_write (s : State) (d r : Reg) (x : Nat) :
    read (write s d x) r = if d = 0 then read s r else if r = d then mask x else read s r := by
  unfold write
  by_cases h : d = 0
  · simp [h]
  · by_cases e : r = d
    · subst r; simpa [h,Machine.RiscV.read] using mask_mask x
    · simp [h,e,Machine.RiscV.read]

theorem Pair.assign {back : Nat} {a : Abs} {s t : State} (h : Pair back a s t) (pc p q : Nat)
    (d : Reg) {v : Val} {x y : Nat} (ok : v.Ok back (mask x) (mask y)) (e f : List Event)
    (sync : f.map outline = e.map outline) :
    Pair back (a.setReg pc d v)
      {write s d x with pc := p, events := s.events ++ e}
      {write t d y with pc := q, events := t.events ++ f} := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [write_halted,write_trap] using h.sl
  · simpa [write_halted,write_trap] using h.tl
  · intro r
    rw [reg_set]
    change Val.Ok back (read (write s d x) r) (read (write t d y) r) _
    rw [read_write, read_write]
    split
    · exact h.regs r
    split
    · exact ok
    · exact h.regs r
  · simp only [write_memory]
    unfold Abs.setReg
    cases Nat.beq d.val 0 <;> exact h.mem
  · simp [h.events,sync]

theorem Pair.goto {back : Nat} {a : Abs} {s t : State} (h : Pair back a s t) (pc p q : Nat) :
    Pair back {a with pc} {s with pc := p} {t with pc := q} :=
  ⟨h.sl,h.tl,h.regs,h.mem,h.events⟩

theorem Val.Ok.agree {back x y : Nat} {v : Val} (h : v.Ok back x y) (n : v.plain = true) : x = y := by
  cases v with
  | num => exact h.1.trans h.2.symm
  | same => exact h
  | link => contradiction
  | any => contradiction

theorem read_small (s : State) (r : Reg) : mask (Machine.RiscV.read s r) = Machine.RiscV.read s r :=
  read_mask s r

theorem Pair.fetch {back : Nat} {a : Abs} {s t : State} (h : Pair back a s t) {p n : Nat} {v : Val}
    (lim : p+n ≤ modulus) (eq : a.fetch p n = some v) :
    v.Ok back (Stride.fetch s.memory p n) (Stride.fetch t.memory p n) := by
  have slow {v : Val} (e : (gather a.mem p n).map Val.of = some v) :
      v.Ok back (Stride.fetch s.memory p n) (Stride.fetch t.memory p n) := by
    cases g : gather a.mem p n with
    | none => simp [g] at e
    | some u =>
      rw [g] at e
      cases e
      exact gather_ok h.mem n lim u g
  unfold Abs.fetch at eq
  dsimp only at eq
  split at eq
  next c =>
    split at eq
    next l =>
      cases eq
      have := h.mem.links _ l
      rw [show 4*(p/4) = p by omega] at this
      rw [c.1]
      exact this.2
    next => exact slow eq
  next => exact slow eq

/-- Both runs take the same step. -/
def Step (back al w : Nat) (k : Kind) (s t : State) (b : Abs) (p q : Nat) : Prop :=
  ∃ u v, k.act al w s = some u ∧ k.act al w t = some v ∧ Pair back b u v ∧ u.pc = p ∧ v.pc = q

theorem Pair.write {back al w : Nat} {k : Kind} {a b : Abs} {s t : State} (h : Pair back a s t)
    {pc p q : Nat} {d : Reg} {v : Val} {x y : Nat} (ok : v.Ok back (mask x) (mask y)) (e f : List Event)
    (sync : f.map outline = e.map outline) (res : a.assign pc d v = .next b)
    (hs : k.act al w s = some {Machine.RiscV.write s d x with pc := p, events := s.events ++ e})
    (ht : k.act al w t = some {Machine.RiscV.write t d y with pc := q, events := t.events ++ f})
    (ep : p = pc) (eq : q = pc) :
    Step back al w k s t b b.pc b.pc := by
  rw [assign_eq] at res
  cases res
  have pcs : (a.setReg pc d v).pc = pc := by unfold Abs.setReg; cases Nat.beq d.val 0 <;> rfl
  exact ⟨_,_,hs,ht,h.assign pc p q d ok e f sync,ep.trans pcs.symm,eq.trans pcs.symm⟩

theorem log_nil (s : State) (d : Reg) (x p : Nat) :
    ({write s d x with pc := p} : State) = {write s d x with pc := p, events := s.events ++ []} := by
  rw [List.append_nil]; simp only [← write_events s d x]

theorem check_next {back al w : Nat} {k : Kind} {a b : Abs} {s t : State} (h : Pair back a s t)
    (ps : s.pc = a.pc) (pt : t.pc = a.pc) (small : back < modulus)
    (ok : k.check al w a = .next b) : Step back al w k s t b b.pc b.pc := by
  cases k with
  | other => contradiction
  | pure d x y f =>
    have hx := h.regs x
    have hy := h.regs y
    have finish {v : Val} (ok : v.Ok back (mask (f s.pc (Machine.RiscV.read s x) (Machine.RiscV.read s y)))
        (mask (f t.pc (Machine.RiscV.read t x) (Machine.RiscV.read t y))))
        (res : a.assign (mask (a.pc+w)) d v = .next b) :
        Step back al w (.pure d x y f) s t b b.pc b.pc := by
      refine h.write ok [] [] rfl res ?_ ?_ rfl rfl
      · rw [← log_nil]; simp only [Kind.act,onward',write_pc,ps]
      · rw [← log_nil]; simp only [Kind.act,onward',write_pc,pt]
    simp only [Kind.check] at ok
    split at ok
    next u v eu ev =>
      rw [eu] at hx
      rw [ev] at hy
      refine finish ?_ ok
      rw [ps,pt,hx.1,hx.2,hy.1,hy.2]
      exact ⟨rfl,rfl⟩
    next =>
      cases c : (a.reg x).plain && (a.reg y).plain with
      | false => rw [c] at ok; contradiction
      | true =>
        rw [c] at ok
        obtain ⟨nx,ny⟩ := Bool.and_eq_true_iff.mp c
        refine finish (v := .same) ?_ ok
        rw [ps,pt,hx.agree nx, hy.agree ny]
        rfl
  | move d x =>
    refine h.write (x := Machine.RiscV.read s x) (y := Machine.RiscV.read t x) (p := mask (a.pc+w)) (q := mask (a.pc+w))
      ?_ [] [] rfl ok ?_ ?_ rfl rfl
    · rw [read_small,read_small]; exact h.regs x
    · rw [← log_nil]; simp only [Kind.act,onward',write_pc,ps]
    · rw [← log_nil]; simp only [Kind.act,onward',write_pc,pt]
  | jal d off =>
    simp only [Kind.check,force_eq] at ok
    split at ok
    next al0 =>
      refine h.write (x := s.pc+w) (y := t.pc+w) ?_ [] [] rfl ok ?_ ?_ rfl rfl
      · rw [ps,pt]; exact ⟨rfl,rfl⟩
      · rw [← log_nil]; simp only [Kind.act,ps]; rw [ite_eq_left al0]
      · rw [← log_nil]; simp only [Kind.act,pt]; rw [ite_eq_left al0]
    · contradiction
  | jalr d r off =>
    simp only [Kind.check,force_eq] at ok
    have hr := h.regs r
    split at ok
    next x ex =>
      rw [ex] at hr
      split at ok
      next al0 =>
        refine h.write (x := s.pc+w) (y := t.pc+w) ?_ [] [] rfl ok ?_ ?_ rfl rfl
        · rw [ps,pt]; exact ⟨rfl,rfl⟩
        · rw [← log_nil]; simp only [Kind.act,ps,hr.1]; rw [ite_eq_left al0]
        · rw [← log_nil]; simp only [Kind.act,pt,hr.2]; rw [ite_eq_left al0]
      · contradiction
    next => split at ok <;> contradiction
    next => contradiction
  | br x y p off =>
    simp only [Kind.check,force_eq] at ok
    have hx := h.regs x
    have hy := h.regs y
    split at ok
    next u v eu ev =>
      rw [eu] at hx
      rw [ev] at hy
      split at ok
      next c =>
        split at ok
        next al0 =>
          cases ok
          refine ⟨_,_,?_,?_,h.goto _ _ _,rfl,rfl⟩
          · simp only [Kind.act,ps,hx.1,hy.1]; rw [ite_eq_left c, ite_eq_left al0]
          · simp only [Kind.act,pt,hx.2,hy.2]; rw [ite_eq_left c, ite_eq_left al0]
        · contradiction
      next c =>
        cases ok
        refine ⟨_,_,?_,?_,h.goto _ _ _,rfl,rfl⟩
        · simp only [Kind.act,onward',ps,hx.1,hy.1]; rw [ite_eq_right c]
        · simp only [Kind.act,onward',pt,hx.2,hy.2]; rw [ite_eq_right c]
    next =>
      cases c : (a.reg x).plain && (a.reg y).plain with
      | false => rw [c] at ok; contradiction
      | true => rw [c] at ok; simp only [Bool.cond_true] at ok; split at ok <;> contradiction
  | lw d r off =>
    simp only [Kind.check,force_eq] at ok
    have hr := h.regs r
    split at ok
    next x ex =>
      rw [ex] at hr
      split at ok
      next fit =>
        have fs := And.intro (Nat.le_trans fit.1 h.mem.size) fit.2
        have ft := And.intro (show _ ≤ t.memory.length by rw [h.mem.length]; exact fs.1) fit.2
        have finish {v : Val} (good : v.Ok back
              (mask (Stride.fetch s.memory (unsigned (signed32 x + off)) 4))
              (mask (Stride.fetch t.memory (unsigned (signed32 x + off)) 4)))
            (res : a.assign (mask (a.pc+w)) d v = .next b) :
            Step back al w (.lw d r off) s t b b.pc b.pc := by
          refine h.write (p := mask (a.pc+w)) (q := mask (a.pc+w)) good [.load (unsigned (signed32 x + off)) 4]
            [.load (unsigned (signed32 x + off)) 4] rfl res ?_ ?_ rfl rfl
          · simp only [Kind.act,hr.1]; rw [ite_eq_left fs]; simp only [onward',write_pc,ps]
          · simp only [Kind.act,hr.2]; rw [ite_eq_left ft]; simp only [onward',write_pc,pt]
        split at ok
        · contradiction
        next z e =>
          have g := h.fetch fit.2 e
          exact finish (by rw [g.1,g.2]; exact ⟨rfl,rfl⟩) ok
        next v nn e =>
          have g := h.fetch fit.2 e
          refine finish ?_ ok
          cases v with
          | num z => exact absurd rfl (nn z)
          | same => exact congrArg mask g
          | link => rw [g.1,g.2]; exact ⟨rfl,Nat.mod_eq_of_lt small⟩
          | any => trivial
      · contradiction
    · contradiction
  | load d r off n ext =>
    simp only [Kind.check,force_eq] at ok
    have hr := h.regs r
    split at ok
    next x ex =>
      rw [ex] at hr
      split at ok
      next fit =>
        have fs := And.intro (Nat.le_trans fit.1 h.mem.size) fit.2
        have ft := And.intro (show _ ≤ t.memory.length by rw [h.mem.length]; exact fs.1) fit.2
        have finish {v : Val} (good : v.Ok back
              (mask (ext (Stride.fetch s.memory (unsigned (signed32 x + off)) n)))
              (mask (ext (Stride.fetch t.memory (unsigned (signed32 x + off)) n))))
            (res : a.assign (mask (a.pc+w)) d v = .next b) :
            Step back al w (.load d r off n ext) s t b b.pc b.pc := by
          refine h.write (p := mask (a.pc+w)) (q := mask (a.pc+w)) good [.load (unsigned (signed32 x + off)) n]
            [.load (unsigned (signed32 x + off)) n] rfl res ?_ ?_ rfl rfl
          · simp only [Kind.act,hr.1]; rw [ite_eq_left fs]; simp only [onward',write_pc,ps]
          · simp only [Kind.act,hr.2]; rw [ite_eq_left ft]; simp only [onward',write_pc,pt]
        split at ok
        · contradiction
        next z e =>
          have g := gather_ok h.mem n fit.2 _ e
          exact finish (by rw [g.1,g.2]; exact ⟨rfl,rfl⟩) ok
        next e =>
          have g := gather_ok h.mem n fit.2 _ e
          exact finish (v := .same) (congrArg (fun z => mask (ext z)) g) ok
      · contradiction
    · contradiction
  | store r x off n =>
    simp only [Kind.check,force_eq] at ok
    have hr := h.regs r
    have hx := h.regs x
    split at ok
    next u eu =>
      rw [eu] at hr
      split at ok
      next fit =>
        obtain ⟨pos,fit⟩ := fit
        have fs := And.intro (Nat.le_trans fit.1 h.mem.size) fit.2
        have ft := And.intro (show _ ≤ t.memory.length by rw [h.mem.length]; exact fs.1) fit.2
        have finish {m : Cells} (sets : Sets a.mem m (unsigned (signed32 u + off)) n (a.reg x)) :
            Step back al w (.store r x off n) s t {a with pc := mask (a.pc+w), mem := m} (mask (a.pc+w)) (mask (a.pc+w)) := by
          have es : (Kind.store r x off n).act al w s = some {onward' w s with
              memory := Stride.put s.memory (unsigned (signed32 u + off)) n (Machine.RiscV.read s x),
              events := s.events ++ [.store (unsigned (signed32 u + off)) n (Machine.RiscV.read s x)]} := by
            simp only [Kind.act,hr.1]; rw [ite_eq_left fs]
          have et : (Kind.store r x off n).act al w t = some {onward' w t with
              memory := Stride.put t.memory (unsigned (signed32 u + off)) n (Machine.RiscV.read t x),
              events := t.events ++ [.store (unsigned (signed32 u + off)) n (Machine.RiscV.read t x)]} := by
            simp only [Kind.act,hr.2]; rw [ite_eq_left ft]
          refine ⟨_,_,es,et,?_,?_,?_⟩
          · refine ⟨h.sl,h.tl,h.regs,h.mem.store sets fit hx small pos,?_⟩
            simp [h.events,outline]
          · simp only [onward',ps]
          · simp only [onward',pt]
        unfold Abs.store at ok
        split at ok
        next c =>
          rw [Trie.put_eq] at ok
          cases ok
          obtain ⟨rfl,al4⟩ := c
          exact finish (storeWord_sets _ _ _ al4 fit.2)
        next =>
          cases nl : (a.reg x).plain with
          | false => rw [nl] at ok; contradiction
          | true =>
            rw [nl] at ok
            cases ok
            exact finish (storeBytes_sets _ _ _ _ nl fit.2)
      · contradiction
    · contradiction

theorem check_split {back al w : Nat} {k : Kind} {a b c : Abs} {s t : State} (h : Pair back a s t)
    (ps : s.pc = a.pc) (pt : t.pc = a.pc) (ok : k.check al w a = .split b c) :
    Step back al w k s t b b.pc b.pc ∨ Step back al w k s t c c.pc c.pc := by
  have none (d v pc) (e : a.assign pc d v = .split b c) : False := by rw [assign_eq] at e; contradiction
  cases k with
  | br x y p off =>
    simp only [Kind.check,force_eq] at ok
    have hx := h.regs x
    have hy := h.regs y
    split at ok
    · split at ok
      · split at ok <;> contradiction
      · contradiction
    next =>
      cases pl : (a.reg x).plain && (a.reg y).plain with
      | false => rw [pl] at ok; contradiction
      | true =>
        rw [pl] at ok
        obtain ⟨nx,ny⟩ := Bool.and_eq_true_iff.mp pl
        simp only [Bool.cond_true] at ok
        split at ok
        next al0 =>
          cases ok
          have ex := hx.agree nx
          have ey := hy.agree ny
          by_cases z : p (Machine.RiscV.read s x) (Machine.RiscV.read s y) = true
          · right
            refine ⟨_,_,?_,?_,h.goto _ _ _,rfl,rfl⟩
            · simp only [Kind.act,ps]; rw [ite_eq_left z, ite_eq_left al0]
            · simp only [Kind.act,pt,← ex,← ey]; rw [ite_eq_left z, ite_eq_left al0]
          · left
            refine ⟨_,_,?_,?_,h.goto _ _ _,rfl,rfl⟩
            · simp only [Kind.act,onward',ps]; rw [ite_eq_right z]
            · simp only [Kind.act,onward',pt,← ex,← ey]; rw [ite_eq_right z]
        · contradiction
  | _ =>
    exfalso
    simp only [Kind.check,Abs.store,Trie.put_eq,force_eq] at ok
    first
      | contradiction
      | exact none _ _ _ ok
      | (repeat' split at ok
         all_goals first
           | contradiction
           | exact none _ _ _ ok
           | (revert ok; generalize Val.plain _ = z; intro ok; cases z <;> first | contradiction | exact none _ _ _ ok)
           | (revert ok; generalize (Val.plain _ && Val.plain _) = z; intro ok
              cases z <;> first | contradiction | exact none _ _ _ (by simpa using ok)))

theorem check_done {back al w : Nat} {k : Kind} {a b : Abs} {s t : State} (h : Pair back a s t)
    (small : back < modulus) (aligned : back % al = 0) (even : al = 2 ∨ al = 4)
    (ok : k.check al w a = .done b) : Step back al w k s t b 0 back := by
  have none (d v pc) (e : a.assign pc d v = .done b) : False := by rw [assign_eq] at e; contradiction
  cases k with
  | jalr d r off =>
    simp only [Kind.check,force_eq] at ok
    have hr := h.regs r
    split at ok
    next => split at ok
            · exact (none _ _ _ ok).elim
            · contradiction
    next e =>
      rw [e] at hr
      split at ok
      next c =>
        cases ok
        obtain ⟨rfl,rfl⟩ := c
        refine ⟨{s with pc := 0},{t with pc := back},?_,?_,h.goto a.pc 0 back,rfl,rfl⟩
        · simp only [Kind.act,hr.1]
          rw [show unsigned (signed32 0 + 0) = 0 from rfl, show 0 &&& 0xfffffffe = 0 from rfl, Nat.zero_mod, ite_eq_left rfl]; rfl
        · simp only [Kind.act,hr.2]
          rw [show unsigned (signed32 back + 0) = back from (add_zero back).trans (Nat.mod_eq_of_lt small), clear_low small (by rcases even with rfl | rfl <;> omega), ite_eq_left aligned]; rfl
      · contradiction
    · contradiction
  | _ =>
    exfalso
    simp only [Kind.check,Abs.store,Trie.put_eq,force_eq] at ok
    first
      | contradiction
      | exact none _ _ _ ok
      | (repeat' split at ok
         all_goals first
           | contradiction
           | exact none _ _ _ ok
           | (revert ok; generalize Val.plain _ = z; intro ok; cases z <;> first | contradiction | exact none _ _ _ ok)
           | (revert ok; generalize (Val.plain _ && Val.plain _) = z; intro ok
              cases z <;> first | contradiction | exact none _ _ _ (by simpa using ok) | (simp only [Bool.cond_true] at ok; split at ok <;> contradiction)))

/-! ### Programs -/

/-- An address with the width and decoded form of its instruction. -/
abbrev Entry := Nat × Nat × Instr

/-- A listing states what the original bytes execute at each address. -/
structure Listed (tick : Action) (c : Isa) (es : List Entry) : Prop where
  reads : ∀ {s : State} {w op}, (s.pc,w,op) ∈ es → c.Width w ∧ tick s = c.step w op s
  covers : ∀ {s u : State}, tick s = some u → ∃ w op, (s.pc,w,op) ∈ es

abbrev Table := Trie (Nat × Instr)

def index' : List Entry → Table → Table
  | [], t => t
  | (pc,e)::es, t => index' es (if pc < modulus then t.set 33 pc e else t)

def load {β : Type} : List Entry → Table → (Table → β) → β
  | [], t, k => k t
  | (pc,e)::es, t, k => if pc < modulus then t.put 33 pc e fun t => load es t k else load es t k

theorem load_eq {β : Type} (es : List Entry) (t : Table) (k : Table → β) :
    load es t k = k (index' es t) := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨pc,e⟩ := e
    simp only [load,index',Trie.put_eq]
    split <;> exact ih _

theorem index_mem (es : List Entry) (t : Table) (pc : Nat) (e : Nat × Instr)
    (h : (index' es t).get pc = some e) : (pc,e) ∈ es ∨ t.get pc = some e := by
  induction es generalizing t with
  | nil => exact Or.inr h
  | cons x es ih =>
    obtain ⟨q,x⟩ := x
    rcases ih _ h with a | a
    · exact Or.inl (List.mem_cons_of_mem _ a)
    · split at a
      next lt =>
        rw [Trie.get_set _ _ _ _ _ (by unfold modulus at lt; omega)] at a
        split at a
        next e => cases a; subst e; exact Or.inl (List.mem_cons_self ..)
        next => exact Or.inr a
      next => exact Or.inr a

def Val.joined (a b : Option Val) : Option Val :=
  match a, b with
  | none, none => none
  | _, _ => some ((a.getD .same).join (b.getD .same))

/-- One state that covers both. -/
def Abs.join (a b : Abs) : Abs where
  pc := a.pc
  size := min a.size b.size
  regs := Trie.zip Val.joined a.regs b.regs
  mem := Trie.zip Slot.join a.mem b.mem

theorem Pair.join {back : Nat} {a b : Abs} {s t : State} (h : Pair back a s t ∨ Pair back b s t) :
    Pair back (a.join b) s t := by
  refine ⟨h.elim Pair.sl Pair.sl,h.elim Pair.tl Pair.tl,?_,Mem.join (h.imp Pair.mem Pair.mem),
    h.elim Pair.events Pair.events⟩
  intro r
  have regs := h.imp (fun h => h.regs r) (fun h => h.regs r)
  unfold Abs.reg at regs ⊢
  simp only [Abs.join]
  cases e : Nat.beq r.val 0 with
  | true => rw [e] at regs; exact regs.elim id id
  | false =>
    rw [e] at regs
    simp only [Bool.cond_false] at regs ⊢
    rw [Trie.get_zip _ rfl]
    have j := Val.join_ok regs
    unfold Val.joined
    split
    next x y => rw [x,y] at j; exact j
    next => exact j

/-- Deeper calls go first, then lower addresses. Paths then meet again where
    the code joins. The order only affects cost. -/
def Abs.before (a b : Abs) : Bool :=
  match a.reg 2, b.reg 2 with
  | .num x, .num y => bif Nat.beq x y then Nat.blt a.pc b.pc else Nat.blt x y
  | _, _ => Nat.blt a.pc b.pc

def Abs.meets (a b : Abs) : Bool :=
  Nat.beq a.pc b.pc && match a.reg 2, b.reg 2 with
    | .num x, .num y => Nat.beq x y
    | _, _ => true

def place (a : Abs) : List Abs → List Abs
  | [] => [a]
  | b::bs => bif a.meets b then a.join b :: bs else bif a.before b then a::b::bs else b :: place a bs

theorem place_covers {back : Nat} {a c : Abs} {bs : List Abs} {s t : State} (m : c = a ∨ c ∈ bs)
    (h : Pair back c s t) : ∃ d ∈ place a bs, Pair back d s t ∧ d.pc = c.pc := by
  induction bs with
  | nil =>
    rcases m with rfl | m
    · exact ⟨c,List.mem_cons_self ..,h,rfl⟩
    · contradiction
  | cons b bs ih =>
    unfold place
    cases e : a.meets b with
    | true =>
      have pc : a.pc = b.pc := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp e).1
      rcases m with rfl | m
      · exact ⟨_,List.mem_cons_self ..,Pair.join (.inl h),rfl⟩
      · rcases List.mem_cons.mp m with rfl | m
        · exact ⟨_,List.mem_cons_self ..,Pair.join (.inr h),pc⟩
        · exact ⟨c,List.mem_cons_of_mem _ m,h,rfl⟩
    | false =>
      cases a.before b with
      | true =>
        rcases m with rfl | m
        · exact ⟨c,List.mem_cons_self ..,h,rfl⟩
        · exact ⟨c,List.mem_cons_of_mem _ m,h,rfl⟩
      | false =>
        have deeper (m : c = a ∨ c ∈ bs) : ∃ d ∈ b :: place a bs, Pair back d s t ∧ d.pc = c.pc := by
          obtain ⟨d,md,hd⟩ := ih m
          exact ⟨d,List.mem_cons_of_mem _ md,hd⟩
        rcases m with rfl | m
        · exact deeper (.inl rfl)
        · rcases List.mem_cons.mp m with rfl | m
          · exact ⟨c,List.mem_cons_self ..,h,rfl⟩
          · exact deeper (.inr m)

/-- Follow the caller's address on every open path until it is jumped to.
    The result lists the states after the return. -/
def follow (al : Nat) (table : Table) : Nat → List Abs → List Abs → Option (List Abs)
  | 0, _, _ => none
  | _+1, [], out => some out
  | n+1, a::rest, out =>
    if a.pc = 0 then none else
    match table.get a.pc with
    | none => none
    | some (w,op) =>
      match (kind op).check al w a with
      | .next b => follow al table n (place b rest) out
      | .split b c => follow al table n (place b (place c rest)) out
      | .done b => follow al table n rest (b::out)
      | .bad => none

/-- `follow` in the form that the kernel evaluates. -/
def run (al : Nat) (table : Table) (n : Nat) (pend out : List Abs) : Option (List Abs) :=
  Nat.rec (motive := fun _ => List Abs → List Abs → Option (List Abs)) (fun _ _ => none)
    (fun _ go pend out =>
      match pend with
      | [] => some out
      | a::rest =>
        bif Nat.beq a.pc 0 then none else
        match table.get a.pc with
        | none => none
        | some (w,op) =>
          match (kind op).fast al w a with
          | .next b => go (place b rest) out
          | .split b c => go (place b (place c rest)) out
          | .done b => go rest (b::out)
          | .bad => none) n pend out

theorem run_eq (al : Nat) (table : Table) (n : Nat) (pend out : List Abs) :
    run al table n pend out = follow al table n pend out := by
  induction n generalizing pend out with
  | zero => rfl
  | succ n ih =>
    have go : run al table (n+1) pend out = (match pend with
        | [] => some out
        | a::rest =>
          bif Nat.beq a.pc 0 then none else
          match table.get a.pc with
          | none => none
          | some (w,op) =>
            match (kind op).fast al w a with
            | .next b => run al table n (place b rest) out
            | .split b c => run al table n (place b (place c rest)) out
            | .done b => run al table n rest (b::out)
            | .bad => none) := rfl
    rw [go]
    simp only [ih,fast_eq]
    cases pend with
    | nil => rfl
    | cons a rest =>
      simp only [follow]
      exact bif_ite (beq_iff _ _) _ _

theorem follow_keeps {al : Nat} {table : Table} {n : Nat} {pend out res : List Abs}
    (ok : follow al table n pend out = some res) : ∀ b ∈ out, b ∈ res := by
  induction n generalizing pend out with
  | zero => contradiction
  | succ n ih =>
    cases pend with
    | nil => cases ok; exact fun _ m => m
    | cons a rest =>
      rw [follow] at ok
      repeat' split at ok
      all_goals first
        | contradiction
        | exact ih ok
        | exact fun b m => ih ok b (List.mem_cons_of_mem _ m)

/-- Both runs return, and some final state describes them. -/
def Ends (tick : Action) (back : Nat) (s t : State) (res : List Abs) : Prop :=
  ∃ k u v, ∃ b ∈ res, drive tick 0 k s = .returned u ∧ drive tick back k t = .returned v ∧ Pair back b u v

theorem follow_sound {tick : Action} {c : Isa} {es : List Entry} (listed : Listed tick c es)
    {back : Nat} (env : Caller tick c.align back) {n : Nat} {pend out res : List Abs}
    (ok : follow c.align (index' es .nil) n pend out = some res) :
    ∀ a ∈ pend, ∀ s t, Pair back a s t → s.pc = a.pc → t.pc = a.pc → Ends tick back s t res := by
  induction n generalizing pend out with
  | zero => contradiction
  | succ n ih =>
    cases pend with
    | nil => intro _ m; contradiction
    | cons a rest =>
      rw [follow] at ok
      split at ok
      · contradiction
      next nz =>
        split at ok
        · contradiction
        next w op found =>
          have mem : (a.pc,w,op) ∈ es := by
            rcases index_mem _ _ _ _ found with m | m
            · exact m
            · contradiction
          have one {s t u v : State} (h : Pair back a s t) (ps : s.pc = a.pc) (pt : t.pc = a.pc)
              (hu : (kind op).act c.align w s = some u)
              (hv : (kind op).act c.align w t = some v) (k : Nat) :
              drive tick 0 (k+1) s = drive tick 0 k u ∧ drive tick back (k+1) t = drive tick back k v := by
            obtain ⟨width,es'⟩ := listed.reads (ps ▸ mem)
            have et := (listed.reads (s := t) (pt ▸ mem)).2
            have liveS : (s.halted || s.trap.isSome) = false := by simp [h.sl.1,h.sl.2]
            have liveT : (t.halted || t.trap.isSome) = false := by simp [h.tl.1,h.tl.2]
            constructor
            · rw [drive,liveS,es',act_step c width h.sl.2 hu]
              simp [ps,nz]
            · exact stepAt env v liveT (et.trans (act_step c width h.tl.2 hv))
          have onto {b : Abs} {new : List Abs} {out : List Abs}
              (ok : follow c.align (index' es .nil) n new out = some res)
              {s t : State} (h : Pair back a s t) (ps : s.pc = a.pc) (pt : t.pc = a.pc)
              (cov : ∀ u v, Pair back b u v → ∃ d ∈ new, Pair back d u v ∧ d.pc = b.pc)
              (st : Step back c.align w (kind op) s t b b.pc b.pc) : Ends tick back s t res := by
            obtain ⟨u,v,hu,hv,p,pu,pv⟩ := st
            obtain ⟨d,md,hd,pc⟩ := cov u v p
            obtain ⟨k,x,y,z,mz,hx,hy,q⟩ := ih ok d md u v hd (pu.trans pc.symm) (pv.trans pc.symm)
            exact ⟨k+1,x,y,z,mz,(one h ps pt hu hv k).1.trans hx,(one h ps pt hu hv k).2.trans hy,q⟩
          split at ok
          next b e =>
            intro x mx s t h ps pt
            rcases List.mem_cons.mp mx with rfl | mx
            · exact onto ok h ps pt (fun _ _ q => place_covers (.inl rfl) q) (check_next h ps pt env.small e)
            · obtain ⟨d,md,hd,pc⟩ := place_covers (a := b) (.inr mx) h
              exact ih ok d md s t hd (ps.trans pc.symm) (pt.trans pc.symm)
          next b b' e =>
            have both (x : Abs) (mx : x = b ∨ x = b' ∨ x ∈ rest) (s t : State) (h : Pair back x s t) :
                ∃ d ∈ place b (place b' rest), Pair back d s t ∧ d.pc = x.pc := by
              rcases mx with rfl | mx
              · exact place_covers (.inl rfl) h
              · obtain ⟨d,md,hd,pc⟩ := place_covers (a := b') mx h
                obtain ⟨d',md',hd',pc'⟩ := place_covers (a := b) (.inr md) hd
                exact ⟨d',md',hd',pc'.trans pc⟩
            intro x mx s t h ps pt
            rcases List.mem_cons.mp mx with rfl | mx
            · rcases check_split h ps pt e with st | st
              · exact onto ok h ps pt (fun u v q => both b (.inl rfl) u v q) st
              · exact onto ok h ps pt (fun u v q => both b' (.inr (.inl rfl)) u v q) st
            · obtain ⟨d,md,hd,pc⟩ := both x (.inr (.inr mx)) s t h
              exact ih ok d md s t hd (ps.trans pc.symm) (pt.trans pc.symm)
          next b e =>
            intro x mx s t h ps pt
            rcases List.mem_cons.mp mx with rfl | mx
            · obtain ⟨u,v,hu,hv,p,pu,pv⟩ := check_done h env.small env.aligned
                (by unfold Isa.align; split <;> simp) e
              refine ⟨1,u,v,b,follow_keeps ok b (List.mem_cons_self ..),
                (one h ps pt hu hv 0).1.trans ?_,(one h ps pt hu hv 0).2.trans ?_,p⟩
              · simp [drive,p.sl.1,p.sl.2,pu]
              · simp [drive,p.tl.1,p.tl.2,pv]
            · exact ih ok x mx s t h ps pt
          · contradiction

/-! ### Entry states -/

def learn (m : Cells) (p : Nat) (v : Val) : Cells :=
  if p%4 = 0 then m.set 32 (p/4) v.slot else storeBytes m p v 4

theorem learn_sets (m : Cells) (p : Nat) (x : Nat) (small : p+4 ≤ modulus) :
    Sets m (learn m p (.num x)) p 4 (.num x) := by
  unfold learn
  split
  next al => exact storeWord_sets _ _ _ al small
  next => exact storeBytes_sets _ _ _ _ rfl small

def words : List (Nat × Nat) → Cells
  | [] => .nil
  | (p,x)::ws => if p+4 ≤ modulus then learn (words ws) p (.num x) else words ws

def arguments : List Nat → Nat → Trie Val
  | [], _ => ((Trie.nil.set 6 0 (.num 0)).set 6 1 .link)
  | x::xs, i => if i < 32 then (arguments xs (i+1)).set 6 i (.num x) else arguments xs (i+1)

/-- Registers and observed words of a public layout, with the caller's address in ra. -/
def start (pc : Nat) (l : Flow.Layout) : Abs where
  pc := pc
  size := l.size
  regs := (arguments l.args 10).set 6 2 (.num l.sp)
  mem := words l.words

private theorem four {a b c d : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    0 + a*1 + b*256 + c*65536 + d*16777216 < 4294967296 ∧
    (0 + a*1 + b*256 + c*65536 + d*16777216) / 1 % 256 = a ∧
    (0 + a*1 + b*256 + c*65536 + d*16777216) / 256 % 256 = b ∧
    (0 + a*1 + b*256 + c*65536 + d*16777216) / 65536 % 256 = c ∧
    (0 + a*1 + b*256 + c*65536 + d*16777216) / 16777216 % 256 = d :=
  ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem fetch_succ (m : List Byte) (p n : Nat) : Stride.fetch m p (n+1) =
    Stride.fetch m p n + ((m[mask (p+n)]?).getD 0).val * 256^n := by
  unfold Stride.fetch
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

private theorem fetch_four (m : List Byte) (p : Nat) :
    Stride.fetch m p 4 < 4294967296 ∧
    Stride.fetch m p 4 / 256^0 % 256 = ((m[mask (p+0)]?).getD 0).val ∧
    Stride.fetch m p 4 / 256^1 % 256 = ((m[mask (p+1)]?).getD 0).val ∧
    Stride.fetch m p 4 / 256^2 % 256 = ((m[mask (p+2)]?).getD 0).val ∧
    Stride.fetch m p 4 / 256^3 % 256 = ((m[mask (p+3)]?).getD 0).val := by
  rw [fetch_succ, fetch_succ, fetch_succ, fetch_succ, show Stride.fetch m p 0 = 0 from rfl,
    show 256^0 = 1 from rfl, show 256^1 = 256 from rfl, show 256^2 = 65536 from rfl,
    show 256^3 = 16777216 from rfl]
  exact four ((m[mask (p+0)]?).getD 0).isLt ((m[mask (p+1)]?).getD 0).isLt
    ((m[mask (p+2)]?).getD 0).isLt ((m[mask (p+3)]?).getD 0).isLt

theorem fetch_byte (m : List Byte) (p j : Nat) (small : p+4 ≤ modulus) (hj : j < 4) :
    Stride.fetch m p 4 / 256^j % 256 = ((m[p+j]?).getD 0).val := by
  have e (i : Nat) (hi : i < 4) : mask (p+i) = p+i := Nat.mod_eq_of_lt (by omega)
  have f := fetch_four m p
  have js : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases js with rfl | rfl | rfl | rfl
  · rw [f.2.1, e 0 (by decide)]
  · rw [f.2.2.1, e 1 (by decide)]
  · rw [f.2.2.2.1, e 2 (by decide)]
  · rw [f.2.2.2.2, e 3 (by decide)]

theorem fetch_lt (m : List Byte) (p : Nat) : Stride.fetch m p 4 < modulus := (fetch_four m p).1

theorem words_mem (back : Nat) (m : List Byte) (ps : List Nat) :
    Mem back (words (ps.map fun p => (p, mask (Stride.fetch m p 4)))) m.length m m := by
  have nolinks : ∀ ws w, (words ws).get w ≠ some .link := by
    intro ws
    induction ws with
    | nil => intro w h; contradiction
    | cons a ws ih =>
      obtain ⟨p,x⟩ := a
      intro w h
      simp only [words] at h
      split at h
      next lt =>
        rcases (learn_sets (words ws) p x lt).links w h with a | a
        · exact ih w a.1
        · exact Val.noConfusion a.2.2
      · exact ih w h
  refine ⟨Nat.le_refl _,rfl,?_,fun w h => absurd h (nolinks _ w)⟩
  induction ps with
  | nil => intro i; exact rfl
  | cons p ps ih =>
    intro i
    simp only [List.map_cons,words]
    split
    next lt =>
      have sets := learn_sets (words (ps.map fun p => (p, mask (Stride.fetch m p 4)))) p
        (mask (Stride.fetch m p 4)) lt
      by_cases inside : p ≤ i ∧ i < p+4
      · rcases sets.inside i inside.1 inside.2 with e | e
        · rw [e]; trivial
        · rw [e]
          refine ⟨?_,rfl⟩
          rw [mask, Nat.mod_eq_of_lt (fetch_lt ..), fetch_byte m p (i-p) lt (by omega),
            show p+(i-p) = i by omega]
      · rw [sets.outside i (by omega)]
        exact ih i
    next => exact ih i

theorem calledFrom_read (back : Nat) (s : State) (r : Reg) (small : back < modulus) :
    Machine.RiscV.read (calledFrom back s) r = if r = 1 then back else Machine.RiscV.read s r := by
  unfold calledFrom Machine.RiscV.read
  by_cases h : r = 1
  · subst r; simp [mask, Nat.mod_eq_of_lt small]
  · simp [h]

theorem start_pair {back : Nat} (small : back < modulus) (v : Flow.Values) (pc : Nat) (ps : List Nat)
    (link : v.get 1 = 0) :
    Pair back (start pc (Flow.Layout.observe ps v)) (v.atPC pc) (calledFrom back (v.atPC pc)) := by
  refine ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,?_,words_mem back v.ram ps,rfl⟩
  intro r
  rw [calledFrom_read _ _ _ small]
  change Val.Ok back (v.get r) (if r = 1 then back else v.get r) _
  have cases : ∀ r : Reg, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨
      r = 15 ∨ r = 16 ∨ r = 17 ∨
      ((start pc (Flow.Layout.observe ps v)).reg r = .same ∧ r ≠ 1) := by
    have all : ∀ (a b c d e f g h i : Nat) (r : Reg), r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 10 ∨ r = 11 ∨
        r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨
        (((arguments [a,b,c,d,e,f,g,h] 10).set 6 2 (.num i)).get r.val = none ∧ r ≠ 1 ∧ r ≠ 0) := by
      intro a b c d e f g h i r
      rcases r with ⟨r,lt⟩
      have : r < 32 := lt
      by_cases p : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17
      · rcases p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · iterate 11 right
        simp only [not_or] at p
        refine ⟨?_,?_,?_⟩
        · simp only [arguments]
          repeat rw [ite_eq_left (by decide)]
          repeat rw [Trie.get_set _ _ _ _ _ (by decide), ite_eq_right (by omega)]
          rfl
        · exact fun e => p.2.1 (congrArg Fin.val e)
        · exact fun e => p.1 (congrArg Fin.val e)
    intro r
    have a := all (mask (v.regs 10)) (mask (v.regs 11)) (mask (v.regs 12)) (mask (v.regs 13))
      (mask (v.regs 14)) (mask (v.regs 15)) (mask (v.regs 16)) (mask (v.regs 17)) (mask (v.regs 2)) r
    rcases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | a
    all_goals try (simp; done)
    iterate 11 right
    refine ⟨?_,a.2.1⟩
    unfold Abs.reg
    have nz : Nat.beq r.val 0 = false := by
      apply Bool.eq_false_iff.mpr
      exact fun e => a.2.2 (Fin.ext (Nat.eq_of_beq_eq_true e))
    rw [nz, Bool.cond_false]
    change (((arguments _ 10).set 6 2 _).get r.val).getD _ = _
    exact congrArg (·.getD .same) a.1
  rcases cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨e,ne⟩
  · exact ⟨rfl,rfl⟩
  · exact ⟨link,rfl⟩
  all_goals first
    | (rw [e, ite_eq_right ne]; rfl)
    | exact ⟨rfl,rfl⟩

end
end RV2Lean.Return
