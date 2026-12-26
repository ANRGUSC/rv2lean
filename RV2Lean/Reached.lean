import RV2Lean.Compressed

/-! RV32IMC code at the original addresses that an entry can reach. The other
    bytes of the file are not decoded. A fetch outside the listed addresses
    has no transition, so `drive` stops there with `Outcome.outside`.

    The list comes from an untrusted search. `Closed` checks that every direct
    successor of a listed instruction is listed too, and names each JALR whose
    target depends on a register. That JALR runs with the target it computes. -/
open Machine.RiscV
namespace RV2Lean.C.Reached

/-- One instruction: its address, the word in the file, its length and a
    proposed decoding. The reference machine never looks at the last two. -/
structure Row where
  pc : Nat
  word : Nat
  width : Nat
  op : Instr

/-- Consecutive rows. The bounds only speed up the search. -/
structure Run where
  first : Nat
  last : Nat
  rows : List Row

abbrev Code := List Run

def Run.find (r : Run) (pc : Nat) : Option Row :=
  if r.first ≤ pc ∧ pc ≤ r.last then r.rows.find? (·.pc = pc) else none

def find (code : Code) (pc : Nat) : Option Row :=
  if pc < modulus ∧ pc % 2 = 0 then code.findSome? (·.find pc) else none

def byte (w i : Nat) : Byte := ⟨w / 256^i % 256, Nat.mod_lt _ (by decide)⟩

/-- The little-endian bytes of a word, two or four as its low bits say. -/
def packet (w : Nat) : Packet :=
  if w % 4 = 3 then .full (byte w 0, byte w 1, byte w 2, byte w 3) else .half (byte w 0) (byte w 1)

/-- The reference transition decodes the bytes at the PC. -/
def machine (code : Code) (s : State) : Option State := do
  let r ← find code s.pc
  let (w,i) ← unpack (packet r.word)
  execute w i s

/-- The lifted transition uses the checked decoding. -/
def dispatch (code : Code) (s : State) : Option State := do
  let r ← find code s.pc
  execute r.width r.op s

def Run.decoded (r : Run) : Bool :=
  r.rows.all fun x => decide (unpack (packet x.word) = some (x.width,x.op))

def Decoded (code : Code) : Prop := code.all Run.decoded = true
instance (code : Code) : Decidable (Decoded code) := inferInstanceAs (Decidable (_ = _))

theorem find_mem {code : Code} {pc : Nat} {r : Row} (h : find code pc = some r) :
    ∃ run ∈ code, r ∈ run.rows ∧ r.pc = pc := by
  unfold find at h
  split at h
  next =>
    obtain ⟨run,mem,found⟩ := List.exists_of_findSome?_eq_some h
    unfold Run.find at found
    split at found
    next => exact ⟨run,mem,List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩
    · contradiction
  · contradiction

theorem specialize {code : Code} (h : Decoded code) : machine code = dispatch code := by
  funext s
  unfold machine dispatch
  cases found : find code s.pc with
  | none => rfl
  | some r =>
    obtain ⟨run,mem,inRun,_⟩ := find_mem found
    have ok := List.all_eq_true.mp (List.all_eq_true.mp h run mem) r inRun
    simp [of_decide_eq_true ok]

/-! ### Full images -/

/-- Instruction memory. `none` marks an address without code. -/
abbrev Rom := Nat → Option Byte

def romPacket (rom : Rom) (pc : Nat) : Option Packet := do
  let a ← rom pc
  let b ← rom (pc+1)
  if a.val % 4 = 3 then
    let c ← rom (pc+2)
    let d ← rom (pc+3)
    some (.full (a,b,c,d))
  else some (.half a b)

deriving instance DecidableEq for Packet

/-- The same instruction semantics over a whole byte image, at every halfword. -/
def full (rom : Rom) (s : State) : Option State :=
  if s.pc < modulus ∧ s.pc % 2 = 0 then do
    let p ← romPacket rom s.pc
    let (w,i) ← unpack p
    execute w i s
  else none

/-- The image holds the listed words. Nothing is assumed about its other bytes. -/
def Loaded (code : Code) (rom : Rom) : Prop :=
  ∀ run ∈ code, ∀ r ∈ run.rows, romPacket rom r.pc = some (packet r.word)

def checkLoad (code : Code) (rom : Rom) : Bool :=
  code.all fun run => run.rows.all fun r => decide (romPacket rom r.pc = some (packet r.word))

theorem Loaded.of_check {code : Code} {rom : Rom} (h : checkLoad code rom = true) : Loaded code rom :=
  fun run mem r inRun => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h run mem) r inRun)

theorem Loaded.step {code : Code} {rom : Rom} (h : Loaded code rom) {s t : State}
    (hs : machine code s = some t) : full rom s = some t := by
  unfold machine at hs
  cases found : find code s.pc with
  | none => simp [found] at hs
  | some r =>
    obtain ⟨run,mem,inRun,at_⟩ := find_mem found
    have bytes := h run mem r inRun
    have guard : s.pc < modulus ∧ s.pc % 2 = 0 := by
      unfold find at found
      split at found
      next g => exact g
      · contradiction
    unfold full
    rw [ite_eq_left guard, ← at_, bytes]
    simpa [found] using hs

/-- An execution that returns in the reached code returns in every image with these words. -/
theorem Loaded.returned {code : Code} {rom : Rom} (h : Loaded code rom) {s t : State} {n stop : Nat}
    (run : drive (machine code) stop n s = .returned t) : drive (full rom) stop n s = .returned t := by
  induction n generalizing s with
  | zero => exact run
  | succ n ih =>
    rw [drive] at run ⊢
    split at run
    · contradiction
    next healthy =>
      rw [ite_eq_right healthy]
      split at run
      next done => rw [ite_eq_left done]; exact run
      next more =>
        rw [ite_eq_right more]
        cases hs : machine code s with
        | none => simp [hs] at run
        | some u =>
          rw [h.step hs]
          exact ih (by simpa [hs] using run)

/-! ### Transfers -/

/-- What the search found. `targets` are the addresses that a register may hold
    at a site. They are candidates, not an assumption about the program. -/
structure Transfers where
  pairs : List (Nat × Nat)          -- JALR after its AUIPC, and the destination
  sites : List (Nat × List Nat)     -- register-indirect JALR, and its candidates
  stops : List Nat                  -- traps, left out of the code

/-- One bit for each listed halfword address. -/
def Run.bits (base : Nat) (r : Run) : Nat :=
  r.rows.foldr (fun x b => 1 <<< (x.pc-base) ||| b) 0

def bits (base : Nat) (code : Code) : Nat := code.foldr (fun r b => r.bits base ||| b) 0

def isReturn : Instr → Bool
  | .jalr d r i => decide (d = 0 ∧ (r = 1 ∨ r = 5) ∧ i = 0)
  | _ => false

/-- The addresses that follow without looking at a register. A call also needs its return point. -/
def Row.direct (r : Row) : List Nat :=
  match r.op with
  | .jal d i => unsigned (Int.ofNat r.pc + i) :: if d = 0 then [] else [mask (r.pc+r.width)]
  | .jalr d _ _ => if d = 0 then [] else [mask (r.pc+r.width)]
  | .beq _ _ i | .bne _ _ i | .blt _ _ i | .bge _ _ i | .bltu _ _ i | .bgeu _ _ i =>
      [unsigned (Int.ofNat r.pc + i), mask (r.pc+r.width)]
  | _ => [mask (r.pc+r.width)]

/-- `known` holds the bits of the listed addresses. The base keeps the number short. -/
def listed (base known pc : Nat) : Bool := decide (base ≤ pc) && known.testBit (pc-base)

def pairOk (code : Code) (jump dest : Nat) : Bool :=
  decide (4 ≤ jump) &&
  match find code (jump-4), find code jump with
  | some a, some j =>
    match a.op, j.op with
    | .auipc d imm, .jalr _ r off =>
      decide (d = r ∧ r ≠ 0 ∧ a.width = 4 ∧
        unsigned (signed32 (mask (a.pc+imm*4096)) + off) &&& 0xfffffffe = dest)
    | _, _ => false
  | _, _ => false

structure Closed (code : Code) (t : Transfers) (base known : Nat) : Prop where
  covered : bits base code = known
  low : (code.all fun run => run.rows.all fun r => decide (base ≤ r.pc)) = true
  direct : (code.all fun run => run.rows.all fun r =>
    r.direct.all fun pc => listed base known pc || t.stops.contains pc) = true
  /-- No JALR is left out: it is a return, follows its AUIPC or is a named site. -/
  jumps : (code.all fun run => run.rows.all fun r =>
    match r.op with
    | .jalr .. => isReturn r.op || (t.pairs.map Prod.fst).contains r.pc ||
        (t.sites.map Prod.fst).contains r.pc
    | _ => true) = true
  pairs : (t.pairs.all fun p => pairOk code p.1 p.2 && listed base known p.2) = true
  sites : (t.sites.all fun s => !s.2.isEmpty &&
    s.2.all fun pc => listed base known pc || t.stops.contains pc) = true

/-- `pc` starts an instruction of the reached code. -/
def Listed (code : Code) (pc : Nat) : Prop := ∃ run ∈ code, ∃ r ∈ run.rows, r.pc = pc

private theorem shift_bit {a b : Nat} (h : (1 <<< a).testBit b = true) : a = b := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
  simpa using h

theorem listed_sound {code : Code} {base known pc : Nat} (eq : bits base code = known)
    (h : listed base known pc = true) (low : ∀ run ∈ code, ∀ r ∈ run.rows, base ≤ r.pc) :
    Listed code pc := by
  subst eq
  simp only [listed,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨le,bit⟩ := h
  induction code with
  | nil => simp [bits] at bit
  | cons run code ih =>
    simp only [bits,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with here | later
    · suffices g : ∀ rows : List Row, (∀ r ∈ rows, base ≤ r.pc) →
          (rows.foldr (fun x b => 1 <<< (x.pc-base) ||| b) 0).testBit (pc-base) = true →
          ∃ r ∈ rows, r.pc = pc by
        obtain ⟨r,mem,e⟩ := g run.rows (low run (.head _)) here
        exact ⟨run,.head _,r,mem,e⟩
      intro rows
      induction rows with
      | nil => simp
      | cons r rows more =>
        intro lo b
        simp only [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at b
        rcases b with b | b
        · have e := shift_bit b
          have := lo r (.head _)
          exact ⟨r,.head _,by omega⟩
        · obtain ⟨x,mem,e⟩ := more (fun x m => lo x (.tail _ m)) b
          exact ⟨x,.tail _ mem,e⟩
    · obtain ⟨x,mem,rest⟩ := ih (fun x m => low x (.tail _ m)) later
      exact ⟨x,.tail _ mem,rest⟩

theorem write_pc (s : State) (d : Reg) (x : Nat) : (write s d x).pc = s.pc := by
  unfold write; split <;> rfl
theorem write_trap (s : State) (d : Reg) (x : Nat) : (write s d x).trap = s.trap := by
  unfold write; split <;> rfl
theorem write_memory (s : State) (d : Reg) (x : Nat) : (write s d x).memory = s.memory := by
  unfold write; split <;> rfl

theorem even_target (x : Nat) : (x &&& 0xfffffffe) % 2 = 0 := by
  have h := Nat.testBit_and x 0xfffffffe 0
  simp only [Nat.testBit_zero] at h
  simp only [show ¬ (0xfffffffe % 2 = 1) by decide,decide_false,Bool.and_false,decide_eq_false_iff_not] at h
  omega

private theorem load_pc {s t : State} {a n : Nat} {d : Reg} {f : Nat → Nat}
    (h : loadResult s a n (fun x => next (write s d (f x))) = some t) (ok : t.trap = none) :
    t.pc = mask (s.pc+4) := by
  unfold loadResult at h
  cases h
  revert ok
  split <;> intro ok
  · simp [next,write_pc]
  · simp [trapState] at ok

private theorem store_pc {s t : State} {a n v : Nat}
    (h : storeResult s a n v = some t) (ok : t.trap = none) : t.pc = mask (s.pc+4) := by
  unfold storeResult storeLE at h
  cases h
  revert ok
  split <;> intro ok
  next e =>
    split at e
    · cases e; rfl
    · contradiction
  · simp [trapState] at ok

private theorem data_pc {s t : State} {w : Nat} {o : Option State}
    (h : data w s o = some t) (ok : t.trap = none)
    (four : ∀ u, o = some u → u.trap = none → u.pc = mask (s.pc+4)) : t.pc = mask (s.pc+w) := by
  unfold data at h
  split at h
  next e => rw [e]; exact four t h ok
  next =>
    cases o with
    | none => contradiction
    | some u =>
      simp only [Option.map_some,Option.some.injEq] at h
      split at h
      next bad => subst h; simp [ok] at bad
      next => subst h; rfl

private theorem choose_pc {s t : State} {w : Nat} {d : Int} {p : Prop} [Decidable p]
    (h : choose s w d p = some t) :
    t.pc = unsigned (Int.ofNat s.pc + d) ∨ t.pc = mask (s.pc+w) := by
  unfold choose at h
  cases h
  split
  · exact .inl rfl
  · exact .inr rfl

/-- Without a trap, an instruction other than JALR goes to one of its direct successors. -/
theorem execute_direct {r : Row} {s t : State} (here : s.pc = r.pc)
    (hs : execute r.width r.op s = some t) (ok : t.trap = none)
    (still : ∀ d a i, r.op ≠ .jalr d a i) : t.pc ∈ r.direct := by
  obtain ⟨pc,word,width,op⟩ := r
  dsimp only at here hs still ⊢
  subst here
  cases op
  case jalr d a i => exact absurd rfl (still d a i)
  case jal d i =>
    simp only [execute,jumpTo] at hs
    cases hs
    revert ok
    split <;> intro ok
    · simp [Row.direct]
    · simp [trapState] at ok
  case beq | bne | blt | bge | bltu | bgeu =>
    simpa [Row.direct] using choose_pc hs
  all_goals
    simp only [Row.direct,List.mem_singleton]
    refine data_pc hs ok ?_
    intro u hu healthy
    first
    | exact load_pc hu healthy
    | exact store_pc hu healthy
    | (cases hu; simp [next,write_pc]; done)
    | (cases hu; simp [trapState] at healthy; done)
    | (simp only [exec] at hu
       split at hu <;> (cases hu; simp [next,write_pc]))

/-- JALR takes the target its register holds. It never traps, since bit 0 is cleared. -/
theorem indirect {code : Code} {s : State} {r : Row} {d a : Reg} {i : Int}
    (found : find code s.pc = some r) (op : r.op = .jalr d a i) :
    dispatch code s = some {write s d (s.pc+r.width) with pc := addr s a i &&& 0xfffffffe} := by
  simp [dispatch,found,op,execute,jumpTo,even_target]

/-- Control outside the reached code stops the run. It is not assumed away. -/
theorem outside {code : Code} {s : State} {stop n : Nat} (healthy : (s.halted || s.trap.isSome) = false)
    (more : s.pc ≠ stop) (gone : find code s.pc = none) :
    drive (dispatch code) stop (n+1) s = .outside s := by
  simp only [drive,dispatch,gone]
  rw [healthy, ite_eq_right more]
  rfl

/-- Every step that does not trap ends in the listed code or at a named stop, unless the
    instruction is a return, the second half of a direct pair or a named indirect site. -/
theorem Closed.step {code : Code} {t : Transfers} {base known : Nat} (c : Closed code t base known)
    {s u : State} (hs : dispatch code s = some u) (ok : u.trap = none) :
    Listed code u.pc ∨ u.pc ∈ t.stops ∨
      ∃ r, find code s.pc = some r ∧ (isReturn r.op = true ∨
        s.pc ∈ t.pairs.map Prod.fst ∨ s.pc ∈ t.sites.map Prod.fst) := by
  unfold dispatch at hs
  cases found : find code s.pc with
  | none => simp [found] at hs
  | some r =>
    simp only [found,bind,Option.bind_some] at hs
    obtain ⟨run,mem,inRun,here⟩ := find_mem found
    by_cases still : ∀ d a i, r.op ≠ .jalr d a i
    · have next := execute_direct here.symm hs ok still
      have all := List.all_eq_true.mp (List.all_eq_true.mp c.direct run mem) r inRun
      have one := List.all_eq_true.mp all _ next
      simp only [Bool.or_eq_true,List.contains_iff_mem] at one
      rcases one with one | one
      · left
        refine listed_sound c.covered one ?_
        intro x hx y hy
        exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp c.low x hx) y hy)
      · exact .inr (.inl one)
    · simp only [Classical.not_forall,Classical.not_not] at still
      obtain ⟨d,a,i,op⟩ := still
      have one := List.all_eq_true.mp (List.all_eq_true.mp c.jumps run mem) r inRun
      simp only [op,Bool.or_eq_true,List.contains_iff_mem] at one
      right; right
      refine ⟨r,rfl,?_⟩
      rw [op,← here]
      rcases one with (one | one) | one
      · exact .inl one
      · exact .inr (.inl one)
      · exact .inr (.inr one)

/-- AUIPC followed by JALR through the same register is a direct transfer, whatever the state. -/
theorem pair {code : Code} {jump dest : Nat} (h : pairOk code jump dest = true) {s : State}
    (here : s.pc = jump-4) : ∃ u v, dispatch code s = some u ∧ dispatch code u = some v ∧
      v.pc = dest ∧ v.memory = s.memory ∧ v.events = s.events ∧ v.trap = s.trap ∧ v.halted = s.halted := by
  unfold pairOk at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨le,h⟩ := h
  split at h
  next a j ha hj =>
    split at h
    next d imm e r off opA opJ =>
      simp only [decide_eq_true_eq] at h
      obtain ⟨rfl,nz,w,eq⟩ := h
      obtain ⟨_,_,_,pcA⟩ := find_mem ha
      have small : jump < modulus := by
        unfold find at hj
        split at hj
        next g => exact g.1
        · contradiction
      have stepA : dispatch code s = some (next (write s d (s.pc+imm*4096))) := by
        simp [dispatch,here,ha,opA,w,execute,data,exec]
      have pcU : (next (write s d (s.pc+imm*4096))).pc = jump := by
        simp only [next,write_pc,here,mask]
        rw [show jump-4+4 = jump by omega, Nat.mod_eq_of_lt small]
      refine ⟨_,_,stepA,indirect (by rw [pcU]; exact hj) opJ,?_,?_,?_,?_,?_⟩
      · rw [← eq]
        congr 1
        simp only [addr]
        congr 3
        simp only [write,ite_eq_right nz,next,pcA,here]
        simp only [Machine.RiscV.read,ite_eq_right nz]
        simp [mask]
      all_goals (simp only [next,write]; repeat' split) <;> rfl
    · contradiction
  · contradiction

end RV2Lean.C.Reached
