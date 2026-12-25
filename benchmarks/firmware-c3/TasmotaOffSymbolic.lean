import TasmotaOffCommand

/-!
Sound symbolic execution engine for RV32IMC Tasmota proofs on arbitrary C3 boards.

A symbolic state tracks:
- `pc` as either a concrete address or a symbolic return token,
- 32 registers in a depth-5 binary tree (`RegTree SVal`) for O(1) kernel reduction,
- a sparse byte memory cache (`mem`) and written-byte overlay (`dirty`).

Soundness (`symRun_sound`) transfers any kernel-checked symbolic trace to EVERY
`C3.Board` satisfying the initial register/byte/mapping assumptions, preserving
every unwritten byte of memory (`frame`) and leaving `io` unchanged.
-/
namespace TasmotaOff.Symbolic
open RV2Lean Machine.RiscV Tasmota

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- Symbolic 32-bit register value. -/
inductive SVal where
  | lit (v : Nat)
  | sym (id : Nat)
  | unk
  deriving DecidableEq, Repr

/-- Symbolic byte value (supports round-tripping 32-bit symbolic register spills). -/
inductive SByte where
  | lit (b : Byte)
  | sym (id : Nat) (lane : Fin 4)
  | unk
  deriving DecidableEq, Repr

/-- Symbolic program counter. -/
inductive SPC where
  | lit (pc : Nat)
  | sym (id : Nat)
  deriving DecidableEq, Repr

def byteOf (v : Nat) (lane : Fin 4) : Byte :=
  C3.tx (v / 256 ^ lane.val)

def SVal.ok (env : Nat → Nat) (v : Nat) : SVal → Prop
  | .lit x => v = mask x
  | .sym id => v = mask (env id)
  | .unk => True

def SByte.ok (env : Nat → Nat) (b : Byte) : SByte → Prop
  | .lit x => b = x
  | .sym id lane => b = byteOf (mask (env id)) lane
  | .unk => True

def SPC.ok (env : Nat → Nat) (pc : Nat) : SPC → Prop
  | .lit p => pc = p
  | .sym id => pc = mask (env id)

/-- Depth-5 binary tree storing 32 register entries for fast O(1) kernel updates. -/
structure Pair (α : Type) where
  fst : α
  snd : α
  deriving DecidableEq, Repr

abbrev R2 (α : Type) := Pair α
abbrev R4 (α : Type) := Pair (R2 α)
abbrev R8 (α : Type) := Pair (R4 α)
abbrev R16 (α : Type) := Pair (R8 α)
abbrev RegTree (α : Type) := Pair (R16 α)

def Pair.get {α} (p : Pair α) (b : Bool) : α := if b then p.snd else p.fst
def Pair.set {α} (p : Pair α) (b : Bool) (v : α) : Pair α :=
  if b then {p with snd := v} else {p with fst := v}

theorem Pair.get_set {α} (p : Pair α) (b c : Bool) (v : α) :
    (p.set b v).get c = if b = c then v else p.get c := by
  cases b <;> cases c <;> rfl

def RegTree.get {α} (t : RegTree α) (r : Reg) : α :=
  let n := r.val
  let t3 := Pair.get t (n / 16 % 2 == 1)
  let t2 := Pair.get t3 (n / 8 % 2 == 1)
  let t1 := Pair.get t2 (n / 4 % 2 == 1)
  let t0 := Pair.get t1 (n / 2 % 2 == 1)
  Pair.get t0 (n % 2 == 1)

def RegTree.set {α} (t : RegTree α) (r : Reg) (v : α) : RegTree α :=
  let n := r.val
  let b4 := n / 16 % 2 == 1
  let b3 := n / 8 % 2 == 1
  let b2 := n / 4 % 2 == 1
  let b1 := n / 2 % 2 == 1
  let b0 := n % 2 == 1
  let t3 := Pair.get t b4
  let t2 := Pair.get t3 b3
  let t1 := Pair.get t2 b2
  let t0 := Pair.get t1 b1
  Pair.set t b4 (Pair.set t3 b3 (Pair.set t2 b2 (Pair.set t1 b1 (Pair.set t0 b0 v))))

private theorem eq_of_five_bits {a b : Nat} (ha : a < 32) (hb : b < 32)
    (h4 : (a / 16 % 2 == 1) = (b / 16 % 2 == 1))
    (h3 : (a / 8 % 2 == 1) = (b / 8 % 2 == 1))
    (h2 : (a / 4 % 2 == 1) = (b / 4 % 2 == 1))
    (h1 : (a / 2 % 2 == 1) = (b / 2 % 2 == 1))
    (h0 : (a % 2 == 1) = (b % 2 == 1)) : a = b := by
  have bitEq : ∀ x y, (x % 2 == 1) = (y % 2 == 1) → x % 2 = y % 2 := by
    intro x y h
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp_all
  have e4 := bitEq _ _ h4
  have e3 := bitEq _ _ h3
  have e2 := bitEq _ _ h2
  have e1 := bitEq _ _ h1
  have e0 := bitEq _ _ h0
  omega

theorem RegTree.get_set {α} (t : RegTree α) (r q : Reg) (v : α) :
    (t.set r v).get q = if r = q then v else t.get q := by
  have hr : r.val < 32 := r.isLt
  have hq : q.val < 32 := q.isLt
  unfold RegTree.get RegTree.set
  dsimp only
  rw [Pair.get_set]
  by_cases h4 : (r.val / 16 % 2 == 1) = (q.val / 16 % 2 == 1)
  · rw [ite_eq_left h4, Pair.get_set]
    by_cases h3 : (r.val / 8 % 2 == 1) = (q.val / 8 % 2 == 1)
    · rw [ite_eq_left h3, Pair.get_set]
      by_cases h2 : (r.val / 4 % 2 == 1) = (q.val / 4 % 2 == 1)
      · rw [ite_eq_left h2, Pair.get_set]
        by_cases h1 : (r.val / 2 % 2 == 1) = (q.val / 2 % 2 == 1)
        · rw [ite_eq_left h1, Pair.get_set]
          by_cases h0 : (r.val % 2 == 1) = (q.val % 2 == 1)
          · have hrq : r = q := Fin.ext (eq_of_five_bits hr hq h4 h3 h2 h1 h0)
            rw [ite_eq_left h0, ite_eq_left hrq]
          · have hne : r ≠ q := fun e => h0 (by rw [e])
            rw [ite_eq_right h0, ite_eq_right hne, ← h4, ← h3, ← h2, ← h1]
        · have hne : r ≠ q := fun e => h1 (by rw [e])
          rw [ite_eq_right h1, ite_eq_right hne, ← h4, ← h3, ← h2]
      · have hne : r ≠ q := fun e => h2 (by rw [e])
        rw [ite_eq_right h2, ite_eq_right hne, ← h4, ← h3]
    · have hne : r ≠ q := fun e => h3 (by rw [e])
      rw [ite_eq_right h3, ite_eq_right hne, ← h4]
  · have hne : r ≠ q := fun e => h4 (by rw [e])
    rw [ite_eq_right h4, ite_eq_right hne]

def RegTree.ofFn {α} (f : Reg → α) : RegTree α :=
  let mk0 (base : Nat) (h : base + 1 < 32) : R2 α :=
    ⟨f ⟨base, by omega⟩, f ⟨base + 1, h⟩⟩
  let mk1 (base : Nat) (h : base + 3 < 32) : R4 α :=
    ⟨mk0 base (by omega), mk0 (base + 2) (by omega)⟩
  let mk2 (base : Nat) (h : base + 7 < 32) : R8 α :=
    ⟨mk1 base (by omega), mk1 (base + 4) (by omega)⟩
  let mk3 (base : Nat) (h : base + 15 < 32) : R16 α :=
    ⟨mk2 base (by omega), mk2 (base + 8) (by omega)⟩
  ⟨mk3 0 (by omega), mk3 16 (by omega)⟩

theorem RegTree.get_ofFn {α} (f : Reg → α) (r : Reg) :
    (RegTree.ofFn f).get r = f r := by
  rcases r with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 =>
    simp [RegTree.ofFn, RegTree.get, Pair.get]
  | _ + 32 => omega

/-- 4-way LSB-first radix trie for sparse symbolic byte memory and dirty tracking.
Sequential addresses remain balanced (depth ≤ 16 for 32-bit addresses) with zero rebalancing
or sorting overhead in the Lean kernel, and unconditional invariant-free `get_put` soundness. -/
inductive MemTree where
  | empty
  | leaf (k : Nat) (v : SByte)
  | branch (c0 c1 c2 c3 : MemTree)
  | assoc (xs : List (Nat × SByte))
  deriving DecidableEq, Repr

def MemTree.getAux : MemTree → Nat → Nat → Option SByte
  | .empty, _, _ => none
  | .leaf a v, q, _ => if q == a then some v else none
  | .branch c0 c1 c2 c3, q, cur =>
    match cur % 4 with
    | 0 => c0.getAux q (cur / 4)
    | 1 => c1.getAux q (cur / 4)
    | 2 => c2.getAux q (cur / 4)
    | _ => c3.getAux q (cur / 4)
  | .assoc xs, q, _ =>
    match xs.find? (fun p => p.1 == q) with
    | some (_, v) => some v
    | none => none

def MemTree.get (t : MemTree) (q : Nat) : Option SByte :=
  t.getAux q q

/-- Structurally recursive fallback insertion at depth ≥ 16 (never reached for 32-bit addresses). -/
def MemTree.putDeep : MemTree → Nat → Nat → SByte → MemTree
  | .empty, k, _, v => .leaf k v
  | .leaf a b, k, _, v => if k == a then .leaf k v else .assoc [(k, v), (a, b)]
  | .branch c0 c1 c2 c3, k, d, v =>
    let nd := d * 4
    match (k / d) % 4 with
    | 0 => .branch (c0.putDeep k nd v) c1 c2 c3
    | 1 => .branch c0 (c1.putDeep k nd v) c2 c3
    | 2 => .branch c0 c1 (c2.putDeep k nd v) c3
    | _ => .branch c0 c1 c2 (c3.putDeep k nd v)
  | .assoc xs, k, _, v => .assoc ((k, v) :: xs)

/-- Purely structurally recursive (on `fuel`) 4-way LSB radix-trie insertion, reducing
natively in `decide +kernel` without `WellFounded.fix`. -/
def MemTree.putAux : Nat → MemTree → Nat → Nat → SByte → MemTree
  | 0, t, k, d, v => t.putDeep k d v
  | fuel + 1, t, k, d, v =>
    match t with
    | .empty => .leaf k v
    | .leaf a b =>
      if k == a then .leaf k v
      else
        let t1 := MemTree.putAux fuel (.branch .empty .empty .empty .empty) a d b
        MemTree.putAux fuel t1 k d v
    | .branch c0 c1 c2 c3 =>
      let nd := d * 4
      match (k / d) % 4 with
      | 0 => .branch (c0.putAux fuel k nd v) c1 c2 c3
      | 1 => .branch c0 (c1.putAux fuel k nd v) c2 c3
      | 2 => .branch c0 c1 (c2.putAux fuel k nd v) c3
      | _ => .branch c0 c1 c2 (c3.putAux fuel k nd v)
    | .assoc xs => .assoc ((k, v) :: xs)

def MemTree.put (t : MemTree) (k : Nat) (v : SByte) : MemTree :=
  t.putAux 16 k 1 v

private theorem MemTree.getAux_empty_branch (q cur : Nat) :
    (MemTree.branch .empty .empty .empty .empty).getAux q cur = none := by
  simp only [MemTree.getAux]
  split <;> rfl

private theorem MemTree.getAux_putDeep (t : MemTree) (k q d : Nat) (v : SByte) :
    (t.putDeep k d v).getAux q (q / d) = if q == k then some v else t.getAux q (q / d) := by
  induction t generalizing d with
  | empty => simp [MemTree.putDeep, MemTree.getAux]
  | leaf a b =>
    simp only [MemTree.putDeep]
    by_cases hka : (k == a) = true
    · have hkeq : k = a := eq_of_beq hka; subst hkeq
      simp only [hka, ↓reduceIte, MemTree.getAux]
      by_cases hqk : (q == k) = true <;> simp [hqk]
    · simp only [hka, Bool.false_eq_true, ↓reduceIte, MemTree.getAux, List.find?]
      by_cases hkq : (k == q) = true
      · have heq : k = q := eq_of_beq hkq; subst heq; simp
      · have hqk : (q == k) = false := by cases e : (q == k) <;> simp_all
        simp only [hkq, hqk, Bool.false_eq_true, ↓reduceIte]
        by_cases haq : (a == q) = true
        · have heq : a = q := eq_of_beq haq; subst heq; simp
        · have hqa : (q == a) = false := by cases e : (q == a) <;> simp_all
          simp [haq, hqa]
  | assoc xs =>
    simp only [MemTree.putDeep, MemTree.getAux, List.find?]
    by_cases hkq : (k == q) = true
    · have heq : k = q := eq_of_beq hkq; subst heq; simp
    · have hqk : (q == k) = false := by cases e : (q == k) <;> simp_all
      simp [hkq, hqk]
  | branch c0 c1 c2 c3 ih0 ih1 ih2 ih3 =>
    have hk4 : (k / d) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hq4 : (q / d) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hdiv : q / d / 4 = q / (d * 4) := Nat.div_div_eq_div_mul q d 4
    have hne : (k / d) % 4 ≠ (q / d) % 4 → (q == k) = false := fun h => by
      cases e : (q == k)
      · rfl
      · have heq : q = k := eq_of_beq e; subst heq; exact absurd rfl h
    simp only [MemTree.putDeep]
    match hk : (k / d) % 4, hq : (q / d) % 4 with
    | 0, 0 => simp only [MemTree.getAux, hq, hdiv, ih0]
    | 1, 1 => simp only [MemTree.getAux, hq, hdiv, ih1]
    | 2, 2 => simp only [MemTree.getAux, hq, hdiv, ih2]
    | 3, 3 => simp only [MemTree.getAux, hq, hdiv, ih3]
    | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
      have hqk : (q == k) = false := hne (by rw [hk, hq]; decide)
      simp only [MemTree.getAux, hq, hqk, Bool.false_eq_true, ↓reduceIte]
    | _ + 4, _ | _, _ + 4 => omega

private theorem MemTree.getAux_putAux (fuel : Nat) (t : MemTree) (k q d : Nat) (v : SByte) :
    (t.putAux fuel k d v).getAux q (q / d) = if q == k then some v else t.getAux q (q / d) := by
  induction fuel generalizing t k d v with
  | zero => exact MemTree.getAux_putDeep t k q d v
  | succ fuel ihf =>
    cases t with
    | empty => simp [MemTree.putAux, MemTree.getAux]
    | leaf a b =>
      rw [MemTree.putAux]
      by_cases hka : (k == a) = true
      · have hkeq : k = a := eq_of_beq hka; subst hkeq
        simp only [hka, ↓reduceIte, MemTree.getAux]
        by_cases hqk : (q == k) = true <;> simp [hqk]
      · simp only [hka, Bool.false_eq_true, ↓reduceIte]
        rw [ihf, ihf, MemTree.getAux_empty_branch]
        rfl
    | assoc xs =>
      simp only [MemTree.putAux, MemTree.getAux, List.find?]
      by_cases hkq : (k == q) = true
      · have heq : k = q := eq_of_beq hkq; subst heq; simp
      · have hqk : (q == k) = false := by cases e : (q == k) <;> simp_all
        simp [hkq, hqk]
    | branch c0 c1 c2 c3 =>
      have hk4 : (k / d) % 4 < 4 := Nat.mod_lt _ (by decide)
      have hq4 : (q / d) % 4 < 4 := Nat.mod_lt _ (by decide)
      have hdiv : q / d / 4 = q / (d * 4) := Nat.div_div_eq_div_mul q d 4
      have hne : (k / d) % 4 ≠ (q / d) % 4 → (q == k) = false := fun h => by
        cases e : (q == k)
        · rfl
        · have heq : q = k := eq_of_beq e; subst heq; exact absurd rfl h
      simp only [MemTree.putAux]
      match hk : (k / d) % 4, hq : (q / d) % 4 with
      | 0, 0 => simp only [MemTree.getAux, hq, hdiv, ihf]
      | 1, 1 => simp only [MemTree.getAux, hq, hdiv, ihf]
      | 2, 2 => simp only [MemTree.getAux, hq, hdiv, ihf]
      | 3, 3 => simp only [MemTree.getAux, hq, hdiv, ihf]
      | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
        have hqk : (q == k) = false := hne (by rw [hk, hq]; decide)
        simp only [MemTree.getAux, hq, hqk, Bool.false_eq_true, ↓reduceIte]
      | _ + 4, _ | _, _ + 4 => omega

theorem MemTree.get_put (t : MemTree) (k q : Nat) (v : SByte) :
    (t.put k v).get q = if q == k then some v else t.get q := by
  simpa [MemTree.get, MemTree.put, Nat.div_one] using MemTree.getAux_putAux 16 t k q 1 v

def MemTree.putList (m : MemTree) : List (Nat × SByte) → MemTree
  | [] => m
  | (k, v) :: rest => MemTree.putList (m.put k v) rest

def MemTree.all (p : Nat → SByte → Bool) : MemTree → Bool
  | .empty => true
  | .leaf k v => p k v
  | .branch c0 c1 c2 c3 => c0.all p && c1.all p && c2.all p && c3.all p
  | .assoc xs => xs.all (fun kv => p kv.1 kv.2)

private theorem MemTree.all_getAux {p : Nat → SByte → Bool} {t : MemTree} {a cur : Nat} {sb : SByte}
    (hall : t.all p = true) (hget : t.getAux a cur = some sb) : p a sb = true := by
  induction t generalizing cur with
  | empty => simp [MemTree.getAux] at hget
  | leaf k v =>
    simp only [MemTree.getAux] at hget
    split at hget
    · rename_i heq
      have hka : a = k := eq_of_beq heq
      subst hka; obtain rfl := Option.some.inj hget; exact hall
    · contradiction
  | branch c0 c1 c2 c3 ih0 ih1 ih2 ih3 =>
    simp only [MemTree.all, Bool.and_eq_true] at hall
    simp only [MemTree.getAux] at hget
    split at hget
    · exact ih0 hall.1.1.1 hget
    · exact ih1 hall.1.1.2 hget
    · exact ih2 hall.1.2 hget
    · exact ih3 hall.2 hget
  | assoc xs =>
    simp only [MemTree.getAux] at hget
    cases hf : xs.find? (fun pair => pair.1 == a) with
    | none => rw [hf] at hget; contradiction
    | some kv =>
      rw [hf] at hget
      obtain rfl := Option.some.inj hget
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      have hka : kv.1 = a := eq_of_beq hpred
      have := List.all_eq_true.mp hall kv hmem
      rwa [hka] at this

theorem MemTree.all_get {p : Nat → SByte → Bool} {t : MemTree} {a : Nat} {sb : SByte}
    (hall : t.all p = true) (hget : t.get a = some sb) : p a sb = true :=
  MemTree.all_getAux hall hget

private theorem MemTree.all_putDeep {p : Nat → SByte → Bool} (t : MemTree)
    (k d : Nat) (v : SByte) (ht : t.all p = true) (hv : p k v = true) :
    (t.putDeep k d v).all p = true := by
  induction t generalizing d with
  | empty => simpa [MemTree.putDeep, MemTree.all] using hv
  | leaf a b =>
    simp only [MemTree.all] at ht
    simp only [MemTree.putDeep]
    split
    · simpa [MemTree.all] using hv
    · simp [MemTree.all, hv, ht]
  | assoc xs =>
    simp only [MemTree.putDeep, MemTree.all, List.all_cons, Bool.and_eq_true]
    exact ⟨hv, ht⟩
  | branch c0 c1 c2 c3 ih0 ih1 ih2 ih3 =>
    simp only [MemTree.all, Bool.and_eq_true] at ht
    simp only [MemTree.putDeep]
    split <;> simp [MemTree.all, ht.1.1.1, ht.1.1.2, ht.1.2, ht.2,
      ih0 (d * 4) ht.1.1.1, ih1 (d * 4) ht.1.1.2, ih2 (d * 4) ht.1.2, ih3 (d * 4) ht.2]

private theorem MemTree.all_putAux {p : Nat → SByte → Bool} (fuel : Nat) (t : MemTree)
    (k d : Nat) (v : SByte) (ht : t.all p = true) (hv : p k v = true) :
    (t.putAux fuel k d v).all p = true := by
  induction fuel generalizing t k d v with
  | zero => exact MemTree.all_putDeep t k d v ht hv
  | succ fuel ihf =>
    cases t with
    | empty => simpa [MemTree.putAux, MemTree.all] using hv
    | leaf a b =>
      simp only [MemTree.all] at ht
      rw [MemTree.putAux]
      split
      · simpa [MemTree.all] using hv
      · exact ihf _ _ _ _ (ihf _ _ _ _ (by simp [MemTree.all]) ht) hv
    | assoc xs =>
      simp only [MemTree.putAux, MemTree.all, List.all_cons, Bool.and_eq_true]
      exact ⟨hv, ht⟩
    | branch c0 c1 c2 c3 =>
      simp only [MemTree.all, Bool.and_eq_true] at ht
      simp only [MemTree.putAux]
      split <;> simp [MemTree.all, ht.1.1.1, ht.1.1.2, ht.1.2, ht.2,
        ihf _ _ _ _ ht.1.1.1 hv, ihf _ _ _ _ ht.1.1.2 hv, ihf _ _ _ _ ht.1.2 hv, ihf _ _ _ _ ht.2 hv]

theorem MemTree.all_put {p : Nat → SByte → Bool} {t : MemTree} {k : Nat} {v : SByte}
    (ht : t.all p = true) (hv : p k v = true) : (t.put k v).all p = true :=
  MemTree.all_putAux 16 t k 1 v ht hv

theorem MemTree.all_putList {p : Nat → SByte → Bool} {t : MemTree} {l : List (Nat × SByte)}
    (ht : t.all p = true) (hl : l.all (fun kv => p kv.1 kv.2) = true) :
    (t.putList l).all p = true := by
  induction l generalizing t with
  | nil => exact ht
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.all_cons, Bool.and_eq_true] at hl
    exact ih (MemTree.all_put ht hl.1) hl.2

/-- Build a balanced 4-way radix `MemTree` from an association list (first entry wins on
duplicate keys, tail-recursive, zero sorting overhead). -/
def MemTree.ofList (l : List (Nat × SByte)) : MemTree :=
  MemTree.empty.putList l.reverse

theorem MemTree.all_ofList {p : Nat → SByte → Bool} {l : List (Nat × SByte)}
    (hl : l.all (fun kv => p kv.1 kv.2) = true) : (MemTree.ofList l).all p = true :=
  MemTree.all_putList rfl (by simpa [List.all_reverse] using hl)

def SymRead (m : MemTree) (p : Nat) : Nat → Option (List SByte)
  | 0 => some []
  | n + 1 => do
    let b ← m.get p
    let rest ← SymRead m (p + 1) n
    return b :: rest

def unpack4 (b0 b1 b2 b3 : SByte) : SVal :=
  match b0 with
  | .lit x0 =>
    match b1 with
    | .lit x1 =>
      match b2 with
      | .lit x2 =>
        match b3 with
        | .lit x3 => .lit (x0.val + x1.val * 256 + x2.val * 65536 + x3.val * 16777216)
        | _ => .unk
      | _ => .unk
    | _ => .unk
  | .sym id0 l0 =>
    match b1 with
    | .sym id1 l1 =>
      match b2 with
      | .sym id2 l2 =>
        match b3 with
        | .sym id3 l3 =>
          if l0.val == 0 && l1.val == 1 && l2.val == 2 && l3.val == 3 &&
              id0 == id1 && id0 == id2 && id0 == id3 then .sym id0 else .unk
        | _ => .unk
      | _ => .unk
    | _ => .unk
  | .unk => .unk

def unpackSVal (n : Nat) (signExt : Bool) (bs : List SByte) : SVal :=
  match bs with
  | [.lit b0] =>
    let v := b0.val
    .lit (if signExt then unsigned (sext 8 v) else v)
  | [.lit b0, .lit b1] =>
    let v := b0.val + b1.val * 256
    .lit (if signExt then unsigned (sext 16 v) else v)
  | [b0, b1, b2, b3] =>
    if n = 4 ∧ !signExt then unpack4 b0 b1 b2 b3 else .unk
  | _ => .unk

def packSVal (n : Nat) (v : SVal) : List SByte :=
  match n, v with
  | 1, .lit x => [.lit (C3.tx x)]
  | 2, .lit x => [.lit (C3.tx x), .lit (C3.tx (x / 256))]
  | 4, .lit x =>
    [.lit (C3.tx x), .lit (C3.tx (x / 256)),
     .lit (C3.tx (x / 65536)), .lit (C3.tx (x / 16777216))]
  | 4, .sym id =>
    [.sym id ⟨0, by omega⟩, .sym id ⟨1, by omega⟩,
     .sym id ⟨2, by omega⟩, .sym id ⟨3, by omega⟩]
  | k, _ => List.replicate k .unk

def placeBytes (p : Nat) (bs : List SByte) : List (Nat × SByte) :=
  bs.zipIdx.map fun (b, i) => (p + i, b)

/-- Observe every machine store intersecting the ESP32-C3 GPIO block,
including sub-word stores. The initial event history is unrestricted. -/
def gpioStore : Event → Bool
  | .store p n _ => p < 0x60005000 && 0x60004000 < p + n
  | _ => false

def gpioTrace (b : C3.Board) : List Event := b.cpu.events.filter gpioStore

/-- A nonliteral GPIO store invalidates the certificate permanently.
Unrelated memory stores leave the trace unchanged. -/
def recordStore (prev : Option (List Event)) (p n : Nat) (v : SVal) : Option (List Event) :=
  if gpioStore (.store p n 0) then
    match v with
    | .lit x => prev.map (· ++ [.store p n (mask x)])
    | _ => none
  else prev

/-- Symbolic execution state. -/
structure SymState where
  pc : SPC
  regs : RegTree SVal
  mem : MemTree
  dirty : MemTree := .empty
  gpio : Option (List Event) := some []

def SymState.rd (st : SymState) (r : Reg) : SVal :=
  if r = 0 then .lit 0 else st.regs.get r

def SymState.wr (st : SymState) (r : Reg) (v : SVal) : RegTree SVal :=
  if r = 0 then st.regs else st.regs.set r v

/-- Pure RV32IM ALU evaluation on concrete register inputs. -/
def evalALU (pc : Nat) (i : Instr) (va vb : Nat) : Option (Reg × Nat) :=
  match i with
  | .lui d imm => some (d, imm * 4096)
  | .auipc d imm => some (d, pc + imm * 4096)
  | .addi d _ x => some (d, unsigned (signed32 va + x))
  | .slti d _ x => some (d, if signed32 va < x then 1 else 0)
  | .sltiu d _ x => some (d, if va < unsigned x then 1 else 0)
  | .xori d _ x => some (d, va ^^^ unsigned x)
  | .ori d _ x => some (d, va ||| unsigned x)
  | .andi d _ x => some (d, va &&& unsigned x)
  | .slli d _ n => some (d, va * 2 ^ n)
  | .srli d _ n => some (d, va / 2 ^ n)
  | .srai d _ n => some (d, unsigned (signed32 va / 2 ^ n))
  | .add d _ _ => some (d, va + vb)
  | .sub d _ _ => some (d, va + modulus - vb)
  | .sll d _ _ => some (d, va * 2 ^ (vb % 32))
  | .slt d _ _ => some (d, if signed32 va < signed32 vb then 1 else 0)
  | .sltu d _ _ => some (d, if va < vb then 1 else 0)
  | .xor d _ _ => some (d, va ^^^ vb)
  | .srl d _ _ => some (d, va / 2 ^ (vb % 32))
  | .sra d _ _ => some (d, unsigned (signed32 va / 2 ^ (vb % 32)))
  | .or d _ _ => some (d, va ||| vb)
  | .and d _ _ => some (d, va &&& vb)
  | .mul d _ _ => some (d, va * vb)
  | .mulh d _ _ => some (d, unsigned ((signed32 va * signed32 vb) / 2 ^ 32))
  | .mulhsu d _ _ => some (d, unsigned ((signed32 va * Int.ofNat vb) / 2 ^ 32))
  | .mulhu d _ _ => some (d, (va * vb) / 2 ^ 32)
  | .div d _ _ => some (d, if vb = 0 then modulus - 1 else unsigned (Int.tdiv (signed32 va) (signed32 vb)))
  | .divu d _ _ => some (d, if vb = 0 then modulus - 1 else va / vb)
  | .rem d _ _ => some (d, if vb = 0 then va else unsigned (Int.tmod (signed32 va) (signed32 vb)))
  | .remu d _ _ => some (d, if vb = 0 then va else va % vb)
  | _ => none

/-- Source register operands for ALU instructions. -/
def aluSrc : Instr → Option (Option Reg × Option Reg)
  | .lui .. | .auipc .. => some (none, none)
  | .addi _ a _ | .slti _ a _ | .sltiu _ a _ | .xori _ a _ | .ori _ a _
  | .andi _ a _ | .slli _ a _ | .srli _ a _ | .srai _ a _ => some (some a, none)
  | .add _ a b | .sub _ a b | .sll _ a b | .slt _ a b | .sltu _ a b
  | .xor _ a b | .srl _ a b | .sra _ a b | .or _ a b | .and _ a b
  | .mul _ a b | .mulh _ a b | .mulhsu _ a b | .mulhu _ a b
  | .div _ a b | .divu _ a b | .rem _ a b | .remu _ a b => some (some a, some b)
  | _ => none

def aluDest : Instr → Option Reg
  | .lui d _ | .auipc d _ | .addi d _ _ | .slti d _ _ | .sltiu d _ _
  | .xori d _ _ | .ori d _ _ | .andi d _ _ | .slli d _ _ | .srli d _ _ | .srai d _ _
  | .add d _ _ | .sub d _ _ | .sll d _ _ | .slt d _ _ | .sltu d _ _
  | .xor d _ _ | .srl d _ _ | .sra d _ _ | .or d _ _ | .and d _ _
  | .mul d _ _ | .mulh d _ _ | .mulhsu d _ _ | .mulhu d _ _
  | .div d _ _ | .divu d _ _ | .rem d _ _ | .remu d _ _ => some d
  | _ => none

def addrLit (va : Nat) (imm : Int) : Nat :=
  unsigned (signed32 (mask va) + imm)

/-- Generic ALU symbolic evaluation (extracted for fast elaboration). -/
def symExecALU (pc w : Nat) (i : Instr) (st : SymState) : Option SymState := do
  let fall := SPC.lit (mask (pc + w))
  let (oa, ob) ← aluSrc i
  let vd ← aluDest i
  let ra := oa.map st.rd
  let rb := ob.map st.rd
  match ra, rb with
  | none, none =>
    let (d, v) ← evalALU pc i 0 0
    return {st with pc := fall, regs := st.wr d (.lit v)}
  | some (.lit va), none =>
    let (d, v) ← evalALU pc i (mask va) 0
    return {st with pc := fall, regs := st.wr d (.lit v)}
  | some (.lit va), some (.lit vb) =>
    let (d, v) ← evalALU pc i (mask va) (mask vb)
    return {st with pc := fall, regs := st.wr d (.lit v)}
  | _, _ =>
    return {st with pc := fall, regs := st.wr vd .unk}

/-- Single-instruction symbolic evaluator (decoupled from fetch & unaligned guard for fast elaboration). -/
def symExecStd (perm : Nat → Nat → Bool → Bool) (pc w : Nat) (i : Instr) (st : SymState) : Option SymState := do
  let fall := SPC.lit (mask (pc + w))
  match i with
  | .lb d a imm =>
    let .lit va := st.rd a | none
    let p := addrLit va imm
    guard (perm p 1 false)
    let bs ← SymRead st.mem p 1
    return {st with pc := fall, regs := st.wr d (unpackSVal 1 true bs)}
  | .lbu d a imm =>
    let .lit va := st.rd a | none
    let p := addrLit va imm
    guard (perm p 1 false)
    let bs ← SymRead st.mem p 1
    return {st with pc := fall, regs := st.wr d (unpackSVal 1 false bs)}
  | .lh d a imm =>
    let .lit va := st.rd a | none
    let p := addrLit va imm
    guard (perm p 2 false)
    let bs ← SymRead st.mem p 2
    return {st with pc := fall, regs := st.wr d (unpackSVal 2 true bs)}
  | .lhu d a imm =>
    let .lit va := st.rd a | none
    let p := addrLit va imm
    guard (perm p 2 false)
    let bs ← SymRead st.mem p 2
    return {st with pc := fall, regs := st.wr d (unpackSVal 2 false bs)}
  | .lw d a imm =>
    let .lit va := st.rd a | none
    let p := addrLit va imm
    guard (perm p 4 false)
    let bs ← SymRead st.mem p 4
    return {st with pc := fall, regs := st.wr d (unpackSVal 4 false bs)}
  | .sb a x imm =>
    let .lit va := st.rd a | none
    let p := addrLit va imm
    guard (perm p 1 true)
    let upd := placeBytes p (packSVal 1 (st.rd x))
    return {st with pc := fall, mem := st.mem.putList upd, dirty := st.dirty.putList upd, gpio := recordStore st.gpio p 1 (st.rd x)}
  | .sh a x imm =>
    let .lit va := st.rd a | none
    let p := addrLit va imm
    guard (perm p 2 true)
    let upd := placeBytes p (packSVal 2 (st.rd x))
    return {st with pc := fall, mem := st.mem.putList upd, dirty := st.dirty.putList upd, gpio := recordStore st.gpio p 2 (st.rd x)}
  | .sw a x imm =>
    let .lit va := st.rd a | none
    let p := addrLit va imm
    guard (perm p 4 true)
    let upd := placeBytes p (packSVal 4 (st.rd x))
    return {st with pc := fall, mem := st.mem.putList upd, dirty := st.dirty.putList upd, gpio := recordStore st.gpio p 4 (st.rd x)}
  | .jal d imm =>
    let tgt := unsigned (Int.ofNat pc + imm)
    guard (tgt % 2 == 0)
    return {st with pc := .lit tgt, regs := st.wr d (.lit (pc + w))}
  | .jalr d a imm =>
    match st.rd a with
    | .lit va =>
      let tgt := addrLit va imm &&& 0xfffffffe
      guard (tgt % 2 == 0)
      return {st with pc := .lit tgt, regs := st.wr d (.lit (pc + w))}
    | .sym id =>
      guard (d == 0 && imm == 0 && id == 1)
      return {st with pc := .sym id}
    | .unk => none
  | .beq a b imm =>
    let .lit va := st.rd a | none
    let .lit vb := st.rd b | none
    let tgt := if mask va == mask vb then unsigned (Int.ofNat pc + imm) else mask (pc + w)
    return {st with pc := .lit tgt}
  | .bne a b imm =>
    let .lit va := st.rd a | none
    let .lit vb := st.rd b | none
    let tgt := if mask va != mask vb then unsigned (Int.ofNat pc + imm) else mask (pc + w)
    return {st with pc := .lit tgt}
  | .blt a b imm =>
    let .lit va := st.rd a | none
    let .lit vb := st.rd b | none
    let tgt := if decide (signed32 (mask va) < signed32 (mask vb)) then unsigned (Int.ofNat pc + imm) else mask (pc + w)
    return {st with pc := .lit tgt}
  | .bge a b imm =>
    let .lit va := st.rd a | none
    let .lit vb := st.rd b | none
    let tgt := if decide (signed32 (mask va) ≥ signed32 (mask vb)) then unsigned (Int.ofNat pc + imm) else mask (pc + w)
    return {st with pc := .lit tgt}
  | .bltu a b imm =>
    let .lit va := st.rd a | none
    let .lit vb := st.rd b | none
    let tgt := if decide (mask va < mask vb) then unsigned (Int.ofNat pc + imm) else mask (pc + w)
    return {st with pc := .lit tgt}
  | .bgeu a b imm =>
    let .lit va := st.rd a | none
    let .lit vb := st.rd b | none
    let tgt := if decide (mask va ≥ mask vb) then unsigned (Int.ofNat pc + imm) else mask (pc + w)
    return {st with pc := .lit tgt}
  | .addi d a 0 =>
    return {st with pc := fall, regs := st.wr d (st.rd a)}
  | .add d a b =>
    if a == 0 then return {st with pc := fall, regs := st.wr d (st.rd b)}
    else if b == 0 then return {st with pc := fall, regs := st.wr d (st.rd a)}
    else
      match st.rd a, st.rd b with
      | .lit va, .lit vb => return {st with pc := fall, regs := st.wr d (.lit (mask va + mask vb))}
      | _, _ => return {st with pc := fall, regs := st.wr d .unk}
  | _ => symExecALU pc w i st

/-- One symbolic step against a code lookup `code`, mapping oracle `perm`, and
unaligned-load predicate `unalignedOk`. -/
def symStep (code : Nat → Option C.Image) (perm : Nat → Nat → Bool → Bool)
    (unalignedOk : Nat → Bool) (st : SymState) : Option SymState := do
  let .lit pc := st.pc | none
  guard (pc < modulus && pc % 2 == 0)
  let img ← code pc
  guard (img.base ≤ pc)
  let (w, i) ← C3.fetch img.text (pc - img.base)
  if unalignedOk pc then
    match i with
    | .lw d a imm =>
      let .lit va := st.rd a | none
      let p := addrLit va imm
      let .lit a0 := st.rd 10 | none
      if mask a0 % 4 != 0 then
        guard (p % 4 != 0 && 0x3fc80000 ≤ p && p + 4 ≤ 0x3fce0000)
        guard (perm p 1 false && perm (p+1) 1 false && perm (p+2) 1 false && perm (p+3) 1 false)
        let bs ← SymRead st.mem p 4
        return {st with pc := .lit (mask (pc + w)), regs := st.wr d (unpackSVal 4 false bs)}
      else
        symExecStd perm pc w (.lw d a imm) st
    | _ => none
  else
    symExecStd perm pc w i st

def symRun (code : Nat → Option C.Image) (perm : Nat → Nat → Bool → Bool)
    (unalignedOk : Nat → Bool) : Nat → SymState → Option SymState
  | 0, st => some st
  | n + 1, st => do symRun code perm unalignedOk n (← symStep code perm unalignedOk st)

/-- Concrete board execution matching `TasmotaOff.machine` parameterized by code & unaligned rule. -/
def boardStep (code : Nat → Option C.Image) (unalignedOk : Nat → Bool) (b : C3.Board) : Option C3.Board := do
  let img ← code b.cpu.pc
  if unalignedOk b.cpu.pc && read b.cpu 10 % 4 != 0 then
    guard (!b.cpu.halted && b.cpu.trap.isNone && img.base ≤ b.cpu.pc)
    let (w, .lw d a imm) ← C3.fetch img.text (b.cpu.pc - img.base) | none
    TasmotaOff.wordRead b w d a imm
  else
    C3.step img b .run

def boardRun (code : Nat → Option C.Image) (unalignedOk : Nat → Bool) :
    Nat → C3.Board → Option C3.Board
  | 0, b => some b
  | n + 1, b => do boardRun code unalignedOk n (← boardStep code unalignedOk b)

theorem boardRun_add (code : Nat → Option C.Image) (unalignedOk : Nat → Bool)
    (m n : Nat) (b : C3.Board) :
    boardRun code unalignedOk (m + n) b =
      (boardRun code unalignedOk m b).bind (boardRun code unalignedOk n) := by
  induction m generalizing b with
  | zero => simp [boardRun]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [boardRun, Option.bind_eq_bind]
    cases boardStep code unalignedOk b with
    | none => rfl
    | some c => exact ih c

/-- Board satisfies the permission oracle (and never hits UART FIFO at 0x60000000 on normal stores). -/
def PermOk (b : C3.Board) (perm : Nat → Nat → Bool → Bool) : Prop :=
  ∀ p n w, perm p n w = true → (w = true → p ≠ 0x60000000) ∧ C3.mapped b p n w = true

/-- Symbolic return-address token (`id = 1`, `ra`) is halfword-aligned; callee-saved data
registers (`id = 8..27`) may hold arbitrary 32-bit values (even or odd). -/
def SymEven (env : Nat → Nat) : Prop :=
  mask (env 1) % 2 = 0

/-- Relation between a concrete board `b` (starting from `b0`) and a symbolic state `st`. -/
structure Matches (env : Nat → Nat) (b0 b : C3.Board) (st : SymState) : Prop where
  halted : b.cpu.halted = false
  trap : b.cpu.trap = none
  pc : st.pc.ok env b.cpu.pc
  regs : ∀ r : Reg, (st.rd r).ok env (read b.cpu r)
  regions : b.regions = b0.regions
  io : b.io = b0.io
  mem : ∀ a sb, st.mem.get a = some sb → ∃ by_, C3.byteAt b a = some by_ ∧ sb.ok env by_
  frame : ∀ a, st.dirty.get a = none → C3.byteAt b a = C3.byteAt b0 a
  trace : ∀ xs, st.gpio = some xs → gpioTrace b = gpioTrace b0 ++ xs
  dirtyMem : ∀ a sb, st.dirty.get a = some sb → st.mem.get a = some sb

-- =========================================================================
-- Soundness lemmas
-- =========================================================================

theorem write_events (s : State) (r : Reg) (v : Nat) :
    (write s r v).events = s.events := by
  unfold write
  split <;> rfl

private theorem store_trace {env : Nat → Nat} {b0 b : C3.Board} {st : SymState}
    (hm : Matches env b0 b st) (p n v : Nat) {sv : SVal} (hv : sv.ok env v)
    (xs : List Event) (hx : recordStore st.gpio p n sv = some xs) :
    (b.cpu.events ++ [Event.store p n v]).filter gpioStore = gpioTrace b0 ++ xs := by
  rw [List.filter_append]
  unfold recordStore at hx
  split at hx
  · rename_i hp
    have ht : gpioStore (.store p n v) = true := hp
    cases sv with
    | sym _ | unk => contradiction
    | lit x =>
      obtain ⟨prev, he, rfl⟩ := Option.map_eq_some_iff.mp hx
      change v = mask x at hv
      change gpioTrace b ++ _ = _
      rw [hm.trace _ he, List.append_assoc]
      simp only [List.filter, ht]; rw [hv]
  · rename_i hp
    have ht : ¬gpioStore (.store p n v) = true := hp
    change gpioTrace b ++ _ = _
    rw [hm.trace _ hx]
    simp [List.filter, ht]

private theorem mask_mask (v : Nat) : mask (mask v) = mask v := by
  simp [mask, modulus]

private theorem mask_read (s : State) (r : Reg) : mask (read s r) = read s r := by
  unfold Machine.RiscV.read
  split
  · rfl
  · exact mask_mask _

private theorem read_write_eq (s : State) (d : Reg) (v : Nat) (r : Reg) :
    read (write s d v) r = if r = 0 then 0 else if r = d then mask v else read s r := by
  by_cases hr0 : r = 0
  · subst hr0; simp [Machine.RiscV.read]
  · by_cases hd0 : d = 0
    · subst hd0
      have hrd : r ≠ 0 := hr0
      simp [Machine.RiscV.write, hrd]
    · by_cases hrd : r = d
      · subst hrd; simp [Machine.RiscV.read, Machine.RiscV.write, hr0, mask_mask]
      · simp [Machine.RiscV.read, Machine.RiscV.write, hr0, hd0, hrd]

private theorem write_halted (s : State) (d : Reg) (v : Nat) :
    (write s d v).halted = s.halted := by
  unfold Machine.RiscV.write; split <;> rfl

private theorem write_trap (s : State) (d : Reg) (v : Nat) :
    (write s d v).trap = s.trap := by
  unfold Machine.RiscV.write; split <;> rfl

private theorem write_pc (s : State) (d : Reg) (v : Nat) :
    (write s d v).pc = s.pc := by
  unfold Machine.RiscV.write; split <;> rfl

private theorem regs_after_wr {env : Nat → Nat} {s : State} {st : SymState}
    (hregs : ∀ r : Reg, (st.rd r).ok env (read s r))
    {pc' : SPC} {d : Reg} {v : Nat} {sv : SVal} (hv : sv.ok env (mask v)) :
    ∀ r : Reg, (({st with pc := pc', regs := st.wr d sv} : SymState).rd r).ok env (read (write s d v) r) := by
  intro r
  rw [read_write_eq]
  unfold SymState.rd SymState.wr
  by_cases hr0 : r = 0
  · subst hr0; simp [SVal.ok, mask]
  · simp only [hr0, ↓reduceIte]
    by_cases hd0 : d = 0
    · subst hd0
      simp only [↓reduceIte, hr0]
      have := hregs r
      simpa [SymState.rd, hr0] using this
    · simp only [hd0, ↓reduceIte, RegTree.get_set]
      by_cases hrd : r = d
      · subst hrd; simp [hv]
      · have hdr : d ≠ r := Ne.symm hrd
        simp only [hdr, hrd, ↓reduceIte]
        have := hregs r
        simpa [SymState.rd, hr0] using this

private theorem rd_lit_eq {env : Nat → Nat} {b0 b : C3.Board} {st : SymState}
    (hm : Matches env b0 b st) {r : Reg} {v : Nat} (hr : st.rd r = .lit v) :
    read b.cpu r = mask v := by
  have := hm.regs r
  rw [hr] at this
  exact this

private theorem rd_sym_eq {env : Nat → Nat} {b0 b : C3.Board} {st : SymState}
    (hm : Matches env b0 b st) {r : Reg} {id : Nat} (hr : st.rd r = .sym id) :
    read b.cpu r = mask (env id) := by
  have := hm.regs r
  rw [hr] at this
  exact this

private theorem addr_eq_addrLit {env : Nat → Nat} {b0 b : C3.Board} {st : SymState}
    (hm : Matches env b0 b st) {a : Reg} {va : Nat} (ha : st.rd a = .lit va) (imm : Int) :
    addr b.cpu a imm = addrLit va imm := by
  simp [addr, addrLit, rd_lit_eq hm ha]

private theorem symRead_len {m : MemTree} {p n : Nat} {bs : List SByte}
    (h : SymRead m p n = some bs) : bs.length = n := by
  induction n generalizing p bs with
  | zero => simp [SymRead] at h; subst h; rfl
  | succ n ih =>
    simp only [SymRead, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, _, _, hxs, rfl⟩ := h; simp [ih hxs]

private theorem mapM_range_symRead {env : Nat → Nat} {b0 b : C3.Board} {st : SymState}
    (hm : Matches env b0 b st) {p n : Nat} {bs : List SByte}
    (hr : SymRead st.mem p n = some bs) :
    ∃ (raw : List Byte) (hlen : raw.length = n),
      ∀ i (hi : i < n), C3.byteAt b (p + i) = some (raw[i]'(by omega)) ∧
        (bs[i]'(by have := symRead_len hr; omega)).ok env (raw[i]'(by omega)) := by
  induction n generalizing p bs with
  | zero =>
    simp [SymRead] at hr; subst hr
    exact ⟨[], rfl, fun i hi => by omega⟩
  | succ n ih =>
    simp only [SymRead, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨sb, hlu, rest, hrest, rfl⟩ := hr
    obtain ⟨by0, hby0, hok0⟩ := hm.mem p sb hlu
    obtain ⟨rawRest, hlen, hspec⟩ := ih hrest
    refine ⟨by0 :: rawRest, by simp [hlen], fun i hi => ?_⟩
    cases i with
    | zero => simpa using And.intro hby0 hok0
    | succ j =>
      have hj : j < n := by omega
      have := hspec j hj
      have haddr : p + (j + 1) = p + 1 + j := by omega
      simpa [haddr] using this

private theorem load_of_symRead {env : Nat → Nat} {b0 b : C3.Board} {st : SymState}
    (hm : Matches env b0 b st) {p n : Nat} {bs : List SByte}
    (hmap : C3.mapped b p n false = true) (hr : SymRead st.mem p n = some bs) :
    ∃ (raw : List Byte) (hlen : raw.length = n),
      C3.load b p n = some ((raw.zipIdx.map fun (x, i) => x.val * 256 ^ i).sum) ∧
      (∀ i (hi : i < n), ∃ sb, bs[i]? = some sb ∧ sb.ok env (raw[i]'(by omega))) := by
  obtain ⟨raw, hlen, hspec⟩ := mapM_range_symRead hm hr
  have hlenBs : bs.length = n := symRead_len hr
  have hmapM : ∀ (k : Nat) (hk : k ≤ n),
      (List.range k).mapM (fun i => (C3.byteAt b (p + i)).map (fun x => x.val * 256 ^ i)) =
        some (((raw.take k).zipIdx.map fun (x, i) => x.val * 256 ^ i)) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.mapM_append, ih (by omega)]
      have hlt : k < n := by omega
      have hba := (hspec k hlt).1
      have htake : raw.take (k + 1) = raw.take k ++ [raw[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      simp only [List.mapM_cons, List.mapM_nil, hba, Option.map_some, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def, htake, List.zipIdx_append, List.length_take_of_le (by omega : k ≤ raw.length),
        List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add, List.map_append, List.map_cons, List.map_nil]
  refine ⟨raw, hlen, ?_, ?_⟩
  · have hfull := hmapM n (Nat.le_refl n)
    rw [List.take_of_length_le (by omega)] at hfull
    simp [C3.load, hmap, guard, hfull]
  · intro i hi
    refine ⟨bs[i]'(by omega), List.getElem?_eq_getElem (by omega), (hspec i hi).2⟩

private theorem u32_bytes_reconstruct {x : Nat} (hx : x < 4294967296) :
    x / 1 % 256 + x / 256 % 256 * 256 + x / 65536 % 256 * 65536 + x / 16777216 % 256 * 16777216 = x := by
  have h3 : x / 16777216 < 256 := Nat.div_lt_of_lt_mul hx
  rw [Nat.div_one, Nat.mod_eq_of_lt h3]
  have e1 := Nat.div_add_mod x 256
  have e2 := Nat.div_add_mod (x / 256) 256
  have e3 := Nat.div_add_mod (x / 65536) 256
  rw [Nat.div_div_eq_div_mul] at e2 e3
  have e2' : 256 * (x / 65536) + x / 256 % 256 = x / 256 := e2
  have e3' : 256 * (x / 16777216) + x / 65536 % 256 = x / 65536 := e3
  have step1 : x / 65536 % 256 + 256 * (x / 16777216) = x / 65536 := by
    rw [Nat.add_comm]; exact e3'
  have step2 : x / 256 % 256 + (x / 65536) * 256 = x / 256 := by
    rw [Nat.mul_comm, Nat.add_comm]; exact e2'
  have step3 : x % 256 + (x / 256) * 256 = x := by
    rw [Nat.mul_comm, Nat.add_comm]; exact e1
  calc x % 256 + x / 256 % 256 * 256 + x / 65536 % 256 * 65536 + x / 16777216 * 16777216
      = x % 256 + (x / 256 % 256 + (x / 65536 % 256 + 256 * (x / 16777216)) * 256) * 256 := by
          simp only [Nat.add_mul, Nat.mul_assoc]
          have hm : 256 * (x / 16777216 * (256 * 256)) = x / 16777216 * 16777216 := by
            rw [Nat.mul_comm 256, Nat.mul_assoc]
          rw [hm]; simp only [Nat.add_assoc]
    _ = x % 256 + (x / 256 % 256 + (x / 65536) * 256) * 256 := by rw [step1]
    _ = x % 256 + (x / 256) * 256 := by rw [step2]
    _ = x := step3

private theorem of_guard_some {p : Prop} [Decidable p] {u : Unit} (h : guard p = some u) : p := by
  by_cases hp : p
  · exact hp
  · simp [guard, hp] at h

private theorem pow256_0 : (256 : Nat) ^ 0 = 1 := rfl
private theorem pow256_1 : (256 : Nat) ^ 1 = 256 := by rw [Nat.pow_succ, Nat.pow_zero]
private theorem pow256_2 : (256 : Nat) ^ 2 = 65536 := by rw [Nat.pow_succ, pow256_1]
private theorem pow256_3 : (256 : Nat) ^ 3 = 16777216 := by rw [Nat.pow_succ, pow256_2]

private theorem sum_map2 {α} (f : α → Nat) (x0 x1 : α) :
    ([x0, x1].map f).sum = f x0 + (f x1 + 0) := by
  rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil]

private theorem sum_map4 {α} (f : α → Nat) (x0 x1 x2 x3 : α) :
    ([x0, x1, x2, x3].map f).sum = f x0 + (f x1 + (f x2 + (f x3 + 0))) := by
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil]

private theorem zipIdx_sum2 (r0 r1 : Byte) :
    (([r0, r1].zipIdx.map fun (x, i) => x.val * 256 ^ i).sum) = r0.val + r1.val * 256 := by
  have h1 : [r0, r1].zipIdx = [(r0, 0), (r1, 1)] := rfl
  rw [h1, sum_map2]
  dsimp only
  rw [pow256_0, pow256_1, Nat.mul_one, Nat.add_zero]

private theorem zipIdx_sum4 (r0 r1 r2 r3 : Byte) :
    (([r0, r1, r2, r3].zipIdx.map fun (x, i) => x.val * 256 ^ i).sum) =
      r0.val + r1.val * 256 + r2.val * 65536 + r3.val * 16777216 := by
  have h1 : [r0, r1, r2, r3].zipIdx = [(r0, 0), (r1, 1), (r2, 2), (r3, 3)] := rfl
  rw [h1, sum_map4]
  dsimp only
  rw [pow256_0, pow256_1, pow256_2, pow256_3, Nat.mul_one, Nat.add_zero,
    ← Nat.add_assoc, ← Nat.add_assoc]

private theorem byte_div_mask (v : Nat) (i : Nat) (hi : i < 4) :
    (v / 256 ^ i) % 256 = ((v % 4294967296) / 256 ^ i) % 256 := by
  have hdiv : ∀ (d m : Nat), d > 0 → d * (m * 256) = 4294967296 →
      (v / d) % 256 = ((v % 4294967296) / d) % 256 := by
    intro d m hd hm
    have h1 := (Nat.div_add_mod v 4294967296).symm
    have hsplit : v = d * (m * 256 * (v / 4294967296)) + v % 4294967296 := by
      have ha : d * (m * 256 * (v / 4294967296)) = d * (m * 256) * (v / 4294967296) := by
        rw [Nat.mul_assoc d (m * 256)]
      rw [ha, hm]; exact h1
    have h2 : m * 256 * (v / 4294967296) = 256 * (m * (v / 4294967296)) := by
      rw [Nat.mul_comm m 256, Nat.mul_assoc]
    calc (v / d) % 256
        = ((d * (m * 256 * (v / 4294967296)) + v % 4294967296) / d) % 256 := by rw [← hsplit]
      _ = (m * 256 * (v / 4294967296) + (v % 4294967296) / d) % 256 := by rw [Nat.mul_add_div hd]
      _ = (256 * (m * (v / 4294967296)) + (v % 4294967296) / d) % 256 := by rw [h2]
      _ = ((v % 4294967296) / d) % 256 := Nat.mul_add_mod _ _ _
  match i with
  | 0 => rw [pow256_0]; exact hdiv 1 16777216 (by omega) (by omega)
  | 1 => rw [pow256_1]; exact hdiv 256 65536 (by omega) (by omega)
  | 2 => rw [pow256_2]; exact hdiv 65536 256 (by omega) (by omega)
  | 3 => rw [pow256_3]; exact hdiv 16777216 1 (by omega) (by omega)
  | _ + 4 => omega

private theorem unpack4_sound {env : Nat → Nat} (r0 r1 r2 r3 : Byte)
    (b0 b1 b2 b3 : SByte)
    (h0 : b0.ok env r0) (h1 : b1.ok env r1) (h2 : b2.ok env r2) (h3 : b3.ok env r3) :
    let v := ([r0, r1, r2, r3].zipIdx.map fun (x, i) => x.val * 256 ^ i).sum
    (unpack4 b0 b1 b2 b3).ok env (mask v) := by
  dsimp only
  rw [zipIdx_sum4]
  cases b0 with
  | unk => trivial
  | lit x0 =>
    cases b1 with
    | sym _ _ | unk => trivial
    | lit x1 =>
      cases b2 with
      | sym _ _ | unk => trivial
      | lit x2 =>
        cases b3 with
        | sym _ _ | unk => trivial
        | lit x3 =>
          simp only [SByte.ok] at h0 h1 h2 h3
          subst h0; subst h1; subst h2; subst h3
          rfl
  | sym id0 l0 =>
    cases b1 with
    | lit _ | unk => trivial
    | sym id1 l1 =>
      cases b2 with
      | lit _ | unk => trivial
      | sym id2 l2 =>
        cases b3 with
        | lit _ | unk => trivial
        | sym id3 l3 =>
          simp only [unpack4]
          split
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨⟨⟨⟨⟨⟨hl0, hl1⟩, hl2⟩, hl3⟩, rfl⟩, rfl⟩, rfl⟩ := hc
            simp only [SByte.ok, byteOf, C3.tx, hl0, hl1, hl2, hl3,
              pow256_0, pow256_1, pow256_2, pow256_3] at h0 h1 h2 h3
            subst h0; subst h1; subst h2; subst h3
            simp only [SVal.ok]
            have hlt : mask (env id0) < 4294967296 := Nat.mod_lt _ (by decide)
            rw [u32_bytes_reconstruct hlt, mask_mask]
          · trivial

private theorem unpack_sound {env : Nat → Nat} {n : Nat} {signExt : Bool}
    {bs : List SByte} {raw : List Byte}
    (hn : n = 1 ∨ n = 2 ∨ (n = 4 ∧ signExt = false)) (hlen : raw.length = n)
    (hok : ∀ i (hi : i < n), ∃ sb, bs[i]? = some sb ∧ sb.ok env (raw[i]'(by omega)))
    (hlenBs : bs.length = n) :
    let v := (raw.zipIdx.map fun (x, i) => x.val * 256 ^ i).sum
    let res := if !signExt then v else if n = 1 then unsigned (sext 8 v) else unsigned (sext 16 v)
    (unpackSVal n signExt bs).ok env (mask res) := by
  dsimp only
  rcases hn with rfl | rfl | ⟨rfl, rfl⟩
  · rcases bs with _ | ⟨b0, _ | _⟩ <;> simp at hlenBs
    rcases raw with _ | ⟨r0, _ | _⟩ <;> simp at hlen
    obtain ⟨sb0, hs0, hok0⟩ := hok 0 (by omega)
    simp at hs0; subst hs0
    cases b0 with
    | lit x =>
      simp only [SByte.ok] at hok0; subst hok0
      cases signExt <;> simp [unpackSVal, SVal.ok]
    | sym _ _ => simp [unpackSVal, SVal.ok]
    | unk => simp [unpackSVal, SVal.ok]
  · rcases bs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at hlenBs
    rcases raw with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩ <;> simp at hlen
    obtain ⟨sb0, hs0, hok0⟩ := hok 0 (by omega)
    obtain ⟨sb1, hs1, hok1⟩ := hok 1 (by omega)
    simp at hs0 hs1; subst hs0; subst hs1
    rw [zipIdx_sum2]
    cases b0 <;> cases b1 <;> simp only [unpackSVal, SVal.ok]
    simp only [SByte.ok] at hok0 hok1; subst hok0; subst hok1
    cases signExt <;> rfl
  · rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hlenBs
    rcases raw with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | _⟩⟩⟩⟩ <;> simp at hlen
    obtain ⟨sb0, hs0, hok0⟩ := hok 0 (by omega)
    obtain ⟨sb1, hs1, hok1⟩ := hok 1 (by omega)
    obtain ⟨sb2, hs2, hok2⟩ := hok 2 (by omega)
    obtain ⟨sb3, hs3, hok3⟩ := hok 3 (by omega)
    simp at hs0 hs1 hs2 hs3; subst hs0; subst hs1; subst hs2; subst hs3
    have h4 := unpack4_sound r0 r1 r2 r3 b0 b1 b2 b3 hok0 hok1 hok2 hok3
    have hunp : unpackSVal 4 false [b0, b1, b2, b3] = unpack4 b0 b1 b2 b3 := by simp [unpackSVal]
    rw [hunp]
    exact h4

private theorem packSVal_matches {env : Nat → Nat} {n : Nat} {v : Nat} {sv : SVal}
    (hn : n = 1 ∨ n = 2 ∨ n = 4) (hv : sv.ok env (mask v)) :
    (packSVal n sv).length = n ∧
    ∀ i (hi : i < n),
      ((packSVal n sv)[i]'(by
        rcases hn with rfl | rfl | rfl <;> cases sv <;> simp [packSVal] <;> omega)).ok env
        (C3.tx (mask v / 256 ^ i)) := by
  rcases hn with rfl | rfl | rfl <;> cases sv with
  | lit x =>
    simp only [SVal.ok, mask, modulus] at hv
    refine ⟨rfl, fun i hi => ?_⟩
    have hmod : (x / 256 ^ i) % 256 = ((v % 4294967296) / 256 ^ i) % 256 := by
      rw [byte_div_mask x i (by omega), ← hv]
    match i with
    | 0 => exact Fin.ext (by rw [pow256_0] at hmod; simpa [packSVal, SByte.ok, C3.tx, mask, modulus, pow256_0] using hmod.symm)
    | 1 => first | omega | exact Fin.ext (by rw [pow256_1] at hmod; simpa [packSVal, SByte.ok, C3.tx, mask, modulus, pow256_1] using hmod.symm)
    | 2 => first | omega | exact Fin.ext (by rw [pow256_2] at hmod; simpa [packSVal, SByte.ok, C3.tx, mask, modulus, pow256_2] using hmod.symm)
    | 3 => first | omega | exact Fin.ext (by rw [pow256_3] at hmod; simpa [packSVal, SByte.ok, C3.tx, mask, modulus, pow256_3] using hmod.symm)
    | _ + 4 => omega
  | sym id =>
    simp only [SVal.ok] at hv
    refine ⟨rfl, fun i hi => ?_⟩
    match i with
    | 0 => simp only [packSVal, SByte.ok, byteOf, hv, List.getElem_cons_zero, List.getElem_replicate]
    | 1 => first | omega | simp only [packSVal, SByte.ok, byteOf, hv, List.getElem_cons_succ, List.getElem_cons_zero, List.getElem_replicate]
    | 2 => first | omega | simp only [packSVal, SByte.ok, byteOf, hv, List.getElem_cons_succ, List.getElem_cons_zero]
    | 3 => first | omega | simp only [packSVal, SByte.ok, byteOf, hv, List.getElem_cons_succ, List.getElem_cons_zero]
    | _ + 4 => omega
  | unk =>
    refine ⟨by simp [packSVal], fun i hi => ?_⟩
    match i with
    | 0 | 1 | 2 | 3 => first | omega | simp [packSVal, SByte.ok]
    | _ + 4 => omega

theorem MemTree.get_putList (m : MemTree) (xs : List (Nat × SByte)) (q : Nat) :
    (m.putList xs).get q = (xs.reverse.lookup q).orElse (fun _ => m.get q) := by
  induction xs generalizing m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [MemTree.putList, ih, List.reverse_cons, List.lookup_append, MemTree.get_put]
    cases htl : tl.reverse.lookup q with
    | some _ => rfl
    | none =>
      simp only [Option.orElse_none, List.lookup]
      cases hqk : (q == k) <;> simp

private theorem store_mem_frame {env : Nat → Nat} {b0 b : C3.Board} {st : SymState}
    (hm : Matches env b0 b st) {p n v : Nat} {sv : SVal}
    (hn : n = 1 ∨ n = 2 ∨ n = 4) (hv : sv.ok env (mask v))
    (hne : p ≠ 0x60000000) (hmap : C3.mapped b p n true = true) :
    let changes := (List.range n).map fun i => (p + i, C3.tx (v / 256 ^ i))
    let b' : C3.Board := {b with writes := changes ++ b.writes}
    let upd := placeBytes p (packSVal n sv)
    C3.store b p n v = some b' ∧
    (∀ a sb, (st.mem.putList upd).get a = some sb →
      ∃ by_, C3.byteAt b' a = some by_ ∧ sb.ok env by_) ∧
    (∀ a, (st.dirty.putList upd).get a = none → C3.byteAt b' a = C3.byteAt b0 a) ∧
    (∀ a sb, (st.dirty.putList upd).get a = some sb →
      (st.mem.putList upd).get a = some sb) := by
  have hst : C3.store b p n v = some {b with writes := ((List.range n).map fun i => (p + i, C3.tx (v / 256 ^ i))) ++ b.writes} := by
    have hneq : (p == 0x60000000 && n == 4) = false := by
      have : (p == 0x60000000) = false := by cases e : (p == 0x60000000) <;> simp_all
      simp [this]
    simp [C3.store, hneq, hmap, guard]
  obtain ⟨hplen, hpok⟩ := packSVal_matches hn hv
  have htx_mask : ∀ i, i < n → C3.tx (v / 256 ^ i) = C3.tx (mask v / 256 ^ i) := by
    intro i hi
    have hi4 : i < 4 := by rcases hn with rfl | rfl | rfl <;> omega
    exact Fin.ext (byte_div_mask v i hi4)
  have hbyte_upd : ∀ a,
      (∀ sb, (placeBytes p (packSVal n sv)).reverse.lookup a = some sb →
        ∃ by_, (((List.range n).map fun i => (p + i, C3.tx (v / 256 ^ i))).lookup a) = some by_ ∧ sb.ok env by_) ∧
      ((placeBytes p (packSVal n sv)).reverse.lookup a = none →
        (((List.range n).map fun i => (p + i, C3.tx (v / 256 ^ i))).lookup a) = none) := by
    intro a
    rcases hn with rfl | rfl | rfl
    · have h1 : (packSVal 1 sv).length = 1 := hplen
      rcases hpk : packSVal 1 sv with _ | ⟨s0, _ | _⟩ <;> simp [hpk] at h1
      have h0 := hpok 0 (by omega); simp only [hpk] at h0
      have hrange1 : List.range 1 = [0] := rfl
      constructor
      · intro sb hlu
        simp only [placeBytes, List.zipIdx, List.map, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.lookup, Nat.add_zero] at hlu
        split at hlu
        · rename_i heq
          obtain rfl := Option.some.inj hlu
          exact ⟨C3.tx (v / 256 ^ 0), by simp only [hrange1, List.map, List.lookup, Nat.add_zero, heq],
            by rw [htx_mask 0 (by omega)]; exact h0⟩
        · contradiction
      · intro hnone
        simp only [placeBytes, List.zipIdx, List.map, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.lookup, Nat.add_zero] at hnone
        split at hnone
        · contradiction
        · rename_i hne0; simp [hrange1, List.lookup, hne0]
    · have h2 : (packSVal 2 sv).length = 2 := hplen
      rcases hpk : packSVal 2 sv with _ | ⟨s0, _ | ⟨s1, _ | _⟩⟩ <;> simp [hpk] at h2
      have h0 := hpok 0 (by omega); have h1 := hpok 1 (by omega)
      simp only [hpk] at h0 h1
      have hrange2 : List.range 2 = [0, 1] := rfl
      constructor
      · intro sb hlu
        simp only [placeBytes, List.zipIdx, List.map, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, List.lookup, Nat.add_zero] at hlu
        by_cases ha1 : (a == p + 1) = true
        · simp only [ha1, Option.some.injEq] at hlu; subst hlu
          have ha0 : (a == p) = false := by
            have := eq_of_beq ha1; cases e : (a == p) <;> simp_all <;> omega
          exact ⟨C3.tx (v / 256 ^ 1), by simp only [hrange2, List.map, List.lookup, Nat.add_zero, ha0, ha1],
            by rw [htx_mask 1 (by omega)]; exact h1⟩
        · have ha1f : (a == p + 1) = false := Bool.eq_false_iff.mpr ha1
          simp only [ha1f] at hlu
          by_cases ha0 : (a == p) = true
          · simp only [ha0, Option.some.injEq] at hlu; subst hlu
            exact ⟨C3.tx (v / 256 ^ 0), by simp only [hrange2, List.map, List.lookup, Nat.add_zero, ha0],
              by rw [htx_mask 0 (by omega)]; exact h0⟩
          · simp [ha0] at hlu
      · intro hnone
        simp only [placeBytes, List.zipIdx, List.map, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, List.lookup, Nat.add_zero] at hnone
        by_cases ha1 : (a == p + 1) = true
        · simp [ha1] at hnone
        · by_cases ha0 : (a == p) = true
          · simp [ha1, ha0] at hnone
          · simp [hrange2, List.lookup, ha0, ha1]
    · have h4 : (packSVal 4 sv).length = 4 := hplen
      rcases hpk : packSVal 4 sv with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | _⟩⟩⟩⟩ <;> simp [hpk] at h4
      have h0 := hpok 0 (by omega); have h1 := hpok 1 (by omega)
      have h2 := hpok 2 (by omega); have h3 := hpok 3 (by omega)
      simp only [hpk] at h0 h1 h2 h3
      have hrange4 : List.range 4 = [0, 1, 2, 3] := rfl
      constructor
      · intro sb hlu
        simp only [placeBytes, List.zipIdx, List.map, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, List.lookup, Nat.add_zero] at hlu
        by_cases ha3 : (a == p + 3) = true
        · simp only [ha3, Option.some.injEq] at hlu; subst hlu
          have ha0 : (a == p) = false := by have := eq_of_beq ha3; cases e : (a == p) <;> simp_all <;> omega
          have ha1 : (a == p + 1) = false := by have := eq_of_beq ha3; cases e : (a == p + 1) <;> simp_all <;> omega
          have ha2 : (a == p + 2) = false := by have := eq_of_beq ha3; cases e : (a == p + 2) <;> simp_all <;> omega
          exact ⟨C3.tx (v / 256 ^ 3), by simp only [hrange4, List.map, List.lookup, Nat.add_zero, ha0, ha1, ha2, ha3],
            by rw [htx_mask 3 (by omega)]; exact h3⟩
        · have ha3f : (a == p + 3) = false := Bool.eq_false_iff.mpr ha3
          simp only [ha3f] at hlu
          by_cases ha2 : (a == p + 2) = true
          · simp only [ha2, Option.some.injEq] at hlu; subst hlu
            have ha0 : (a == p) = false := by have := eq_of_beq ha2; cases e : (a == p) <;> simp_all <;> omega
            have ha1 : (a == p + 1) = false := by have := eq_of_beq ha2; cases e : (a == p + 1) <;> simp_all <;> omega
            exact ⟨C3.tx (v / 256 ^ 2), by simp only [hrange4, List.map, List.lookup, Nat.add_zero, ha0, ha1, ha2],
              by rw [htx_mask 2 (by omega)]; exact h2⟩
          · have ha2f : (a == p + 2) = false := Bool.eq_false_iff.mpr ha2
            simp only [ha2f] at hlu
            by_cases ha1 : (a == p + 1) = true
            · simp only [ha1, Option.some.injEq] at hlu; subst hlu
              have ha0 : (a == p) = false := by have := eq_of_beq ha1; cases e : (a == p) <;> simp_all <;> omega
              exact ⟨C3.tx (v / 256 ^ 1), by simp only [hrange4, List.map, List.lookup, Nat.add_zero, ha0, ha1],
                by rw [htx_mask 1 (by omega)]; exact h1⟩
            · have ha1f : (a == p + 1) = false := Bool.eq_false_iff.mpr ha1
              simp only [ha1f] at hlu
              by_cases ha0 : (a == p) = true
              · simp only [ha0, Option.some.injEq] at hlu; subst hlu
                exact ⟨C3.tx (v / 256 ^ 0), by simp only [hrange4, List.map, List.lookup, Nat.add_zero, ha0],
                  by rw [htx_mask 0 (by omega)]; exact h0⟩
              · simp [ha0] at hlu
      · intro hnone
        simp only [placeBytes, List.zipIdx, List.map, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, List.lookup, Nat.add_zero] at hnone
        by_cases ha3 : (a == p + 3) = true
        · simp [ha3] at hnone
        · by_cases ha2 : (a == p + 2) = true
          · simp [ha3, ha2] at hnone
          · by_cases ha1 : (a == p + 1) = true
            · simp [ha3, ha2, ha1] at hnone
            · by_cases ha0 : (a == p) = true
              · simp [ha3, ha2, ha1, ha0] at hnone
              · simp [hrange4, List.lookup, ha0, ha1, ha2, ha3]
  refine ⟨hst, ?_, ?_, ?_⟩
  · intro a sb hlu
    rw [MemTree.get_putList] at hlu
    cases hrev : (placeBytes p (packSVal n sv)).reverse.lookup a with
    | some sb' =>
      rw [hrev] at hlu; simp only [Option.orElse_some, Option.some.injEq] at hlu; subst hlu
      obtain ⟨by_, hch, hok'⟩ := (hbyte_upd a).1 _ hrev
      exact ⟨by_, by simp [C3.byteAt, List.lookup_append, hch], hok'⟩
    | none =>
      rw [hrev] at hlu; simp only [Option.orElse_none] at hlu
      have hchn := (hbyte_upd a).2 hrev
      obtain ⟨by_, hba, hok'⟩ := hm.mem a sb hlu
      exact ⟨by_, by simp only [C3.byteAt, List.lookup_append, hchn] at hba ⊢; exact hba, hok'⟩
  · intro a hnone
    rw [MemTree.get_putList] at hnone
    cases hrev : (placeBytes p (packSVal n sv)).reverse.lookup a with
    | some _ => rw [hrev] at hnone; simp at hnone
    | none =>
      rw [hrev] at hnone; simp only [Option.orElse_none] at hnone
      have hchn := (hbyte_upd a).2 hrev
      simpa [C3.byteAt, List.lookup_append, hchn] using hm.frame a hnone
  · intro a sb hlu
    rw [MemTree.get_putList] at hlu ⊢
    cases hrev : (placeBytes p (packSVal n sv)).reverse.lookup a with
    | some sb' => rw [hrev] at hlu; exact hlu
    | none =>
      rw [hrev] at hlu
      simp only [Option.orElse_none] at hlu ⊢
      exact hm.dirtyMem a sb hlu

private theorem alu_exec_eq {s : State} {w : Nat} {i : Instr} {d : Reg} {v : Nat}
    (clean : s.trap = none) (hrun : exec i s = some (next (write s d v)))
    (hdata : C.execute w i s = C.data w s (exec i s)) :
    C.execute w i s = some {write s d v with pc := mask (s.pc + w)} := by
  rw [hdata, hrun]
  by_cases hw : w = 4
  · subst hw; simp [C.data, Machine.RiscV.next, write_pc]
  · simp [C.data, hw, Machine.RiscV.next, write_trap, clean]

private theorem evalALU_sound_0 {s : State} {w : Nat} {i : Instr} {d : Reg} {v : Nat}
    (clean : s.trap = none) (hsrc : aluSrc i = some (none, none))
    (heval : evalALU s.pc i 0 0 = some (d, v)) :
    C.execute w i s = some {write s d v with pc := mask (s.pc + w)} := by
  cases i <;> simp [aluSrc] at hsrc
  all_goals
    simp only [evalALU, Option.some.injEq, Prod.mk.injEq] at heval
    obtain ⟨rfl, rfl⟩ := heval
    exact alu_exec_eq clean rfl rfl

private theorem evalALU_sound_1 {s : State} {w : Nat} {i : Instr} {a d : Reg} {v : Nat}
    (clean : s.trap = none) (hsrc : aluSrc i = some (some a, none))
    (heval : evalALU s.pc i (read s a) 0 = some (d, v)) :
    C.execute w i s = some {write s d v with pc := mask (s.pc + w)} := by
  cases i <;> simp [aluSrc] at hsrc
  all_goals
    subst hsrc
    simp only [evalALU, Option.some.injEq, Prod.mk.injEq] at heval
    obtain ⟨rfl, rfl⟩ := heval
    exact alu_exec_eq clean rfl rfl

private theorem evalALU_sound_2 {s : State} {w : Nat} {i : Instr} {a b d : Reg} {v : Nat}
    (clean : s.trap = none) (hsrc : aluSrc i = some (some a, some b))
    (heval : evalALU s.pc i (read s a) (read s b) = some (d, v)) :
    C.execute w i s = some {write s d v with pc := mask (s.pc + w)} := by
  cases i <;> simp [aluSrc] at hsrc
  all_goals
    obtain ⟨rfl, rfl⟩ := hsrc
    simp only [evalALU, Option.some.injEq, Prod.mk.injEq] at heval
    obtain ⟨rfl, rfl⟩ := heval
    apply alu_exec_eq clean _ rfl
    simp only [exec]; try (split <;> rfl)

private theorem evalALU_unk_sound {s : State} {w : Nat} {i : Instr} {oa ob : Option Reg} {d : Reg}
    (clean : s.trap = none) (hsrc : aluSrc i = some (oa, ob)) (hd : aluDest i = some d) :
    ∃ v, C.execute w i s = some {write s d v with pc := mask (s.pc + w)} := by
  cases i <;> simp [aluSrc] at hsrc
  all_goals
    simp only [aluDest, Option.some.injEq] at hd; subst hd
  case div _ a b =>
    by_cases h0 : read s b = 0
    · exact ⟨modulus - 1, alu_exec_eq clean (by simp [exec, h0]) rfl⟩
    · exact ⟨unsigned (Int.tdiv (signed32 (read s a)) (signed32 (read s b))), alu_exec_eq clean (by simp [exec, h0]) rfl⟩
  case divu _ a b =>
    by_cases h0 : read s b = 0
    · exact ⟨modulus - 1, alu_exec_eq clean (by simp [exec, h0]) rfl⟩
    · exact ⟨read s a / read s b, alu_exec_eq clean (by simp [exec, h0]) rfl⟩
  case rem _ a b =>
    by_cases h0 : read s b = 0
    · exact ⟨read s a, alu_exec_eq clean (by simp [exec, h0]) rfl⟩
    · exact ⟨unsigned (Int.tmod (signed32 (read s a)) (signed32 (read s b))), alu_exec_eq clean (by simp [exec, h0]) rfl⟩
  case remu _ a b =>
    by_cases h0 : read s b = 0
    · exact ⟨read s a, alu_exec_eq clean (by simp [exec, h0]) rfl⟩
    · exact ⟨read s a % read s b, alu_exec_eq clean (by simp [exec, h0]) rfl⟩
  all_goals exact ⟨_, alu_exec_eq clean rfl rfl⟩

private theorem exec_not_mem_alu {b : C3.Board} {w : Nat} {i : Instr} {oa ob : Option Reg}
    (hsrc : aluSrc i = some (oa, ob)) :
    C3.execute b w i = (C.execute w i b.cpu).map (fun cpu => {b with cpu := cpu}) := by
  cases i <;> simp only [aluSrc, reduceCtorEq] at hsrc <;> rfl

/-- Helper handling the generic ALU fallback (`symExecALU`). -/
private theorem symExecALU_sound
    {env : Nat → Nat} {b0 b : C3.Board} {st st' : SymState} {pc w : Nat} {i : Instr}
    (hbpc : b.cpu.pc = pc) (hm : Matches env b0 b st)
    (hcase : symExecALU pc w i st = some st') :
    ∃ b', C3.execute b w i = some b' ∧ Matches env b0 b' st' := by
  simp only [symExecALU, Option.bind_eq_bind, Option.bind_eq_some_iff] at hcase
  obtain ⟨⟨oa, ob⟩, hsrc, vd, hvd, hbody⟩ := hcase
  have hcm := exec_not_mem_alu (b := b) (w := w) hsrc
  have finish : ∀ (d : Reg) (v : Nat) (sv : SVal),
      C.execute w i b.cpu = some {write b.cpu d v with pc := mask (b.cpu.pc + w)} →
      sv.ok env (mask v) →
      st' = {st with pc := .lit (mask (pc + w)), regs := st.wr d sv} →
      ∃ b', C3.execute b w i = some b' ∧ Matches env b0 b' st' := by
    intro d v sv hce hv rfl
    refine ⟨{b with cpu := {write b.cpu d v with pc := mask (b.cpu.pc + w)}},
      by rw [hcm, hce]; rfl, ?_⟩
    refine ⟨by simp [write_halted, hm.halted], by simp [write_trap, hm.trap],
      by simp [SPC.ok, hbpc], ?_, hm.regions, hm.io, hm.mem, hm.frame,
      by simpa only [gpioTrace, C.fall, write_events, List.filter_append, List.filter,
          gpioStore, Bool.false_eq_true, ↓reduceIte, List.append_nil] using hm.trace, hm.dirtyMem⟩
    intro r
    have := regs_after_wr (pc' := .lit (mask (pc + w))) (d := d) hm.regs hv r
    simpa [Machine.RiscV.read] using this
  cases oa with
  | none =>
    cases ob with
    | none =>
      simp only [Option.map_none, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hbody
      obtain ⟨⟨d, v⟩, hev, rfl⟩ := hbody
      rw [← hbpc] at hev
      exact finish d v (.lit v) (evalALU_sound_0 hm.trap hsrc hev) rfl rfl
    | some b_ =>
      simp only [Option.map_none, Option.map_some, Option.pure_def, Option.some.injEq] at hbody
      subst hbody
      obtain ⟨v, hce⟩ := evalALU_unk_sound (w := w) hm.trap hsrc hvd
      exact finish vd v .unk hce trivial rfl
  | some a_ =>
    cases ob with
    | none =>
      cases ha : st.rd a_ with
      | lit va =>
        simp only [ha, Option.map_some, Option.map_none,
          Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hbody
        obtain ⟨⟨d, v⟩, hev, rfl⟩ := hbody
        have haeq := rd_lit_eq hm ha
        rw [← hbpc, ← haeq] at hev
        exact finish d v (.lit v) (evalALU_sound_1 hm.trap hsrc hev) rfl rfl
      | sym _ | unk =>
        simp only [ha, Option.map_some, Option.map_none, Option.pure_def, Option.some.injEq] at hbody
        subst hbody
        obtain ⟨v, hce⟩ := evalALU_unk_sound (w := w) hm.trap hsrc hvd
        exact finish vd v .unk hce trivial rfl
    | some b_ =>
      cases ha : st.rd a_ with
      | lit va =>
        cases hx : st.rd b_ with
        | lit vb =>
          simp only [ha, hx, Option.map_some,
            Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hbody
          obtain ⟨⟨d, v⟩, hev, rfl⟩ := hbody
          have haeq := rd_lit_eq hm ha; have hxeq := rd_lit_eq hm hx
          rw [← hbpc, ← haeq, ← hxeq] at hev
          exact finish d v (.lit v) (evalALU_sound_2 hm.trap hsrc hev) rfl rfl
        | sym _ | unk =>
          simp only [ha, hx, Option.map_some, Option.pure_def, Option.some.injEq] at hbody
          subst hbody
          obtain ⟨v, hce⟩ := evalALU_unk_sound (w := w) hm.trap hsrc hvd
          exact finish vd v .unk hce trivial rfl
      | sym _ | unk =>
        simp only [ha, Option.map_some, Option.pure_def, Option.some.injEq] at hbody
        subst hbody
        obtain ⟨v, hce⟩ := evalALU_unk_sound (w := w) hm.trap hsrc hvd
        exact finish vd v .unk hce trivial rfl

private theorem finishLoad_sound {perm : Nat → Nat → Bool → Bool}
    {env : Nat → Nat} {b0 b : C3.Board} {st st' : SymState} {pc w : Nat} {i : Instr}
    (hpermB : PermOk b perm) (hbpc : b.cpu.pc = pc) (hm : Matches env b0 b st)
    (d a : Reg) (imm : Int) (n : Nat) (signExt : Bool) (ext : Nat → Nat)
    (hn : n = 1 ∨ n = 2 ∨ (n = 4 ∧ signExt = false))
    (hext : ∀ v, ext v = if !signExt then v else if n = 1 then unsigned (sext 8 v) else unsigned (sext 16 v))
    (hExec : C3.execute b w i = C3.readMem b w d a imm n ext)
    (hcase : (do
      let .lit va := st.rd a | none
      let p := addrLit va imm
      guard (perm p n false)
      let bs ← SymRead st.mem p n
      return {st with pc := .lit (mask (pc + w)), regs := st.wr d (unpackSVal n signExt bs)}) = some st') :
    ∃ b', C3.execute b w i = some b' ∧ Matches env b0 b' st' := by
  cases ha : st.rd a with
  | sym _ => simp [ha] at hcase
  | unk => simp [ha] at hcase
  | lit va =>
    simp only [ha, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcase
    obtain ⟨_, hpg, bs, hbs, rfl⟩ := hcase
    have hpTrue : perm (addrLit va imm) n false = true := of_guard_some hpg
    have hmap := (hpermB _ _ _ hpTrue).2
    obtain ⟨raw, hlen, hld, hok⟩ := load_of_symRead hm hmap hbs
    have haddr : addr b.cpu a imm = addrLit va imm := addr_eq_addrLit hm ha imm
    have hrm : C3.readMem b w d a imm n ext =
        some {b with cpu := {C.fall w (write b.cpu d (ext ((raw.zipIdx.map fun (x, i) => x.val * 256 ^ i).sum))) with
          events := (C.fall w (write b.cpu d (ext ((raw.zipIdx.map fun (x, i) => x.val * 256 ^ i).sum)))).events ++
            [.load (addrLit va imm) n]}} := by
      simp [C3.readMem, haddr, hld]
    refine ⟨_, by rw [hExec, hrm], ?_⟩
    refine ⟨by simp [C.fall, write_halted, hm.halted], by simp [C.fall, write_trap, hm.trap],
      by simp [SPC.ok, C.fall, write_pc, hbpc], ?_, hm.regions, hm.io, hm.mem, hm.frame,
      by simpa only [gpioTrace, C.fall, write_events, List.filter_append, List.filter,
          gpioStore, Bool.false_eq_true, ↓reduceIte, List.append_nil] using hm.trace, hm.dirtyMem⟩
    have hv := unpack_sound hn hlen hok (symRead_len hbs)
    dsimp only at hv
    rw [← hext] at hv
    intro r
    have := regs_after_wr (pc' := .lit (mask (pc + w))) (d := d) hm.regs hv r
    simpa [C.fall, Machine.RiscV.read] using this

private theorem finishStore_sound {perm : Nat → Nat → Bool → Bool}
    {env : Nat → Nat} {b0 b : C3.Board} {st st' : SymState} {pc w : Nat} {i : Instr}
    (hpermB : PermOk b perm) (hbpc : b.cpu.pc = pc) (hm : Matches env b0 b st)
    (a x : Reg) (imm : Int) (n : Nat)
    (hn : n = 1 ∨ n = 2 ∨ n = 4)
    (hExec : C3.execute b w i = C3.writeMem b w a x imm n)
    (hcase : (do
      let .lit va := st.rd a | none
      let p := addrLit va imm
      guard (perm p n true)
      let upd := placeBytes p (packSVal n (st.rd x))
      return {st with pc := .lit (mask (pc + w)), mem := st.mem.putList upd, dirty := st.dirty.putList upd, gpio := recordStore st.gpio p n (st.rd x)}) = some st') :
    ∃ b', C3.execute b w i = some b' ∧ Matches env b0 b' st' := by
  cases ha : st.rd a with
  | sym _ => simp [ha] at hcase
  | unk => simp [ha] at hcase
  | lit va =>
    simp only [ha, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcase
    obtain ⟨_, hpg, rfl⟩ := hcase
    have hpTrue : perm (addrLit va imm) n true = true := of_guard_some hpg
    obtain ⟨hne, hmap⟩ := hpermB _ _ _ hpTrue
    have hv : (st.rd x).ok env (mask (read b.cpu x)) := by
      rw [mask_read]; exact hm.regs x
    obtain ⟨hst, hmem', hframe', hdirty'⟩ := store_mem_frame hm hn hv (hne rfl) hmap
    have haddr : addr b.cpu a imm = addrLit va imm := addr_eq_addrLit hm ha imm
    have hwm : C3.writeMem b w a x imm n =
        some {{b with writes := ((List.range n).map fun i => (addrLit va imm + i, C3.tx (read b.cpu x / 256 ^ i))) ++ b.writes} with
          cpu := {C.fall w b.cpu with events := (C.fall w b.cpu).events ++ [.store (addrLit va imm) n (read b.cpu x)]}} := by
      simp [C3.writeMem, haddr, hst]
    refine ⟨_, by rw [hExec, hwm], ?_⟩
    refine ⟨by simp [C.fall, hm.halted], by simp [C.fall, hm.trap],
      by simp [SPC.ok, C.fall, hbpc], ?_, hm.regions, hm.io, hmem', hframe',
        store_trace hm (addrLit va imm) n _ (hm.regs x), hdirty'⟩
    intro r
    exact hm.regs r

private theorem finishBranch_sound {env : Nat → Nat} {b0 b : C3.Board} {st st' : SymState}
    {pc w : Nat} {i : Instr} (hbpc : b.cpu.pc = pc) (hm : Matches env b0 b st)
    (imm : Int) (cond : Prop) [Decidable cond] (bcond : Bool)
    (hExec : C3.execute b w i = (C.choose b.cpu w imm cond).map (fun cpu => {b with cpu := cpu}))
    (hbc : bcond = true ↔ cond)
    (hst : st' = {st with pc := .lit (if bcond then unsigned (Int.ofNat pc + imm) else mask (pc + w))}) :
    ∃ b', C3.execute b w i = some b' ∧ Matches env b0 b' st' := by
  subst hst
  refine ⟨_, by rw [hExec]; rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, hm.regions, hm.io, hm.mem, hm.frame,
    by simp only [gpioTrace, branch, C.fall]; split <;> exact hm.trace, hm.dirtyMem⟩
  · simp only [branch, C.fall]; split <;> exact hm.halted
  · simp only [branch, C.fall]; split <;> exact hm.trap
  · simp only [branch, C.fall, SPC.ok, hbpc]
    by_cases hc : cond
    · have hbt : bcond = true := hbc.mpr hc
      simp [hc, hbt]
    · have hbf : bcond = false := by cases e : bcond <;> simp_all
      simp [hc, hbf]
  · intro r
    simp only [branch, C.fall]
    split <;> exact hm.regs r

private theorem finishALU_sound {env : Nat → Nat} {b0 b : C3.Board} {st st' : SymState}
    {pc w : Nat} {i : Instr} (hbpc : b.cpu.pc = pc) (hm : Matches env b0 b st)
    (d : Reg) (v : Nat) (sv : SVal)
    (hExec : C3.execute b w i = some {b with cpu := {write b.cpu d v with pc := mask (b.cpu.pc + w)}})
    (hv : sv.ok env (mask v))
    (hst : st' = {st with pc := .lit (mask (pc + w)), regs := st.wr d sv}) :
    ∃ b', C3.execute b w i = some b' ∧ Matches env b0 b' st' := by
  subst hst
  refine ⟨_, hExec, ?_⟩
  refine ⟨by simp [write_halted, hm.halted], by simp [write_trap, hm.trap],
    by simp [SPC.ok, hbpc], ?_, hm.regions, hm.io, hm.mem, hm.frame,
      by simpa only [gpioTrace, C.fall, write_events, List.filter_append, List.filter,
          gpioStore, Bool.false_eq_true, ↓reduceIte, List.append_nil] using hm.trace, hm.dirtyMem⟩
  intro r
  have := regs_after_wr (pc' := .lit (mask (pc + w))) (d := d) hm.regs hv r
  simpa [Machine.RiscV.read] using this

private theorem unsigned_signed32 {v : Nat} (hv : v < 4294967296) : unsigned (signed32 v) = v := by
  unfold unsigned signed32 sext modulus
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have h31 : (2 : Nat) ^ (32 - 1) = 2147483648 := by decide
  rw [h32, h31]
  by_cases h : v % 4294967296 < 2147483648
  · simp only [h, ↓reduceIte, Int.ofNat_eq_natCast]; omega
  · simp only [h, ↓reduceIte, Int.ofNat_eq_natCast]; omega

/-- Helper for standard `C3.execute` step soundness. -/
private theorem symExecStd_sound {perm : Nat → Nat → Bool → Bool}
    {env : Nat → Nat} {b0 b : C3.Board} {st st' : SymState} {pc w : Nat} {i : Instr}
    (hpermB : PermOk b perm) (heven : SymEven env)
    (hbpc : b.cpu.pc = pc) (hm : Matches env b0 b st)
    (hs : symExecStd perm pc w i st = some st') :
    ∃ b', C3.execute b w i = some b' ∧ Matches env b0 b' st' := by
  cases i
  case lb d a imm => exact finishLoad_sound hpermB hbpc hm d a imm 1 true (fun z => unsigned (sext 8 z)) (Or.inl rfl) (fun _ => rfl) rfl hs
  case lbu d a imm => exact finishLoad_sound hpermB hbpc hm d a imm 1 false id (Or.inl rfl) (fun _ => rfl) rfl hs
  case lh d a imm => exact finishLoad_sound hpermB hbpc hm d a imm 2 true (fun z => unsigned (sext 16 z)) (Or.inr (Or.inl rfl)) (fun _ => rfl) rfl hs
  case lhu d a imm => exact finishLoad_sound hpermB hbpc hm d a imm 2 false id (Or.inr (Or.inl rfl)) (fun _ => rfl) rfl hs
  case lw d a imm => exact finishLoad_sound hpermB hbpc hm d a imm 4 false id (Or.inr (Or.inr ⟨rfl, rfl⟩)) (fun _ => rfl) rfl hs
  case sb a x imm => exact finishStore_sound hpermB hbpc hm a x imm 1 (Or.inl rfl) rfl hs
  case sh a x imm => exact finishStore_sound hpermB hbpc hm a x imm 2 (Or.inr (Or.inl rfl)) rfl hs
  case sw a x imm => exact finishStore_sound hpermB hbpc hm a x imm 4 (Or.inr (Or.inr rfl)) rfl hs
  case jal d imm =>
    simp only [symExecStd, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hs
    obtain ⟨_, hev, rfl⟩ := hs
    have hmod : unsigned ((pc : Int) + imm) % 2 = 0 := eq_of_beq (of_guard_some hev)
    refine ⟨{b with cpu := {write b.cpu d (pc + w) with pc := unsigned (Int.ofNat pc + imm)}},
      by simp [C3.execute, C.execute, C.jumpTo, hbpc, hmod], ?_⟩
    refine ⟨by simp [write_halted, hm.halted], by simp [write_trap, hm.trap],
      by simp [SPC.ok], ?_, hm.regions, hm.io, hm.mem, hm.frame,
      by simpa only [gpioTrace, C.fall, write_events, List.filter_append, List.filter,
          gpioStore, Bool.false_eq_true, ↓reduceIte, List.append_nil] using hm.trace, hm.dirtyMem⟩
    intro r
    have := regs_after_wr (pc' := .lit (unsigned (Int.ofNat pc + imm))) hm.regs
      (d := d) (v := pc + w) (sv := .lit (pc + w)) rfl r
    simpa [Machine.RiscV.read] using this
  case jalr d a imm =>
    simp only [symExecStd] at hs
    cases ha : st.rd a with
    | unk => simp [ha] at hs
    | lit va =>
      simp only [ha, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hs
      obtain ⟨_, hev, rfl⟩ := hs
      have hmod : (addrLit va imm &&& 0xfffffffe) % 2 = 0 := eq_of_beq (of_guard_some hev)
      have haddr := addr_eq_addrLit hm ha imm
      refine ⟨{b with cpu := {write b.cpu d (pc + w) with pc := addrLit va imm &&& 0xfffffffe}},
        by simp [C3.execute, C.execute, C.jumpTo, hbpc, haddr, hmod], ?_⟩
      refine ⟨by simp [write_halted, hm.halted], by simp [write_trap, hm.trap],
        by simp [SPC.ok], ?_, hm.regions, hm.io, hm.mem, hm.frame,
      by simpa only [gpioTrace, C.fall, write_events, List.filter_append, List.filter,
          gpioStore, Bool.false_eq_true, ↓reduceIte, List.append_nil] using hm.trace, hm.dirtyMem⟩
      intro r
      have := regs_after_wr (pc' := .lit (addrLit va imm &&& 0xfffffffe)) hm.regs
        (d := d) (v := pc + w) (sv := .lit (pc + w)) rfl r
      simpa [Machine.RiscV.read] using this
    | sym id =>
      simp only [ha, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hs
      obtain ⟨_, hcond, rfl⟩ := hs
      have hcT : ((d == 0 && imm == 0) && id == 1) = true := of_guard_some hcond
      have hd0 : d = 0 := eq_of_beq ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcT).1).1
      have himm0 : imm = 0 := eq_of_beq ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcT).1).2
      have hid1 : id = 1 := eq_of_beq ((Bool.and_eq_true _ _).mp hcT).2
      subst hd0; subst himm0; subst hid1
      have haeq : read b.cpu a = mask (env 1) := rd_sym_eq hm ha
      have haddr : addr b.cpu a 0 = mask (env 1) := by
        have hlt : mask (env 1) < 4294967296 := Nat.mod_lt _ (by decide)
        unfold addr
        rw [haeq, Int.add_zero]
        exact unsigned_signed32 hlt
      have hevId : mask (env 1) % 2 = 0 := heven
      have hand : mask (env 1) &&& 0xfffffffe = mask (env 1) := by
        have hlt : mask (env 1) < 2 ^ 32 := Nat.mod_lt _ (by decide)
        have hbit : (mask (env 1)).testBit 0 = false := by
          rw [Nat.testBit_zero]; simp [hevId]
        apply Nat.eq_of_testBit_eq
        intro k
        rw [Nat.testBit_and]
        by_cases hk : k = 0
        · subst hk; simp [hbit]
        · by_cases hk32 : k < 32
          · have : (0xfffffffe : Nat).testBit k = true := by
              match k with
              | 0 => omega
              | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
              | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => decide
              | _ + 32 => omega
            simp [this]
          · have hlt2k : mask (env 1) < 2 ^ k :=
              Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
            have : (mask (env 1)).testBit k = false := Nat.testBit_lt_two_pow hlt2k
            simp [this]
      refine ⟨{b with cpu := {write b.cpu 0 (pc + w) with pc := mask (env 1)}},
        by simp [C3.execute, C.execute, C.jumpTo, hbpc, haddr, hand, hevId], ?_⟩
      refine ⟨by simp [write_halted, hm.halted], by simp [write_trap, hm.trap],
        by simp [SPC.ok], ?_, hm.regions, hm.io, hm.mem, hm.frame,
      by simpa only [gpioTrace, C.fall, write_events, List.filter_append, List.filter,
          gpioStore, Bool.false_eq_true, ↓reduceIte, List.append_nil] using hm.trace, hm.dirtyMem⟩
      intro r
      have hr := hm.regs r
      simpa only [Machine.RiscV.write, ↓reduceIte, Machine.RiscV.read, SymState.rd] using hr
  case beq a x imm =>
    simp only [symExecStd] at hs
    cases ha : st.rd a <;> cases hx : st.rd x <;> simp [ha, hx] at hs
    rename_i va vx; subst hs
    have haeq := rd_lit_eq hm ha; have hxeq := rd_lit_eq hm hx
    exact finishBranch_sound hbpc hm imm _ (mask va == mask vx) rfl (by simp [haeq, hxeq]) (by simp)
  case bne a x imm =>
    simp only [symExecStd] at hs
    cases ha : st.rd a <;> cases hx : st.rd x <;> simp [ha, hx] at hs
    rename_i va vx; subst hs
    have haeq := rd_lit_eq hm ha; have hxeq := rd_lit_eq hm hx
    exact finishBranch_sound hbpc hm imm _ (mask va != mask vx) rfl (by simp [haeq, hxeq, bne]) (by simp)
  case blt a x imm =>
    simp only [symExecStd] at hs
    cases ha : st.rd a <;> cases hx : st.rd x <;> simp [ha, hx] at hs
    rename_i va vx; subst hs
    have haeq := rd_lit_eq hm ha; have hxeq := rd_lit_eq hm hx
    exact finishBranch_sound hbpc hm imm _ (decide (signed32 (mask va) < signed32 (mask vx))) rfl (by simp [haeq, hxeq]) (by simp)
  case bge a x imm =>
    simp only [symExecStd] at hs
    cases ha : st.rd a <;> cases hx : st.rd x <;> simp [ha, hx] at hs
    rename_i va vx; subst hs
    have haeq := rd_lit_eq hm ha; have hxeq := rd_lit_eq hm hx
    exact finishBranch_sound hbpc hm imm _ (decide (signed32 (mask va) ≥ signed32 (mask vx))) rfl (by simp [haeq, hxeq]) (by simp)
  case bltu a x imm =>
    simp only [symExecStd] at hs
    cases ha : st.rd a <;> cases hx : st.rd x <;> simp [ha, hx] at hs
    rename_i va vx; subst hs
    have haeq := rd_lit_eq hm ha; have hxeq := rd_lit_eq hm hx
    exact finishBranch_sound hbpc hm imm _ (decide (mask va < mask vx)) rfl (by simp [haeq, hxeq]) (by simp)
  case bgeu a x imm =>
    simp only [symExecStd] at hs
    cases ha : st.rd a <;> cases hx : st.rd x <;> simp [ha, hx] at hs
    rename_i va vx; subst hs
    have haeq := rd_lit_eq hm ha; have hxeq := rd_lit_eq hm hx
    exact finishBranch_sound hbpc hm imm _ (decide (mask va ≥ mask vx)) rfl (by simp [haeq, hxeq]) (by simp)
  case fence => simp [symExecStd, symExecALU, aluSrc] at hs
  case ecall => simp [symExecStd, symExecALU, aluSrc] at hs
  case ebreak => simp [symExecStd, symExecALU, aluSrc] at hs
  case addi d a x =>
    cases x with
    | ofNat k =>
      cases k with
      | zero =>
        have hhs : some {st with pc := .lit (mask (pc + w)), regs := st.wr d (st.rd a)} = some st' := hs
        injection hhs with hhs; subst hhs
        have hval : unsigned (signed32 (read b.cpu a)) = read b.cpu a := by
          have hlt : read b.cpu a < 4294967296 := by rw [← mask_read]; exact Nat.mod_lt _ (by decide)
          exact unsigned_signed32 hlt
        have he : C3.execute b w (.addi d a 0) =
            some {b with cpu := {write b.cpu d (read b.cpu a) with pc := mask (b.cpu.pc + w)}} := by
          simp only [C3.execute, Option.map_eq_some_iff]
          exact ⟨_, alu_exec_eq hm.trap (by simp [exec, hval]) rfl, rfl⟩
        exact finishALU_sound hbpc hm d (read b.cpu a) (st.rd a) he (by rw [mask_read]; exact hm.regs a) rfl
      | succ k =>
        exact symExecALU_sound hbpc hm hs
    | negSucc k =>
      exact symExecALU_sound hbpc hm hs
  case add d a x =>
    simp only [symExecStd] at hs
    by_cases ha0 : (a == 0) = true
    · have hae : a = 0 := eq_of_beq ha0
      subst hae
      simp only [ha0, ↓reduceIte, Option.pure_def, Option.some.injEq] at hs; subst hs
      have hval : read b.cpu 0 + read b.cpu x = read b.cpu x := by simp [Machine.RiscV.read]
      have he : C3.execute b w (.add d 0 x) =
          some {b with cpu := {write b.cpu d (read b.cpu x) with pc := mask (b.cpu.pc + w)}} := by
        simp only [C3.execute, Option.map_eq_some_iff]
        exact ⟨_, alu_exec_eq hm.trap (by simp [exec, hval]) rfl, rfl⟩
      exact finishALU_sound hbpc hm d (read b.cpu x) (st.rd x) he (by rw [mask_read]; exact hm.regs x) rfl
    · by_cases hx0 : (x == 0) = true
      · have hxe : x = 0 := eq_of_beq hx0
        subst hxe
        simp only [ha0, Bool.false_eq_true, ↓reduceIte, hx0, Option.pure_def, Option.some.injEq] at hs; subst hs
        have hval : read b.cpu a + read b.cpu 0 = read b.cpu a := by simp [Machine.RiscV.read]
        have he : C3.execute b w (.add d a 0) =
            some {b with cpu := {write b.cpu d (read b.cpu a) with pc := mask (b.cpu.pc + w)}} := by
          simp only [C3.execute, Option.map_eq_some_iff]
          exact ⟨_, alu_exec_eq hm.trap (by simp [exec, hval]) rfl, rfl⟩
        exact finishALU_sound hbpc hm d (read b.cpu a) (st.rd a) he (by rw [mask_read]; exact hm.regs a) rfl
      · simp only [ha0, hx0, Bool.false_eq_true, ↓reduceIte] at hs
        cases ha : st.rd a <;> cases hx : st.rd x <;>
          simp only [ha, hx, Option.pure_def, Option.some.injEq] at hs <;> subst hs
        · rename_i va vx
          have haeq := rd_lit_eq hm ha; have hxeq := rd_lit_eq hm hx
          have he : C3.execute b w (.add d a x) =
              some {b with cpu := {write b.cpu d (mask va + mask vx) with pc := mask (b.cpu.pc + w)}} := by
            simp only [C3.execute, Option.map_eq_some_iff]
            exact ⟨_, alu_exec_eq hm.trap (by simp [exec, haeq, hxeq]) rfl, rfl⟩
          exact finishALU_sound hbpc hm d (mask va + mask vx) (.lit (mask va + mask vx)) he rfl rfl
        all_goals
          have he : C3.execute b w (.add d a x) =
              some {b with cpu := {write b.cpu d (read b.cpu a + read b.cpu x) with pc := mask (b.cpu.pc + w)}} := by
            simp only [C3.execute, Option.map_eq_some_iff]
            exact ⟨_, alu_exec_eq hm.trap (by simp [exec]) rfl, rfl⟩
          exact finishALU_sound hbpc hm d _ .unk he trivial rfl
  all_goals exact symExecALU_sound hbpc hm hs

/-- Main single-step soundness theorem. -/
theorem symStep_sound {code : Nat → Option C.Image} {perm : Nat → Nat → Bool → Bool}
    {unalignedOk : Nat → Bool} {env : Nat → Nat} {b0 b : C3.Board} {st st' : SymState}
    (hperm : PermOk b0 perm) (heven : SymEven env)
    (hm : Matches env b0 b st) (hs : symStep code perm unalignedOk st = some st') :
    ∃ b', boardStep code unalignedOk b = some b' ∧ Matches env b0 b' st' := by
  have hpermB : PermOk b perm := by
    intro p n w hp
    obtain ⟨hne, hmp⟩ := hperm p n w hp
    exact ⟨hne, by simp only [C3.mapped, hm.regions] at hmp ⊢; exact hmp⟩
  cases hpc : st.pc with
  | sym _ => simp [symStep, hpc] at hs
  | lit pc =>
    have hbpc : b.cpu.pc = pc := by have := hm.pc; rw [hpc] at this; exact this
    simp only [symStep, hpc, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨_, hrange, img, hcode, _, hbase, ⟨w, i⟩, hfetch, hbody⟩ := hs
    have hltMod : (pc < modulus && pc % 2 == 0) = true := of_guard_some hrange
    have hbaseT : img.base ≤ pc := of_guard_some hbase
    have hready : (!b.cpu.halted && b.cpu.trap.isNone) = true := by
      simp [hm.halted, hm.trap]
    have hstepStd : C3.step img b .run = C3.execute b w i := by
      have h1 : (img.base ≤ pc && pc < modulus && pc % 2 == 0) = true := by
        simp [hbaseT, hltMod]
      simp [C3.step, hbpc, hready, h1, hfetch, guard]
    by_cases hun : unalignedOk pc = true
    · simp only [hun, ↓reduceIte] at hbody
      cases i with
      | lw d a imm =>
        simp only at hbody
        cases ha : st.rd a with
        | sym _ => simp [ha] at hbody
        | unk => simp [ha] at hbody
        | lit va =>
          simp only [ha] at hbody
          cases ha0 : st.rd 10 with
          | sym _ => simp [ha0] at hbody
          | unk => simp [ha0] at hbody
          | lit a0 =>
            simp only [ha0] at hbody
            have ha0eq : read b.cpu 10 = mask a0 := rd_lit_eq hm ha0
            by_cases hmis : (mask a0 % 4 != 0) = true
            · simp only [hmis, ↓reduceIte, Option.bind_eq_some_iff,
                Option.pure_def, Option.some.injEq] at hbody
              obtain ⟨_, hg1, _, hg2, bs, hbs, rfl⟩ := hbody
              have hcondB : (unalignedOk pc && read b.cpu 10 % 4 != 0) = true := by
                simp [hun, ha0eq, hmis]
              have haddr : addr b.cpu a imm = addrLit va imm := addr_eq_addrLit hm ha imm
              have hpg1 : (addrLit va imm % 4 != 0 && 0x3fc80000 ≤ addrLit va imm &&
                  addrLit va imm + 4 ≤ 0x3fce0000) = true := of_guard_some hg1
              have hpg2 : (perm (addrLit va imm) 1 false && perm (addrLit va imm + 1) 1 false &&
                  perm (addrLit va imm + 2) 1 false && perm (addrLit va imm + 3) 1 false) = true :=
                of_guard_some hg2
              simp only [Bool.and_eq_true] at hpg2
              obtain ⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩ := hpg2
              obtain ⟨raw, hlen, hspec⟩ := mapM_range_symRead hm hbs
              rcases raw with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | _⟩⟩⟩⟩ <;> simp at hlen
              have hl0 : C3.load b (addrLit va imm) 1 = some r0.val := by
                have hb0 := (hspec 0 (by omega)).1; simp only [Nat.add_zero] at hb0
                simp [C3.load, (hpermB _ _ _ hp0).2, guard, List.range_succ, hb0]
              have hl1 : C3.load b (addrLit va imm + 1) 1 = some r1.val := by
                have hb1 := (hspec 1 (by omega)).1
                simp [C3.load, (hpermB _ _ _ hp1).2, guard, List.range_succ, hb1]
              have hl2 : C3.load b (addrLit va imm + 2) 1 = some r2.val := by
                have hb2 := (hspec 2 (by omega)).1
                simp [C3.load, (hpermB _ _ _ hp2).2, guard, List.range_succ, hb2]
              have hl3 : C3.load b (addrLit va imm + 3) 1 = some r3.val := by
                have hb3 := (hspec 3 (by omega)).1
                simp [C3.load, (hpermB _ _ _ hp3).2, guard, List.range_succ, hb3]
              have hwr : TasmotaOff.wordRead b w d a imm =
                  some {b with cpu := {C.fall w (write b.cpu d (r0.val + r1.val * 256 + r2.val * 65536 + r3.val * 16777216)) with
                    events := (C.fall w (write b.cpu d (r0.val + r1.val * 256 + r2.val * 65536 + r3.val * 16777216))).events ++
                      [.load (addrLit va imm) 4]}} := by
                have hpg1' : (¬addrLit va imm % 4 = 0 ∧ 0x3fc80000 ≤ addrLit va imm) ∧
                    addrLit va imm ≤ 0x3fce0000 - 4 := by
                  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpg1
                  omega
                simp [TasmotaOff.wordRead, haddr, guard, hpg1', hl0, hl1, hl2, hl3]
              have hstep : boardStep code unalignedOk b = TasmotaOff.wordRead b w d a imm := by
                simp [boardStep, hbpc, hcode, hcondB, hready, hbaseT, hfetch, guard]
              refine ⟨_, by rw [hstep, hwr], ?_⟩
              refine ⟨by simp [C.fall, write_halted, hm.halted], by simp [C.fall, write_trap, hm.trap],
                by simp [SPC.ok, C.fall, write_pc, hbpc], ?_, hm.regions, hm.io, hm.mem, hm.frame,
      by simpa only [gpioTrace, C.fall, write_events, List.filter_append, List.filter,
          gpioStore, Bool.false_eq_true, ↓reduceIte, List.append_nil] using hm.trace, hm.dirtyMem⟩
              have hok4 : ∀ i (hi : i < 4), ∃ sb, bs[i]? = some sb ∧ sb.ok env ([r0, r1, r2, r3][i]'(by omega)) := by
                intro i hi
                have hlenBs := symRead_len hbs
                refine ⟨bs[i]'(by omega), List.getElem?_eq_getElem (by omega), (hspec i hi).2⟩
              have hv := unpack_sound (n := 4) (signExt := false) (Or.inr (Or.inr ⟨rfl, rfl⟩)) rfl hok4 (symRead_len hbs)
              have hsumEq : (([r0, r1, r2, r3].zipIdx.map fun (x, i) => x.val * 256 ^ i).sum) =
                  r0.val + r1.val * 256 + r2.val * 65536 + r3.val * 16777216 :=
                zipIdx_sum4 r0 r1 r2 r3
              simp only [Bool.not_false, ↓reduceIte, hsumEq] at hv
              intro r
              have := regs_after_wr (pc' := .lit (mask (pc + w))) (d := d) hm.regs hv r
              simpa [C.fall, Machine.RiscV.read] using this
            · simp only [hmis, Bool.false_eq_true, ↓reduceIte] at hbody
              have hcondB : (unalignedOk pc && read b.cpu 10 % 4 != 0) = false := by
                simp [ha0eq, hmis]
              obtain ⟨b', hb', hm'⟩ := symExecStd_sound hpermB heven hbpc hm hbody
              exact ⟨b', by simp [boardStep, hbpc, hcode, hcondB, hstepStd, hb'], hm'⟩
      | _ => simp at hbody
    · have hunF : unalignedOk pc = false := by cases e : unalignedOk pc <;> simp_all
      simp only [hunF, Bool.false_eq_true, ↓reduceIte] at hbody
      obtain ⟨b', hb', hm'⟩ := symExecStd_sound hpermB heven hbpc hm hbody
      exact ⟨b', by simp [boardStep, hbpc, hcode, hunF, hstepStd, hb'], hm'⟩

/-- Multi-step soundness theorem. -/
theorem symRun_sound {code : Nat → Option C.Image} {perm : Nat → Nat → Bool → Bool}
    {unalignedOk : Nat → Bool} {env : Nat → Nat} {b0 b : C3.Board} {st st' : SymState} {n : Nat}
    (hperm : PermOk b0 perm) (heven : SymEven env)
    (hm : Matches env b0 b st) (hs : symRun code perm unalignedOk n st = some st') :
    ∃ b', boardRun code unalignedOk n b = some b' ∧ Matches env b0 b' st' := by
  induction n generalizing b st with
  | zero =>
    simp [symRun] at hs; subst hs
    exact ⟨b, rfl, hm⟩
  | succ n ih =>
    simp only [symRun, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨mid, h1, h2⟩ := hs
    obtain ⟨bm, hbm, hmm⟩ := symStep_sound hperm heven hm h1
    obtain ⟨bf, hbf, hmf⟩ := ih hmm h2
    exact ⟨bf, by simp [boardRun, hbm, hbf], hmf⟩

/-- Convenience: initialize `Matches` at `b0` with `dirty = .empty`. -/
theorem Matches.init {env : Nat → Nat} {b0 : C3.Board} {st : SymState}
    (hhalted : b0.cpu.halted = false) (htrap : b0.cpu.trap = none)
    (hpc : st.pc.ok env b0.cpu.pc)
    (hregs : ∀ r : Reg, (st.rd r).ok env (read b0.cpu r))
    (hmem : ∀ a sb, st.mem.get a = some sb → ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_)
    (hdirty : st.dirty = .empty) (htrace : st.gpio = some [] := by rfl) :
    Matches env b0 b0 st :=
  ⟨hhalted, htrap, hpc, hregs, rfl, rfl, hmem, fun _ _ => rfl,
    by intro xs hx; rw [htrace] at hx; cases hx; simp, fun a sb h => by simp [hdirty, MemTree.get, MemTree.getAux] at h⟩

/-- Helper to read a 4-byte little-endian word from `Matches` whenever `st.mem` has 4 `.lit` bytes. -/
theorem Matches.loadWord {env : Nat → Nat} {b0 b : C3.Board} {st : SymState}
    (hm : Matches env b0 b st) {p : Nat} {b0_ b1_ b2_ b3_ : Byte}
    (hmap : C3.mapped b0 p 4 false = true)
    (h0 : st.mem.get p = some (.lit b0_))
    (h1 : st.mem.get (p + 1) = some (.lit b1_))
    (h2 : st.mem.get (p + 2) = some (.lit b2_))
    (h3 : st.mem.get (p + 3) = some (.lit b3_)) :
    C3.load b p 4 = some (b0_.val + b1_.val * 256 + b2_.val * 65536 + b3_.val * 16777216) := by
  have hmapB : C3.mapped b p 4 false = true := by simp only [C3.mapped, hm.regions] at hmap ⊢; exact hmap
  obtain ⟨_, ha0, rfl⟩ := hm.mem p _ h0
  obtain ⟨_, ha1, rfl⟩ := hm.mem (p + 1) _ h1
  obtain ⟨_, ha2, rfl⟩ := hm.mem (p + 2) _ h2
  obtain ⟨_, ha3, rfl⟩ := hm.mem (p + 3) _ h3
  have hr : List.range 4 = [0, 1, 2, 3] := rfl
  simp only [C3.load, hmapB, guard, ↓reduceIte, hr, List.mapM_cons, List.mapM_nil, Nat.add_zero,
    ha0, ha1, ha2, ha3, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  congr 1
  rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil,
    pow256_0, pow256_1, pow256_2, pow256_3, Nat.mul_one, Nat.add_zero,
    ← Nat.add_assoc, ← Nat.add_assoc]

/-- Helper to build a byte-list for a 32-bit little-endian word. -/
def wordLit (addr v : Nat) : List (Nat × SByte) :=
  [(addr, .lit (C3.tx v)),
   (addr + 1, .lit (C3.tx (v / 256))),
   (addr + 2, .lit (C3.tx (v / 65536))),
   (addr + 3, .lit (C3.tx (v / 16777216)))]

/-- Helper to build a byte-list for a 16-bit little-endian halfword. -/
def halfLit (addr v : Nat) : List (Nat × SByte) :=
  [(addr, .lit (C3.tx v)), (addr + 1, .lit (C3.tx (v / 256)))]

/-- Helper to build a byte-list for a single byte. -/
def byteLit (addr v : Nat) : List (Nat × SByte) :=
  [(addr, .lit (C3.tx v))]

/-- Helper to build an uninitialized (`.unk`) region of `n` bytes starting at `addr`. -/
def unkRegion (addr n : Nat) : List (Nat × SByte) :=
  (List.range n).map fun i => (addr + i, .unk)

/-- Helper to build a byte-list from a `List Nat` of byte values (e.g. DROM/string). -/
def bytesLit (addr : Nat) (bs : List Nat) : List (Nat × SByte) :=
  bs.zipIdx.map fun (v, i) => (addr + i, .lit (C3.tx v))

#print axioms symStep_sound
#print axioms symRun_sound

end TasmotaOff.Symbolic
