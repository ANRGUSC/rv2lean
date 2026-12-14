import RV2Lean.Total

open Machine.RiscV
namespace RV2Lean.Stride

/-- Byte addresses and byte increments for two input streams and one output.
    All three streams may overlap. -/
structure Cursor where
  x : Nat
  y : Nat
  z : Nat
  dx : Nat
  dy : Nat
  dz : Nat

def Cursor.advance (c : Cursor) : Cursor :=
  { c with x := mask (c.x + c.dx), y := mask (c.y + c.dy), z := mask (c.z + c.dz) }

structure Buffer where
  ram : List Byte
  log : List Event

def Fits (size width p : Nat) := p + width ≤ size ∧ p + width ≤ modulus

/-- Check all three regions at each iteration. Strides use RV32 arithmetic.
    No individual element may straddle the end of RAM or the address space. -/
def Safe (size width : Nat) (c : Cursor) : Nat → Prop
  | 0 => True
  | n+1 => Fits size width c.x ∧ Fits size width c.y ∧ Fits size width c.z ∧
      Safe size width c.advance n

def fetch (ram : List Byte) (p width : Nat) :=
  ((List.range width).map fun j =>
    ((ram[mask (p+j)]?).getD 0).val * 256^j).sum

def put (ram : List Byte) (p width v : Nat) :=
  (List.range width).foldl (fun m i =>
    m.set (mask (p+i)) ⟨(v / 256^i) % 256, by omega⟩) ram

/-- Both loads see the current memory. Later iterations see all earlier stores. -/
def update (width : Nat) (f : Nat → Nat → Nat) (c : Cursor) (b : Buffer) : Buffer :=
  let v := f (fetch b.ram c.x width) (fetch b.ram c.y width)
  ⟨put b.ram c.z width v,
   ((b.log ++ [.load c.x width]) ++ [.load c.y width]) ++ [.store c.z width v]⟩

def walk (width : Nat) (f : Nat → Nat → Nat) (c : Cursor) (b : Buffer) : Nat → Buffer
  | 0 => b
  | n+1 => walk width f c.advance (update width f c b) n

theorem length_put (ram : List Byte) (p width v : Nat) :
    (put ram p width v).length = ram.length := by
  unfold put
  generalize List.range width = is
  induction is generalizing ram with
  | nil => rfl
  | cons i is ih => rw [List.foldl_cons, ih, List.length_set]

theorem length_update (width : Nat) (f : Nat → Nat → Nat) (c : Cursor) (b : Buffer) :
    (update width f c b).ram.length = b.ram.length := length_put ..

theorem Fits.ok {size width p : Nat} (h : Fits size width p) :
    (List.range width).all (fun j => decide (mask (p+j) < size)) = true := by
  rw [List.all_eq_true]
  intro j hj
  rw [List.mem_range] at hj
  unfold Fits at h
  rw [decide_eq_true_eq, mask, Nat.mod_eq_of_lt (by omega)]
  omega

theorem fetch_ok (s : State) (ram : List Byte) (p width : Nat)
    (mem : s.memory = ram) (h : Fits ram.length width p) :
    loadLE s p width = some (fetch ram p width) := by
  unfold loadLE
  rw [mem, h.ok, ite_eq_left rfl]
  rfl

theorem put_ok (s : State) (ram : List Byte) (p width v : Nat)
    (mem : s.memory = ram) (h : Fits ram.length width p) :
    storeLE s p width v = some {s with memory := put ram p width v} := by
  unfold storeLE
  rw [mem, h.ok, ite_eq_left rfl]
  rfl

theorem positive_signed {n : Nat} (lt : n < 2^31) :
    signed32 n = (n : Int) := by
  unfold signed32 sext
  rw [Nat.mod_eq_of_lt (by omega), ite_eq_left lt]
  rfl

/-- Non-wrapping addresses expressed as affine functions of the iteration index. -/
def Span (size width p step n : Nat) :=
  ∀ i, i < n → Fits size width (p + i*step)

theorem Span.tail {size width p step n : Nat} (h : Span size width p step (n+1))
    (hw : 0 < width) : Span size width (mask (p+step)) step n := by
  intro i hi
  have hi' := h (i+1) (by omega)
  have hs : p+step < modulus := by
    have a := (h 1 (by omega)).2
    rw [Nat.one_mul] at a
    omega
  rw [mask, Nat.mod_eq_of_lt hs, Nat.add_assoc, Nat.add_comm step, ← Nat.succ_mul]
  exact hi'

theorem of_spans {size width : Nat} {c : Cursor} {n : Nat}
    (hw : 0 < width) (x : Span size width c.x c.dx n)
    (y : Span size width c.y c.dy n) (z : Span size width c.z c.dz n) :
    Safe size width c n := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih =>
    exact ⟨by simpa using x 0 (by omega), by simpa using y 0 (by omega),
      by simpa using z 0 (by omega), ih (c := c.advance) (x.tail hw) (y.tail hw) (z.tail hw)⟩

/-- No byte outside the output footprints is touched. These footprints are
    computed from the cursor alone, independently of all input values. -/
def Outside (i width : Nat) (c : Cursor) : Nat → Prop
  | 0 => True
  | n+1 => (∀ j, j < width → mask (c.z + j) ≠ i) ∧ Outside i width c.advance n

theorem get_put (ram : List Byte) (i p width v : Nat)
    (h : ∀ j, j < width → mask (p+j) ≠ i) :
    (put ram p width v)[i]? = ram[i]? := by
  unfold put
  have avoid : ∀ j ∈ List.range width, mask (p+j) ≠ i := fun j hj => h j (List.mem_range.mp hj)
  generalize List.range width = is at *
  induction is generalizing ram with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldl_cons, ih _ (fun k hk => avoid k (List.mem_cons_of_mem _ hk))]
    exact List.getElem?_set_ne (avoid j (List.mem_cons_self ..))

theorem frame (width : Nat) (f : Nat → Nat → Nat) (c : Cursor) (b : Buffer)
    (n i : Nat) (away : Outside i width c n) :
    (walk width f c b n).ram[i]? = b.ram[i]? := by
  induction n generalizing c b with
  | zero => rfl
  | succ n ih =>
    rw [walk, ih c.advance _ away.2]
    exact get_put _ _ _ _ _ away.1

/-- A map with one input, one output and a loop-invariant parameter. -/
structure Pair where
  x : Nat
  z : Nat
  dx : Nat
  dz : Nat

def Pair.advance (c : Pair) : Pair :=
  ⟨mask (c.x+c.dx), mask (c.z+c.dz), c.dx, c.dz⟩

def Pair.Safe (size width : Nat) (c : Pair) : Nat → Prop
  | 0 => True
  | n+1 => Fits size width c.x ∧ Fits size width c.z ∧ Pair.Safe size width c.advance n

theorem Pair.of_spans {size width : Nat} {c : Pair} {n : Nat}
    (hw : 0 < width) (x : Span size width c.x c.dx n) (z : Span size width c.z c.dz n) :
    Pair.Safe size width c n := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih =>
    exact ⟨by simpa using x 0 (by omega), by simpa using z 0 (by omega),
      ih (c := c.advance) (x.tail hw) (z.tail hw)⟩

def mapStep (width : Nat) (f : Nat → Nat) (c : Pair) (b : Buffer) : Buffer :=
  let v := f (fetch b.ram c.x width)
  ⟨put b.ram c.z width v, (b.log ++ [.load c.x width]) ++ [.store c.z width v]⟩

def mapWalk (width : Nat) (f : Nat → Nat) (c : Pair) (b : Buffer) : Nat → Buffer
  | 0 => b
  | n+1 => mapWalk width f c.advance (mapStep width f c b) n

def Pair.Outside (i width : Nat) (c : Pair) : Nat → Prop
  | 0 => True
  | n+1 => (∀ j, j < width → mask (c.z + j) ≠ i) ∧ Pair.Outside i width c.advance n

theorem Pair.frame (width : Nat) (f : Nat → Nat) (c : Pair) (b : Buffer)
    (n i : Nat) (away : Pair.Outside i width c n) :
    (mapWalk width f c b n).ram[i]? = b.ram[i]? := by
  induction n generalizing c b with
  | zero => rfl
  | succ n ih =>
    rw [mapWalk, ih c.advance _ away.2]
    exact get_put _ _ _ _ _ away.1

/-- Composition through the stored bytes. Store events retain the full source
register, so different high bits may produce different logs. -/
theorem map_agreement {width : Nat} (f g : Nat → Nat)
    (agree : ∀ m p x, put m p width (f x) = put m p width (g x))
    (c : Pair) (ram : List Byte) (a b : List Event) (n : Nat) :
    (mapWalk width f c ⟨ram,a⟩ n).ram = (mapWalk width g c ⟨ram,b⟩ n).ram := by
  induction n generalizing ram c a b with
  | zero => rfl
  | succ n ih =>
    rw [mapWalk, mapWalk]
    simp only [mapStep, agree]
    exact ih _ _ _ _

end RV2Lean.Stride
