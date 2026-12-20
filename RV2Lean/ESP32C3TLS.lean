import RV2Lean.Memory

/-!
An explicit TLS allocation boundary for the ESP-IDF 6.1.1 RISC-V
FreeRTOS port. This is not a proof about the linked port binary and
does not enable TLS-bearing artifacts in the certificate loader.

The task stack allocator supplies a nonwrapping writable interval.
The linked TLS initializer bytes and zero-fill extent are parameters
until a caller proves their correspondence to an exact image.
-/
namespace RV2Lean.C3TLS
open Machine.RiscV

structure Template where
  data : List Byte
  bssBytes : Nat

def Template.size (t : Template) : Nat := t.data.length + t.bssBytes

def Template.byte (t : Template) (i : Nat) : Option Byte :=
  if i < t.size then
    if i < t.data.length then t.data[i]? else some 0
  else none

theorem Template.data_byte (t : Template) (i : Nat) (h : i < t.data.length) :
    t.byte i = t.data[i]? := by
  have fits : i < t.size := by
    unfold Template.size
    omega
  simp [Template.byte, fits, h]

theorem Template.bss_byte (t : Template) (i : Nat)
    (dataEnd : t.data.length ≤ i) (endTLS : i < t.size) : t.byte i = some 0 := by
  simp [Template.byte, endTLS, Nat.not_lt.mpr dataEnd]

def reserve (t : Template) : Nat := ((t.size + 15) / 16) * 16

def base (t : Template) (top : Nat) : Nat := ((top - reserve t) / 16) * 16

theorem reserve_covers (t : Template) : t.size ≤ reserve t := by
  unfold reserve
  omega

theorem base_aligned (t : Template) (top : Nat) : base t top % 16 = 0 := by
  unfold base
  omega

theorem reserve_below_top (t : Template) (top : Nat)
    (fit : reserve t ≤ top) : base t top + reserve t ≤ top := by
  unfold base
  omega

structure Area where
  start : Nat
  template : Template

/-- A successful allocation names where the port initializes TP, not
    where a task saves the final stack pointer after frame allocation. -/
def allocate (t : Template) (lo top : Nat) : Option Area :=
  if reserve t ≤ top ∧ lo ≤ base t top ∧ top < 2^32 then
    some ⟨base t top, t⟩
  else none

theorem allocate_safe (t : Template) (lo top : Nat) (area : Area)
    (ok : allocate t lo top = some area) :
    area.template.size + area.start ≤ top ∧ lo ≤ area.start ∧
    area.start % 16 = 0 ∧ top < 2^32 := by
  unfold allocate at ok
  split at ok
  next fit =>
    cases ok
    have h1 := reserve_covers t
    have h2 := reserve_below_top t top fit.1
    have h3 : t.size + base t top ≤ top := by omega
    exact ⟨h3, fit.2.1, base_aligned t top, fit.2.2⟩
  next =>
    simp at ok

def Area.threadPointer (a : Area) : Nat := a.start

def Area.initializedByte (a : Area) (address : Nat) : Option Byte :=
  if a.start ≤ address then a.template.byte (address - a.start) else none

def Area.apply (a : Area) (before : Nat → Option Byte) (address : Nat) : Option Byte :=
  (a.initializedByte address).orElse (fun _ => before address)

theorem Area.at_tp_offset (a : Area) (i : Nat) :
    a.initializedByte (a.threadPointer + i) = a.template.byte i := by
  unfold Area.initializedByte Area.threadPointer
  have h₁ : a.start ≤ a.start + i := by omega
  have h₂ : a.start + i - a.start = i := by omega
  simp [h₁, h₂]

theorem Area.frame (a : Area) (before : Nat → Option Byte) (address : Nat)
    (outside : address < a.start ∨ a.start + a.template.size ≤ address) :
    a.apply before address = before address := by
  rcases outside with left | right
  · have h : ¬ a.start ≤ address := by omega
    simp [Area.apply, Area.initializedByte, h]
  · have h₁ : a.start ≤ address := by omega
    have h₂ : ¬ address - a.start < a.template.size := by omega
    simp [Area.apply, Area.initializedByte, Template.byte, h₁, h₂]

end RV2Lean.C3TLS
