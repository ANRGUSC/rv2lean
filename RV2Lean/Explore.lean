import RV2Lean.Fields

/-! Explicit refusal of unresolved paths, narrow descriptor reads and sparse
    memory witnesses. No ELF or witness oracle is a premise of the soundness proof. -/
open Machine.RiscV
namespace RV2Lean.Flow

def blocked (_pc : Nat) : Fn := fun _ => none

theorem Sound.blocked {tick : Action} {p q back : Nat} :
    Sound tick p q back (Flow.blocked p) := by
  intro _ _ _ h
  contradiction

namespace Layout

def Cert.blocked (pc : Nat) : Cert (Flow.blocked pc) where
  check _ := none
  safe := by intro _ _ _ _ _ _ h; contradiction

private theorem sum_bytes (b : Nat → Byte) (n : Nat) (hn : n = 1 ∨ n = 2) :
    mask (((List.range 4).map fun j => 256^j * (b j).val).sum) % 256^n =
    ((List.range n).map fun j => 256^j * (b j).val).sum := by
  rcases hn with rfl | rfl <;>
    simp only [show List.range 4 = [0,1,2,3] from rfl, show List.range 2 = [0,1] from rfl,
      show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      mask, modulus] <;> omega

private theorem narrow (ram : List Byte) (p n : Nat) (hn : n = 1 ∨ n = 2) :
    mask (Stride.fetch ram p 4) % 256^n = Stride.fetch ram p n := by
  have rev (k : Nat) : Stride.fetch ram p k =
      ((List.range k).map fun j => 256^j * ((ram[mask (p+j)]?).getD 0).val).sum := by
    unfold Stride.fetch
    apply congrArg List.sum
    apply List.map_congr_left
    exact fun _ _ => Nat.mul_comm _ _
  rw [rev,rev]
  exact sum_bytes (fun i => (ram[mask (p+i)]?).getD 0) n hn

/-- A narrow load may use the low bytes of a word at the same address.
    Near wraparound, fall back to an unknown value. -/
def Cert.narrowLoad (d : Reg) (n : Nat) (a : Reg) (off : Int) (ext : Nat → Nat)
    (hn : n = 1 ∨ n = 2) :
    Cert (Flow.load d n (fun v => addImm (v.get a) off) ext) :=
  Cert.readAt d n a off ext (fun s p =>
    if p + 4 ≤ modulus then
      match s.cell p with
      | .known x => .known (mask (ext (x % 256^n)))
      | _ => .unknown
    else .unknown) (by
      intro base s v h p _
      split
      next ok =>
        split
        next x hx =>
          have e := h.memory p ok
          rw [hx] at e
          change mask (Stride.fetch v.ram p 4) = x at e
          subst x
          rw [narrow _ _ _ hn]
          rfl
        · trivial
      · trivial)

abbrev Descriptors := (Reg → Nat) → (Nat → Nat) → List Nat

def observed (fields : Descriptors) (v : Values) :=
  observe (fields v.regs (fun p => mask (Stride.fetch v.ram p 4))) v

theorem entry_observed (fields : Descriptors) (v : Values) (link : v.get 1 = 0) :
    (observed fields v).Entry v := entry_observe _ v link

/-- The default little-endian word repeats every four bytes. Patches use
    byte addresses, so overlapping and unaligned observations stay coherent. -/
structure Pattern where
  fill : Nat
  patches : List (Nat × Byte)

namespace Pattern

def byteAt (m : Pattern) (i : Nat) : Byte :=
  (m.patches.lookup i).getD ⟨(m.fill / 256^(i%4)) % 256, Nat.mod_lt _ (by decide)⟩

def ram (m : Pattern) (n : Nat) := List.ofFn fun i : Fin n => m.byteAt i.val

def wordAt (m : Pattern) (n p : Nat) := mask (((List.range 4).map fun j =>
    (if mask (p+j) < n then (m.byteAt (mask (p+j))).val else 0) * 256^j).sum)

theorem fetch (m : Pattern) (n p : Nat) :
    mask (Stride.fetch (m.ram n) p 4) = m.wordAt n p := by
  have get (i : Nat) : ((m.ram n)[i]?.getD 0).val =
      (if i < n then (m.byteAt i).val else 0) := by
    unfold ram
    rw [List.getElem?_ofFn]
    split <;> rfl
  simp only [Stride.fetch,get,wordAt]

def layout (m : Pattern) (fields : Descriptors) (r : Reg → Nat) (n : Nat) : Layout :=
  {inputs r n with words := (fields r (m.wordAt n)).map fun p => (p,m.wordAt n p)}

theorem inhabited {f : Fn} (m : Pattern) (c : Cert f) (fields : Descriptors)
    (r : Reg → Nat) (n : Nat) (link : (sketch r).get 1 = 0)
    (ok : c.accepts (m.layout fields r n) = true) :
    ∃ v : Values, v.get 1 = 0 ∧ c.accepts (observed fields v) = true := by
  refine ⟨⟨r,m.ram n,[]⟩,link,?_⟩
  have len : (m.ram n).length = n := List.length_ofFn
  simpa only [observed,observe,len,fetch,layout] using ok

end Pattern
end Layout
end RV2Lean.Flow
