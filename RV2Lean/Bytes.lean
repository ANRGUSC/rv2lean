import RV2Lean.Indexed

/-! Optional byte forwarding for sparse proofs. Unknown stores forget exactly
the written bytes. Whole-word spills still preserve saved-register identity. -/
open Machine.RiscV
namespace RV2Lean.Flow.Layout

theorem writtenByte (m : List Byte) (p n x i : Nat)
    (fits : Stride.Fits m.length n p) (hi : p ≤ i ∧ i < p+n) :
    ((Stride.put m p n x)[i]?.getD 0).val = x / 256^(i-p) % 256 := by
  unfold Stride.Fits at fits
  induction n with
  | zero => omega
  | succ n ih =>
    have unfoldPut : Stride.put m p (n+1) x =
        (Stride.put m p n x).set (p+n) ⟨x / 256^n % 256,by omega⟩ := by
      simp only [Stride.put, List.range_succ, List.foldl_append,
        List.foldl_cons,List.foldl_nil,show mask (p+n) = p+n from Nat.mod_eq_of_lt (by omega)]
    rw [unfoldPut,List.getElem?_set,Stride.length_put]
    by_cases h : p+n = i
    · subst i
      simp [show p+n < m.length by omega]
    · rw [ite_eq_right h]
      exact ih (by omega) (by omega)

def Store.byteAt (s : Store) (i : Nat) : Option Nat :=
  match s.octet i with
  | some b => some b
  | none =>
    if i+4 ≤ modulus then
      match s.cell i with
      | .known w => some (w % 256)
      | _ => none
    else none

theorem Matches.byteAt {base s v} (h : Matches base s v) (i b : Nat)
    (hb : s.byteAt i = some b) : (v.ram[i]?.getD 0).val = b := by
  unfold Store.byteAt at hb
  split at hb
  next x hx =>
    cases hb
    exact h.bytes i _ hx
  split at hb
  next ok =>
    split at hb
    next x hx =>
      cases hb
      have eq := h.memory i ok
      rw [hx] at eq
      change mask (Stride.fetch v.ram i 4) = x at eq
      subst x
      have e := narrow v.ram i 1 (by decide)
      rw [show 256^1 = 256 from rfl] at e
      rw [e]
      simp [Stride.fetch,show mask i = i from Nat.mod_eq_of_lt (by omega)]
    all_goals contradiction
  contradiction

def Store.forward (s : Store) (p n : Nat) (w : Word) : Store :=
  {s.write p n w with banks := none, octet := (fun i =>
    if p ≤ i ∧ i < p+n then
      match w with
      | .known x => some (x / 256^(i-p) % 256)
      | _ => none
    else s.byteAt i)}

theorem Matches.forward {base s v} (h : Matches base s v)
    (p n : Nat) (src : Reg) (ok : Stride.Fits s.size n p) (log : List Event) :
    Matches base (s.forward p n (s.reg src))
      {v with ram := Stride.put v.ram p n (v.get src), log} := by
  have a := h.write p n src ok log
  refine ⟨a.size,a.regs,a.outside,a.memory,?_⟩
  intro i b hb
  simp only [Store.forward] at hb
  split at hb
  next inside =>
    split at hb
    next x hx =>
      cases hb
      have eq := h.regs src
      rw [hx] at eq
      change v.get src = x at eq
      subst x
      exact writtenByte _ _ _ _ _ ⟨Nat.le_trans ok.1 h.size,ok.2⟩ inside
    all_goals contradiction
  next outside =>
    dsimp only
    rw [Stride.get_put]
    · exact h.byteAt i b hb
    · intro j hj
      have lim := ok.2
      rw [mask,Nat.mod_eq_of_lt (show p+j < modulus by omega)]
      omega

theorem Matches.assemble {base s v} (h : Matches base s v) (p n : Nat)
    (ok : p+n ≤ modulus)
    (known : (List.range n).all (fun j => (s.byteAt (p+j)).isSome) = true) :
    Stride.fetch v.ram p n =
      ((List.range n).map fun j => (s.byteAt (p+j)).getD 0 * 256^j).sum := by
  unfold Stride.fetch
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have hb := List.all_eq_true.mp known j hj
  rw [List.mem_range] at hj
  rw [mask,Nat.mod_eq_of_lt (show p+j < modulus by omega)]
  cases e : s.byteAt (p+j) with
  | none => simp [e] at hb
  | some b => rw [h.byteAt _ b e]; rfl

def Store.readBytes (n : Nat) (ext : Nat → Nat) (s : Store) (p : Nat) : Word :=
  if (List.range n).all (fun j => (s.byteAt (p+j)).isSome) then
    .known (mask (ext ((List.range n).map fun j => (s.byteAt (p+j)).getD 0 * 256^j).sum))
  else .unknown

theorem Matches.readBytes {base s v} (h : Matches base s v) (p n : Nat)
    (ext : Nat → Nat) (ok : p+n ≤ modulus) :
    (Store.readBytes n ext s p).rep base (mask (ext (Stride.fetch v.ram p n))) := by
  unfold Store.readBytes
  split
  next known =>
    rw [h.assemble p n ok known]
    rfl
  trivial

def Cert.byteLoad (d : Reg) (n : Nat) (a : Reg) (off : Int) (ext : Nat → Nat) :
    Cert (Flow.load d n (fun v => addImm (v.get a) off) ext) :=
  Cert.readAt d n a off ext (Store.readBytes n ext) (by
    intro base s v h p ok
    exact h.readBytes p n ext ok)

def Word.orElse (w other : Word) : Word :=
  match w with
  | .unknown => other
  | _ => w

theorem Word.orElse_rep {base x w other} (a : Word.rep base x w)
    (b : Word.rep base x other) : (w.orElse other).rep base x := by
  cases w <;> first | exact a | exact b

def Cert.mixedLoad (d a : Reg) (width : Nat) (off : Int) (ext : Nat → Nat)
    (first : Store → Nat → Word)
    (sound : ∀ {base s v}, Matches base s v → ∀ p, p+width ≤ modulus →
      (first s p).rep base (mask (ext (Stride.fetch v.ram p width)))) :
    Cert (Flow.load d width (fun v => addImm (v.get a) off) ext) :=
  Cert.readAt d width a off ext (fun s p =>
    (first s p).orElse (Store.readBytes width ext s p)) (by
    intro base s v h p ok
    exact Word.orElse_rep (sound h p ok) (h.readBytes p width ext ok))

def Cert.forwardWord (d a : Reg) (off : Int) :
    Cert (Flow.load d 4 (fun v => addImm (v.get a) off) id) :=
  Cert.mixedLoad d a 4 off id Store.cell (by
    intro base s v h p ok
    rw [id_eq]
    exact h.memory p ok)

namespace Cert
def byteStore (n : Nat) (a src : Reg) (off : Int) :
    Cert (Flow.store n (fun v => addImm (v.get a) off) (fun v => v.get src)) where
  effect := Effect.store
  check s := match s.reg a with
    | .known x =>
      let p := addImm x off
      if p+n ≤ s.size ∧ p+n ≤ modulus then some (s.forward p n (s.reg src),false) else none
    | _ => none
  safe := by
    intro base s v t flag h e
    split at e
    next x ax =>
      have ha := h.regs a
      rw [ax] at ha
      change v.get a = x at ha
      subst x
      dsimp only at e
      split at e
      next ok =>
        cases e
        dsimp only [Flow.store]
        have fits := And.intro (Nat.le_trans ok.1 h.size) ok.2
        rw [ite_eq_left fits]
        exact ⟨_,rfl,h.forward _ _ _ ok _⟩
      · contradiction
    · contradiction
end Cert
end RV2Lean.Flow.Layout
