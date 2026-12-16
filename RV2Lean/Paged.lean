import RV2Lean.Bytes

/-!
Page-indexed version of byte forwarding. A store can affect a word starting
three bytes before the destination. For writes of up to four bytes the
affected starts are in at most two eight-byte pages, including unaligned
accesses. Both buckets retain full addresses, even when the keys collide.
-/
open Machine.RiscV
namespace RV2Lean.Flow.Layout

def Store.indexed (s : Store) : Banks :=
  match s.banks with
  | some t => t.val
  | none => .flat (fun i => (s.cell i,s.octet i))

theorem Store.indexed_read (s : Store) (i : Nat) :
    s.indexed.atByte i = (s.cell i,s.octet i) := by
  unfold indexed
  split
  next t _ => exact t.property i
  simp [Banks.atByte,Banks.get_flat]

namespace Banks

def alter (page : Page) (p n : Nat) (w : Word) (i : Nat) : Word × Option Nat :=
  let old := page i
  (if p = i ∧ n = 4 then w else
    if i+4 ≤ p ∨ p+n ≤ i then old.1 else .unknown,
   if p ≤ i ∧ i < p+n then
     match w with
     | .known x => some (x / 256^(i-p) % 256)
     | _ => none
   else if i+4 ≤ p ∨ p+n ≤ i then old.2 else
     match old.2 with
     | some b => some b
     | none =>
       if i+4 ≤ modulus then
         match old.1 with
         | .known x => some (x%256)
         | _ => none
       else none)

def record (t : Banks) (p n : Nat) (w : Word) :=
  let lo := key (p-3)
  let hi := key (p+n-1)
  let a := t.set 8 lo (alter (t.get 8 lo) p n w)
  if lo = hi then a else a.set 8 hi (alter (t.get 8 hi) p n w)

theorem read_record (t : Banks) (p n : Nat) (w : Word) (i : Nat) (small : n ≤ 4) :
    (t.record p n w).atByte i = alter (fun j => t.atByte j) p n w i := by
  have bound (j : Nat) : key j < 2^8 := by unfold key; omega
  have same : alter (t.get 8 (key i)) p n w i =
      alter (fun j => t.atByte j) p n w i := rfl
  have away (a : key i ≠ key (p-3)) (b : key i ≠ key (p+n-1)) :
      t.atByte i = alter (fun j => t.atByte j) p n w i := by
    have sep : i+4 ≤ p ∨ p+n ≤ i := by
      have gap (j : Nat) (ne : key i ≠ key j) : i/8 ≠ j/8 := by
        intro eq
        apply ne
        unfold key
        rw [eq]
      have := gap _ a
      have := gap _ b
      omega
    simp [alter,sep,show ¬ (p = i ∧ n = 4) by omega,show ¬ (p ≤ i ∧ i < p+n) by omega]
  unfold record atByte
  dsimp only
  split
  next eq =>
    rw [get_set _ _ _ _ _ (bound _) (bound _)]
    split
    next h => rw [← h]; exact same
    next h => exact away h (by rwa [← eq])
  next =>
    rw [get_set _ _ _ _ _ (bound _) (bound _)]
    split
    next h => rw [← h]; exact same
    next b =>
      rw [get_set _ _ _ _ _ (bound _) (bound _)]
      split
      next h => rw [← h]; exact same
      next a => exact away a b

end Banks

def Store.paged (s : Store) (p n : Nat) (w : Word) : Store :=
  let t := s.indexed.record p n w
  {s with cell := fun i => (t.atByte i).1, octet := fun i => (t.atByte i).2,
          writes := (p,n) :: s.writes, banks := some ⟨t,fun _ => rfl⟩}

theorem Matches.paged {base s v} (h : Matches base s v)
    (p n : Nat) (src : Reg) (ok : Stride.Fits s.size n p) (log : List Event) (small : n ≤ 4) :
    Matches base (s.paged p n (s.reg src))
      {v with ram := Stride.put v.ram p n (v.get src), log} := by
  have a := h.forward p n src ok log
  refine ⟨a.size,a.regs,a.outside,?_,?_⟩
  · intro i hi
    simp only [Store.paged,Banks.read_record _ _ _ _ _ small,Banks.alter,Store.indexed_read]
    exact a.memory i hi
  · intro i b hb
    simp only [Store.paged,Banks.read_record _ _ _ _ _ small,Banks.alter,Store.indexed_read] at hb
    apply a.bytes i b
    simp only [Store.forward,Store.byteAt]
    split at hb
    next hit => rw [ite_eq_left hit]; exact hb
    next miss =>
      rw [ite_eq_right miss]
      split at hb
      · simp [hb]
      · exact hb

def Cert.pagedStore (n : Nat) (a src : Reg) (off : Int) (small : n ≤ 4) :
    Cert (Flow.store n (fun v => addImm (v.get a) off) (fun v => v.get src)) where
  effect := Effect.store
  check s := match s.reg a with
    | .known x =>
      let p := addImm x off
      if p+n ≤ s.size ∧ p+n ≤ modulus then some (s.paged p n (s.reg src),false) else none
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
        exact ⟨_,rfl,h.paged _ _ _ ok _ small⟩
      · contradiction
    · contradiction

end RV2Lean.Flow.Layout
