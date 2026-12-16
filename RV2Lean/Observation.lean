import RV2Lean.Bytes

/-! Read a concrete result from a composed summary. The postcondition is
    about the actual returned memory of every member of a nonempty layout,
    including arbitrary unobserved payload, register and log values. -/
open Machine.RiscV
namespace RV2Lean.Flow.Layout

def Cert.postWord {f : Fn} (c : Cert f) (l : Layout) (p : Nat) : Word :=
  match c.check l.initial with
  | some (s,false) => s.cell p
  | _ => .unknown

theorem Cert.result_word {f : Fn} (c : Cert f) {l : Layout} (ok : c.accepts l = true)
    (v : Values) (entry : l.Entry v) (p : Nat) (inRange : p+4 ≤ modulus) {n : Nat}
    (known : c.postWord l p = .known n) :
    mask (Stride.fetch (c.result ok v entry).ram p 4) = n := by
  unfold postWord at known
  split at known
  next t run =>
    obtain ⟨w,hw,post⟩ := c.safe entry run
    rw [show c.result ok v entry = w by simp [result,hw]]
    have fact := post.memory p inRange
    rw [known] at fact
    exact fact
  · contradiction

def Cert.postBytes {f : Fn} (c : Cert f) (l : Layout) (p n : Nat) : Word :=
  match c.check l.initial with
  | some (s,false) => Store.readBytes n id s p
  | _ => .unknown

theorem Cert.result_bytes {f : Fn} (c : Cert f) {l : Layout} (ok : c.accepts l = true)
    (v : Values) (entry : l.Entry v) (p n : Nat) (inRange : p+n ≤ modulus) {x : Nat}
    (known : c.postBytes l p n = .known x) :
    mask (Stride.fetch (c.result ok v entry).ram p n) = x := by
  unfold postBytes at known
  split at known
  next t run =>
    obtain ⟨w,hw,post⟩ := c.safe entry run
    rw [show c.result ok v entry = w by simp [result,hw]]
    have fact := post.readBytes p n id inRange
    rw [known] at fact
    exact fact
  · contradiction

theorem Pattern.entry (m : Pattern) (fields : Descriptors) (r : Reg → Nat) (n : Nat)
    (link : (sketch r).get 1 = 0) : ∃ v, (m.layout fields r n).Entry v := by
  let v : Values := ⟨r,m.ram n,[]⟩
  have len : (m.ram n).length = n := List.length_ofFn
  exact ⟨v,by simpa only [v,observed,observe,len,fetch,layout] using entry_observed fields v link⟩

end RV2Lean.Flow.Layout
