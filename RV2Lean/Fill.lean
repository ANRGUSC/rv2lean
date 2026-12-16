import RV2Lean.Bytes

/-! Constant-size certificate for a byte store, countdown, increment and
    branch. Only the checker skips the iterations. The extracted function
    still executes all stores and produces the exact event log. -/
open Machine.RiscV
namespace RV2Lean.Flow.Layout

def fillBody (p n src : Reg) : Fn :=
  Flow.seq (Flow.store 1 (fun v => addImm (v.get p) 0) (fun v => v.get src))
    (Flow.seq (Flow.assign n (fun v => addImm (v.get n) (-1)))
      (Flow.seq (Flow.assign p (fun v => addImm (v.get p) 1))
        (Flow.fork (fun v => v.get n ≠ v.get 0) Flow.again Flow.leave)))

private theorem increment {x : Nat} (h : x+1 < modulus) : addImm x 1 = x+1 := by
  unfold addImm signed32 unsigned sext
  unfold modulus at *
  simp only [Nat.mod_eq_of_lt (show x < 2^32 by omega), Int.ofNat_eq_natCast, Int.natCast_pow]
  split <;> omega

def Store.filled (s : Store) (p n : Reg) (start len pos left : Nat) : Store where
  size := s.size
  reg r := if r = p then .known pos else if r = n then .known left else s.reg r
  writes := (start,len) :: s.writes
  cell q := if q+4 ≤ start ∨ start+len ≤ q then s.cell q else .unknown

theorem fill_safe {base s v} (p n src : Reg) (hp : p ≠ 0) (hn : n ≠ 0) (ne : n ≠ p)
    (start len : Nat) (fit : start+len ≤ s.size) (lim : start+len < modulus)
    (init : Matches base s v) (a : s.reg p = .known start) (b : s.reg n = .known len)
    (pos : 0 < len) :
    ∃ w, Flow.loop (fun v => v.get n) (fillBody p n src) v = some (w,false) ∧
      Matches base (s.filled p n start len (start+len) 0) w := by
  let I := fun u => ∃ x k : Nat, start ≤ x ∧ x+(k+1) = start+len ∧
    Matches base (s.filled p n start len x (k+1)) u
  apply Flow.invariant I
  · rintro u ⟨x,k,lo,eq,h⟩
    have hx : u.get p = x := by simpa [Store.filled,Word.rep] using h.regs p
    have hk : u.get n = k+1 := by simpa [Store.filled,Word.rep,ne] using h.regs n
    have room : x+1 ≤ u.ram.length ∧ x+1 ≤ modulus :=
      ⟨Nat.le_trans (by omega : x+1 ≤ s.size) h.size,by omega⟩
    let t : Values := {u with ram := Stride.put u.ram x 1 (u.get src),
                              log := u.log ++ [.store x 1 (u.get src)]}
    let w := (t.set n k).set p (x+1)
    have mk : mask k = k := Nat.mod_eq_of_lt (by omega)
    have mx : mask (x+1) = x+1 := Nat.mod_eq_of_lt (by omega)
    have wx : w.get p = x+1 := by simp [w,Values.get,Values.set,hp,mx]
    have wk : w.get n = k := by simp [w,Values.get,Values.set,hp,hn,ne,mk]
    have next : Matches base (s.filled p n start len (x+1) k) w := by
      refine ⟨?_,?_,?_,?_,by simp [Store.filled]⟩
      · simpa [Store.filled,w,t,Values.set,hp,hn,Stride.length_put] using h.size
      · intro r
        by_cases e : r = p
        · subst r; simpa [Store.filled,Word.rep] using wx
        by_cases d : r = n
        · subst r; simpa [Store.filled,Word.rep,ne] using wk
        simpa [Store.filled,w,t,Values.get,Values.set,hp,hn,e,d] using h.regs r
      · intro i sep
        have out : i < start ∨ start+len ≤ i := sep (start,len) (List.mem_cons_self ..)
        simp only [w,t,Values.set,ite_eq_right hp,ite_eq_right hn]
        refine Eq.trans (Stride.get_put _ _ _ _ _ ?_) (h.outside i sep)
        intro j hj
        rw [mask,Nat.mod_eq_of_lt (show x+j < modulus by omega)]
        omega
      · intro q hq
        have prev := h.memory q hq
        simp only [Store.filled] at prev ⊢
        split
        next sep =>
          simp only [w,t,Values.set,ite_eq_right hp,ite_eq_right hn]
          rw [away _ _ _ _ _ (by omega) hq (by omega)]
          rwa [ite_eq_left sep] at prev
        · trivial
    have step : fillBody p n src u = Flow.fork (fun v => v.get n ≠ v.get 0) Flow.again Flow.leave w := by
      have ad : addImm x 0 = x := by
        have m : mask x = x := Nat.mod_eq_of_lt (by omega)
        simpa only [m] using move x
      have tp : (t.set n k).get p = x := by
        simpa [t,Values.get,Values.set,hn,Ne.symm ne] using hx
      have tn : t.get n = k+1 := hk
      unfold fillBody
      simp only [Flow.seq,Flow.store,hx,ad,ite_eq_left room,Flow.leave,Option.bind_eq_bind,
        Option.bind, Bool.false_eq_true, ↓reduceIte,Flow.assign]
      change Flow.fork _ _ _ ((t.set n (addImm (t.get n) (-1))).set p
        (addImm ((t.set n (addImm (t.get n) (-1))).get p) 1)) = _
      rw [tn,decrement (by omega),tp,increment (by omega)]
    cases k with
    | zero =>
      refine ⟨w,false,?_,?_⟩
      · rw [step]; simp [Flow.fork,wk,show w.get 0 = 0 from rfl,Flow.leave]
      · simpa [show x+1 = start+len by omega] using next
    | succ k =>
      refine ⟨w,true,?_,?_⟩
      · rw [step]; simp [Flow.fork,wk,show w.get 0 = 0 from rfl,Flow.again]
      · exact ⟨⟨x+1,k,by omega,by omega,next⟩,by rw [wk,hk]; omega⟩
  · refine ⟨start,len-1,Nat.le_refl _,by omega,?_⟩
    rw [Nat.sub_add_cancel pos]
    refine ⟨init.size,?_,?_,?_,by simp [Store.filled]⟩
    · intro r
      by_cases e : r = p
      · subst r; simpa [Store.filled,a] using init.regs p
      by_cases d : r = n
      · subst r; simpa [Store.filled,ne,b] using init.regs n
      simpa [Store.filled,e,d] using init.regs r
    · exact fun i sep => init.outside i fun pair mem => sep pair (List.mem_cons_of_mem _ mem)
    · intro q hq
      simp only [Store.filled]
      split
      · exact init.memory q hq
      · trivial

def Cert.fill (p n src : Reg) (hp : p ≠ 0) (hn : n ≠ 0) (ne : n ≠ p) :
    Cert (Flow.loop (fun v => v.get n) (fillBody p n src)) where
  check s := match s.reg p,s.reg n with
    | .known x,.known k =>
      if x+k ≤ s.size ∧ x+k < modulus ∧ 0 < k then
        some (s.filled p n x k (x+k) 0,false)
      else none
    | _,_ => none
  safe := by
    intro base s v t flag h e
    split at e
    next x k a b =>
      split at e
      next ok =>
        cases e
        exact fill_safe p n src hp hn ne x k ok.1 ok.2.1 h a b ok.2.2
      · contradiction
    · contradiction

end RV2Lean.Flow.Layout
