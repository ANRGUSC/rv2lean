import RV2Lean.Bytes

/-! Constant-size certificate for a strided store, countdown, increment and
    branch. Only the checker skips the iterations. The extracted function
    still executes all stores and produces the exact event log. -/
open Machine.RiscV
namespace RV2Lean.Flow.Layout

def fillBody (width stride : Nat) (p n src : Reg) : Fn :=
  Flow.seq (Flow.store width (fun v => addImm (v.get p) 0) (fun v => v.get src))
    (Flow.seq (Flow.assign n (fun v => addImm (v.get n) (-1)))
      (Flow.seq (Flow.assign p (fun v => addImm (v.get p) stride))
        (Flow.fork (fun v => v.get n ≠ v.get 0) Flow.again Flow.leave)))

theorem advanceImm {x stride : Nat} (h : x+stride < modulus) : addImm x stride = x+stride := by
  unfold addImm signed32 unsigned sext
  unfold modulus at *
  simp only [Nat.mod_eq_of_lt (show x < 2^32 by omega), Int.ofNat_eq_natCast, Int.natCast_pow]
  split <;> omega

/-- An envelope may forget modified bytes. Earlier byte facts outside it
    remain valid, even when an adjacent four-byte observation is killed. -/
def Store.kept (s : Store) (start len i : Nat) :=
  if i < start ∨ start+len ≤ i then s.byteAt i else none

theorem kept_init {s v base} (h : Matches base s v) (start len : Nat) :
    ∀ i b, s.kept start len i = some b → (v.ram[i]?.getD 0).val = b := by
  intro i b hb
  unfold Store.kept at hb
  split at hb
  · exact h.byteAt i b hb
  · contradiction

def Store.marked (s : Store) (start len x : Nat) (note : Nat → Option Nat) (i : Nat) :=
  if start ≤ i ∧ i < x then note i else s.kept start len i

theorem marked_init {s v base} (h : Matches base s v) (start len : Nat) (note : Nat → Option Nat) :
    ∀ i b, s.marked start len start note i = some b → (v.ram[i]?.getD 0).val = b := by
  intro i b hb
  unfold Store.marked at hb
  split at hb
  · omega
  · exact kept_init h start len i b hb

theorem marked_step {s : Store} {ram : List Byte} {start len x stride width : Nat}
    (val : Nat) (note : Nat → Option Nat) (lo : start ≤ x) (fit : width ≤ stride)
    (room : Stride.Fits ram.length width x)
    (prev : ∀ i b, s.marked start len x note i = some b → (ram[i]?.getD 0).val = b)
    (fact : ∀ i b, x ≤ i → i < x+stride → note i = some b →
        width = 1 ∧ stride = 1 ∧ val % 256 = b) :
    ∀ i b, s.marked start len (x+stride) note i = some b →
      ((Stride.put ram x width val)[i]?.getD 0).val = b := by
  intro i b hb
  by_cases mid : x ≤ i ∧ i < x+stride
  · rw [Store.marked,ite_eq_left (show start ≤ i ∧ i < x+stride by omega)] at hb
    obtain ⟨hw,hs,eq⟩ := fact i b mid.1 mid.2 hb
    have ix : i = x := by omega
    rw [writtenByte _ _ _ _ _ room (by omega),ix,Nat.sub_self,Nat.pow_zero,Nat.div_one]
    exact eq
  · rw [Stride.get_put]
    · apply prev
      have iff : (start ≤ i ∧ i < x) ↔ (start ≤ i ∧ i < x+stride) := by omega
      simpa only [Store.marked,iff] using hb
    · intro j hj
      have lim := room.2
      rw [mask,Nat.mod_eq_of_lt (show x+j < modulus by omega)]
      omega

def Store.dye (s : Store) (p n src : Reg) (width stride : Nat) : Option Nat :=
  if width = 1 ∧ stride = 1 ∧ src ≠ p ∧ src ≠ n then
    match s.reg src with
    | .known c => some (c % 256)
    | _ => none
  else none

def Store.filled (s : Store) (p n : Reg) (start len pos left : Nat)
    (color : Option Nat := none) : Store where
  size := s.size
  reg r := if r = p then .known pos else if r = n then .known left else s.reg r
  octet := s.marked start len pos (fun _ => color)
  writes := (start,len) :: s.writes
  cell q := if q+4 ≤ start ∨ start+len ≤ q then s.cell q else .unknown

theorem fill_safe {base s v} (width stride : Nat) (positive : 0 < width) (fits : width ≤ stride) (p n src : Reg) (hp : p ≠ 0) (hn : n ≠ 0) (ne : n ≠ p)
    (start len : Nat) (fit : start+stride*len ≤ s.size) (lim : start+stride*len < modulus) (small : len < modulus)
    (init : Matches base s v) (a : s.reg p = .known start) (b : s.reg n = .known len)
    (pos : 0 < len) :
    ∃ w, Flow.loop (fun v => v.get n) (fillBody width stride p n src) v = some (w,false) ∧
      Matches base (s.filled p n start (stride*len) (start+stride*len) 0 (s.dye p n src width stride)) w := by
  let I := fun u => ∃ x k : Nat, start ≤ x ∧ k+1 ≤ len ∧ x+stride*(k+1) = start+stride*len ∧
    Matches base (s.filled p n start (stride*len) x (k+1) (s.dye p n src width stride)) u
  apply Flow.invariant I
  · rintro u ⟨x,k,lo,bound,eq,h⟩
    rw [Nat.mul_succ] at eq
    have hx : u.get p = x := by simpa [Store.filled,Word.rep] using h.regs p
    have hk : u.get n = k+1 := by simpa [Store.filled,Word.rep,ne] using h.regs n
    have room : x+width ≤ u.ram.length ∧ x+width ≤ modulus :=
      ⟨Nat.le_trans (by omega : x+width ≤ s.size) h.size,by omega⟩
    let t : Values := {u with ram := Stride.put u.ram x width (u.get src),
                              log := u.log ++ [.store x width (u.get src)]}
    let w := (t.set n k).set p (x+stride)
    have mk : mask k = k := Nat.mod_eq_of_lt (by omega)
    have mx : mask (x+stride) = x+stride := Nat.mod_eq_of_lt (by omega)
    have wx : w.get p = x+stride := by simp [w,Values.get,Values.set,hp,mx]
    have wk : w.get n = k := by simp [w,Values.get,Values.set,hp,hn,ne,mk]
    have next : Matches base (s.filled p n start (stride*len) (x+stride) k (s.dye p n src width stride)) w := by
      refine ⟨?_,?_,?_,?_,?_⟩
      · simpa [Store.filled,w,t,Values.set,hp,hn,Stride.length_put] using h.size
      · intro r
        by_cases e : r = p
        · subst r; simpa [Store.filled,Word.rep] using wx
        by_cases d : r = n
        · subst r; simpa [Store.filled,Word.rep,ne] using wk
        simpa [Store.filled,w,t,Values.get,Values.set,hp,hn,e,d] using h.regs r
      · intro i sep
        have out : i < start ∨ start+stride*len ≤ i := sep (start,stride*len) (List.mem_cons_self ..)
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
      · simp only [w,t,Values.set,ite_eq_right hp,ite_eq_right hn]
        refine marked_step (s:=s) (start:=start) (len:=stride*len) (u.get src)
          (fun _ => s.dye p n src width stride) lo fits room h.bytes ?_
        intro i v' _ _ hb
        change s.dye p n src width stride = some v' at hb
        unfold Store.dye at hb
        split at hb
        next good =>
          split at hb
          next c rc =>
            cases hb
            have val : u.get src = c := by
              simpa [Store.filled,good.2.2.1,good.2.2.2,rc,Word.rep] using h.regs src
            exact ⟨good.1,good.2.1,by rw [val]⟩
          all_goals contradiction
        · contradiction
    have step : fillBody width stride p n src u = Flow.fork (fun v => v.get n ≠ v.get 0) Flow.again Flow.leave w := by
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
        (addImm ((t.set n (addImm (t.get n) (-1))).get p) stride)) = _
      rw [tn,decrement (by omega),tp,advanceImm (by omega)]
    cases k with
    | zero =>
      rw [Nat.mul_zero] at eq
      refine ⟨w,false,?_,?_⟩
      · rw [step]; simp [Flow.fork,wk,show w.get 0 = 0 from rfl,Flow.leave]
      · simpa [show x+stride = start+stride*len by omega] using next
    | succ k =>
      refine ⟨w,true,?_,?_⟩
      · rw [step]; simp [Flow.fork,wk,show w.get 0 = 0 from rfl,Flow.again]
      · exact ⟨⟨x+stride,k,by omega,by omega,by omega,next⟩,by rw [wk,hk]; omega⟩
  · refine ⟨start,len-1,Nat.le_refl _,by omega,by rw [Nat.sub_add_cancel pos],?_⟩
    rw [Nat.sub_add_cancel pos]
    refine ⟨init.size,?_,?_,?_,marked_init init _ _ _⟩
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

def Cert.stridedFill (width stride : Nat) (positive : 0 < width) (fits : width ≤ stride) (p n src : Reg) (hp : p ≠ 0) (hn : n ≠ 0) (ne : n ≠ p) :
    Cert (Flow.loop (fun v => v.get n) (fillBody width stride p n src)) where
  check s := match s.reg p,s.reg n with
    | .known x,.known k =>
      if x+stride*k ≤ s.size ∧ x+stride*k < modulus ∧ k < modulus ∧ 0 < k then
        some (s.filled p n x (stride*k) (x+stride*k) 0 (s.dye p n src width stride),false)
      else none
    | _,_ => none
  safe := by
    intro base s v t flag h e
    split at e
    next x k a b =>
      split at e
      next ok =>
        cases e
        exact fill_safe width stride positive fits p n src hp hn ne x k ok.1 ok.2.1 ok.2.2.1 h a b ok.2.2.2
      · contradiction
    · contradiction

def Cert.fill := Cert.stridedFill 1 1 (by decide) (by decide)

end RV2Lean.Flow.Layout
