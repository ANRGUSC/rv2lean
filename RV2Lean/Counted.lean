import RV2Lean.Fill

/-! A loop body may itself contain verified loops. The invariant is indexed by
the remaining count. Only the checker is accelerated, never the extracted code. -/
open Machine.RiscV
namespace RV2Lean.Flow.Layout

theorem counted {body : Fn} (n : Reg) (I : Nat → Values → Prop)
    (readCount : ∀ k u, I k u → u.get n = k)
    (step : ∀ k u, I (k+1) u → ∃ w, body u = some (w,decide (k ≠ 0)) ∧ I k w)
    (len : Nat) (pos : 0 < len) (v : Values) (init : I len v) :
    ∃ w, Flow.loop (fun u => u.get n) body v = some (w,false) ∧ I 0 w := by
  apply Flow.invariant (fun u => ∃ k, I (k+1) u) (I 0)
  · rintro u ⟨k,h⟩
    obtain ⟨w,run,out⟩ := step k u h
    refine ⟨w,_,run,?_⟩
    cases k with
    | zero => exact out
    | succ k => exact ⟨⟨k,out⟩,by rw [readCount _ _ out,readCount _ _ h]; omega⟩
  · exact ⟨len-1,by rwa [Nat.sub_add_cancel pos]⟩

def finishCount (p n : Reg) (stride : Nat) :=
  Flow.seq (Flow.assign n (fun v => addImm (v.get n) (-1)))
    (Flow.seq (Flow.assign p (fun v => addImm (v.get p) stride))
      (Flow.fork (fun v => v.get n ≠ v.get 0) Flow.again Flow.leave))

theorem finishCount_step {p n : Reg} {stride x k : Nat} {v : Values}
    (hp : p ≠ 0) (hn : n ≠ 0) (ne : n ≠ p)
    (a : v.get p = x) (b : v.get n = k+1)
    (limit : x+stride < modulus) (size : k+1 < modulus) :
    finishCount p n stride v = some (((v.set n k).set p (x+stride)),decide (k ≠ 0)) := by
  have xp : (v.set n k).get p = x := by
    simpa [Values.set,Values.get,hp,hn,Ne.symm ne] using a
  have kn : ((v.set n k).set p (x+stride)).get n = k := by
    have h : mask k = k := Nat.mod_eq_of_lt (by omega)
    simp [Values.set,Values.get,hp,hn,ne,h]
  simp only [finishCount,Flow.seq,Flow.assign,Flow.leave,Option.bind_eq_bind,
    Option.bind,Bool.false_eq_true,↓reduceIte,b,decrement size,xp,advanceImm limit]
  unfold Flow.fork
  have zero : ((v.set n k).set p (x+stride)).get 0 = 0 := rfl
  cases k <;> simp [kn,zero,Flow.again,Flow.leave]

theorem addZero {x : Nat} (lt : x < modulus) : addImm x 0 = x := by
  have m : mask x = x := Nat.mod_eq_of_lt lt
  simpa only [m] using move x

/-- The accumulator operator can be any pure binary operation. The exact
    result is retained in Values, but not needed for addressing or termination. -/
def foldBody (p n tmp acc : Reg) (width stride : Nat) (op : Nat → Nat → Nat) :=
  Flow.seq (Flow.load tmp width (fun v => addImm (v.get p) 0) id)
    (Flow.seq (Flow.assign acc (fun v => op (v.get acc) (v.get tmp))) (finishCount p n stride))

def Store.folded (s : Store) (p n tmp acc : Reg) (x k : Nat) : Store :=
  { s with reg := fun r => if r = p then .known x else if r = n then .known k
    else if r = tmp ∨ r = acc then .unknown else s.reg r }

def Distinct (p n t a : Reg) :=
  p ≠ 0 ∧ n ≠ 0 ∧ n ≠ p ∧ t ≠ 0 ∧ a ≠ 0 ∧ p ≠ t ∧ n ≠ t ∧ p ≠ a ∧ n ≠ a ∧ a ≠ t

theorem seq_run {v w : Values} {f : Fn} (g : Fn) (ok : f v = some (w,false)) :
    Flow.seq f g v = g w := by
  unfold Flow.seq
  rw [ok]
  rfl

theorem load_run (ext : Nat → Nat) {p t : Reg} {width x : Nat} {u : Values}
    (xp : u.get p = x) (lt : x < modulus)
    (room : x+width ≤ u.ram.length ∧ x+width ≤ modulus) :
    Flow.load t width (fun v => addImm (v.get p) 0) ext u =
      some ({u.set t (ext (Stride.fetch u.ram x width)) with log := u.log ++ [.load x width]},false) := by
  simp only [Flow.load,xp,addZero lt,ite_eq_left room,Flow.leave]

theorem assign_run (r : Reg) (f : Values → Nat) (g : Fn) (v : Values) :
    Flow.seq (Flow.assign r f) g v = g (v.set r (f v)) := rfl

theorem fold_run {p n t a : Reg} {width stride x : Nat} (op : Nat → Nat → Nat)
    {u : Values} (xp : u.get p = x) (lt : x < modulus)
    (room : x+width ≤ u.ram.length ∧ x+width ≤ modulus) :
    foldBody p n t a width stride op u =
      let l : Values := {u.set t (Stride.fetch u.ram x width) with log := u.log ++ [.load x width]}
      finishCount p n stride (l.set a (op (l.get a) (l.get t))) := by
  unfold foldBody
  rw [seq_run _ (load_run id xp lt room),assign_run]
  simp only [id_eq]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem fold_safe {s base v} (p n t a : Reg) (width stride : Nat) (op : Nat → Nat → Nat)
    (regs : Distinct p n t a) (space : width ≤ stride)
    (start len : Nat) (init : Matches base s v)
    (ap : s.reg p = .known start) (an : s.reg n = .known len)
    (fit : start+stride*len ≤ s.size) (lim : start+stride*len < modulus)
    (small : len < modulus) (pos : 0 < len) :
    ∃ w, Flow.loop (fun u => u.get n) (foldBody p n t a width stride op) v = some (w,false) ∧
      Matches base (s.folded p n t a (start+stride*len) 0) w := by
  obtain ⟨hp,hn,ne,ht,ha,pt,nt,pa,na,_⟩ := regs
  let I := fun k u => k ≤ len ∧ ∃ x, x+stride*k = start+stride*len ∧
    Matches base (s.folded p n t a x k) u
  have readCount : ∀ k u, I k u → u.get n = k := by
    rintro k u ⟨_,_,_,h⟩
    simpa [Store.folded,Word.rep,ne] using h.regs n
  have initial : I len v := by
    refine ⟨Nat.le_refl _,start,rfl,init.size,?_,init.outside,init.memory,init.bytes⟩
    intro i
    simp only [Store.folded]
    split
    next e => subst i; simpa [ap] using init.regs p
    split
    next e => subst i; simpa [an] using init.regs n
    split
    · trivial
    · exact init.regs i
  have step : ∀ k u, I (k+1) u → ∃ w, foldBody p n t a width stride op u =
      some (w,decide (k ≠ 0)) ∧ I k w := by
    intro k u pre
    have kn := readCount _ _ pre
    obtain ⟨le,x,eq,h⟩ := pre
    rw [Nat.mul_succ] at eq
    have xp : u.get p = x := by simpa [Store.folded,Word.rep] using h.regs p
    have room : x+width ≤ u.ram.length ∧ x+width ≤ modulus :=
      ⟨Nat.le_trans (by omega : x+width ≤ s.size) h.size,by omega⟩
    let l : Values := {u.set t (Stride.fetch u.ram x width) with log := u.log ++ [.load x width]}
    let z := l.set a (op (l.get a) (l.get t))
    have zp : z.get p = x := by simpa [z,l,Values.get,Values.set,ha,ht,pa,pt] using xp
    have zn : z.get n = k+1 := by simpa [z,l,Values.get,Values.set,ha,ht,na,nt] using kn
    refine ⟨(z.set n k).set p (x+stride),?_,by omega,x+stride,by omega,?_⟩
    · rw [fold_run op xp (by omega) room]
      exact finishCount_step hp hn ne zp zn (by omega) (by omega)
    · as_aux_lemma =>
       have mk : mask k = k := Nat.mod_eq_of_lt (by omega)
       have mx : mask (x+stride) = x+stride := Nat.mod_eq_of_lt (by omega)
       simp only [z,l,Values.set,ite_eq_right hp,ite_eq_right hn,ite_eq_right ht,ite_eq_right ha]
       refine ⟨h.size,?_,h.outside,h.memory,h.bytes⟩
       intro i
       by_cases e : i = p
       · subst i; simp [Store.folded,Word.rep,Values.get,hp,mx]
       by_cases d : i = n
       · subst i; simp [Store.folded,Word.rep,Values.get,hn,ne,mk]
       by_cases c : i = t ∨ i = a
       · simp [Store.folded,Word.rep,e,d,c]
       simp only [not_or] at c
       simpa [Store.folded,Values.get,e,d,c.1,c.2] using h.regs i
  obtain ⟨w,run,_,x,hx,out⟩ := counted n I readCount step len pos v initial
  simp only [Nat.mul_zero,Nat.add_zero] at hx
  rw [hx] at out
  exact ⟨w,run,out⟩

def Cert.fold (p n t a : Reg) (width stride : Nat) (op : Nat → Nat → Nat)
    (regs : Distinct p n t a) (space : width ≤ stride) :
    Cert (Flow.loop (fun u => u.get n) (foldBody p n t a width stride op)) where
  check s := match s.reg p, s.reg n with
    | .known x,.known k =>
      if x+stride*k ≤ s.size ∧ x+stride*k < modulus ∧ k < modulus ∧ 0 < k then
        some (s.folded p n t a (x+stride*k) 0,false)
      else none
    | _,_ => none
  safe := by
    intro base s v t' flag h e
    split at e
    next x k ap an =>
      split at e
      next ok =>
        cases e
        exact fold_safe p n t a width stride op regs space x k h ap an ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
      · contradiction
    · contradiction

def bump (r : Reg) (d : Int) := Flow.assign r (fun v => addImm (v.get r) d)

theorem swap_bumps {r s : Reg} (hr : r ≠ 0) (hs : s ≠ 0) (ne : r ≠ s)
    (d e : Int) (f : Fn) :
    Flow.seq (bump r d) (Flow.seq (bump s e) f) =
    Flow.seq (bump s e) (Flow.seq (bump r d) f) := by
  funext u
  unfold bump
  simp only [assign_run,Values.get,Values.set,ite_eq_right hr,ite_eq_right hs,
    ite_eq_right ne,ite_eq_right (Ne.symm ne)]
  congr 2
  funext i
  by_cases h : i = r
  · subst i; simp [ne]
  · simp [h]

def copyTail (p n a : Reg) (stride : Nat) (last : Bool) : Fn :=
  if last then
    Flow.seq (bump n (-1)) (Flow.seq (bump p stride) (Flow.seq (bump a stride)
      (Flow.fork (fun v => v.get n ≠ v.get 0) Flow.again Flow.leave)))
  else Flow.seq (bump a stride) (finishCount p n stride)

theorem tail_eq {p n a : Reg} (stride : Nat) (last : Bool)
    (hp : p ≠ 0) (hn : n ≠ 0) (ha : a ≠ 0) (pa : p ≠ a) (na : n ≠ a) :
    copyTail p n a stride last = Flow.seq (bump a stride) (finishCount p n stride) := by
  cases last
  · rfl
  · simp only [copyTail,ite_true]
    rw [swap_bumps hp ha pa, swap_bumps hn ha na]
    rfl

/-- A forward traversal copies what it actually reads, even for overlapping
    ranges. No disjointness assumption or snapshot semantics are needed. -/
def copyBody (p n t a : Reg) (width stride : Nat) (ext : Nat → Nat) (last : Bool) :=
  Flow.seq (Flow.load t width (fun v => addImm (v.get a) 0) ext)
    (Flow.seq (Flow.store width (fun v => addImm (v.get p) 0) (fun v => v.get t))
      (copyTail p n a stride last))

/-- Forward only known bytes whose source cannot have been overwritten. -/
def Store.copiedByte (s : Store) (src width stride : Nat) (ext : Nat → Nat) (start span i : Nat) :=
  if width = 1 ∧ stride = 1 then
    (s.kept start span (src+(i-start))).map (fun b => mask (ext b) % 256)
  else none

theorem copied_step {s : Store} {ram : List Byte} {src start x y width stride span : Nat}
    (ext : Nat → Nat) (lo : start ≤ x) (hi : x + stride ≤ start + span)
    (space : width ≤ stride) (room : Stride.Fits ram.length width x)
    (src_y : src+(x-start) = y) (lim : y < modulus)
    (prev : ∀ i b, s.marked start span x (s.copiedByte src width stride ext start span) i =
        some b → (ram[i]?.getD 0).val = b) :
    ∀ i b, s.marked start span (x+stride) (s.copiedByte src width stride ext start span) i =
        some b → ((Stride.put ram x width (mask (ext (Stride.fetch ram y width))))[i]?.getD 0).val = b := by
  refine marked_step (ram:=ram) (s:=s) (start:=start) (len:=span) (mask (ext (Stride.fetch ram y width)))
    (s.copiedByte src width stride ext start (span)) lo space room prev ?_
  intro i b low hi fact
  unfold Store.copiedByte at fact
  split at fact
  next unit =>
    obtain ⟨one,step⟩ := unit
    have ix : i = x := by omega
    rw [ix,src_y] at fact
    obtain ⟨uval,prior,eq'⟩ := Option.map_eq_some_iff.mp fact
    have outside : y < start ∨ start+span ≤ y := by
      unfold Store.kept at prior
      split at prior
      · assumption
      · contradiction
    have yy : (ram[y]?.getD 0).val = uval := by
      apply prev
      change s.marked start (span) x (s.copiedByte src width stride ext start (span)) y = some uval
      rw [Store.marked,ite_eq_right (by omega : ¬(start ≤ y ∧ y < x))]
      exact prior
    have read1 : Stride.fetch ram y width = uval := by
      rw [one]
      simp [Stride.fetch, show List.range 1 = [0] from rfl, show mask y = y from Nat.mod_eq_of_lt lim,yy]
    refine ⟨one,step,?_⟩
    simpa only [read1] using eq'
  · contradiction

def Store.copied (s : Store) (p n t a : Reg) (src width stride : Nat) (ext : Nat → Nat)
    (start span x y k : Nat) : Store :=
  {s.filled p n start span x k with
    banks := none
    octet := s.marked start span x (s.copiedByte src width stride ext start span)
    reg := fun r => if r = a then .known y else if r = t then .unknown else
      (s.filled p n start span x k).reg r}

theorem store_run {p t : Reg} {width x : Nat} {u : Values}
    (xp : u.get p = x) (lt : x < modulus)
    (room : x+width ≤ u.ram.length ∧ x+width ≤ modulus) :
    Flow.store width (fun v => addImm (v.get p) 0) (fun v => v.get t) u =
      some ({u with ram := Stride.put u.ram x width (u.get t),
                    log := u.log ++ [.store x width (u.get t)]},false) := by
  simp only [Flow.store,xp,addZero lt,ite_eq_left room,Flow.leave]

set_option maxHeartbeats 4000000 in
theorem copy_safe {s base v} (p n t a : Reg) (width stride : Nat) (ext : Nat → Nat) (last : Bool)
    (regs : Distinct p n t a) (space : width ≤ stride)
    (start src len : Nat) (init : Matches base s v)
    (ap : s.reg p = .known start) (an : s.reg n = .known len) (aa : s.reg a = .known src)
    (fit : start+stride*len ≤ s.size) (lim : start+stride*len < modulus)
    (readFit : src+stride*len ≤ s.size) (readLim : src+stride*len < modulus)
    (small : len < modulus) (pos : 0 < len) :
    ∃ w, Flow.loop (fun u => u.get n) (copyBody p n t a width stride ext last) v = some (w,false) ∧
      Matches base (s.copied p n t a src width stride ext start (stride*len) (start+stride*len) (src+stride*len) 0) w := by
  obtain ⟨hp,hn,ne,ht,ha,pt,nt,pa,na,at'⟩ := regs
  let I := fun k u => k ≤ len ∧ ∃ x y, start ≤ x ∧ x+stride*k = start+stride*len ∧
    y+stride*k = src+stride*len ∧ Matches base (s.copied p n t a src width stride ext start (stride*len) x y k) u
  have readCount : ∀ k u, I k u → u.get n = k := by
    rintro k u ⟨_,_,_,_,_,_,h⟩
    simpa [Store.copied,Store.filled,Word.rep,na,nt,ne] using h.regs n
  have initial : I len v := by
    refine ⟨Nat.le_refl _,start,src,Nat.le_refl _,rfl,rfl,init.size,?_,?_,?_,marked_init init _ _ _⟩
    · intro r
      by_cases i : r = a
      · subst r; simpa [Store.copied,aa] using init.regs a
      by_cases j : r = t
      · simp [Store.copied,j,Ne.symm at',Word.rep]
      by_cases e : r = p
      · subst r; simpa [Store.copied,Store.filled,pa,pt,ap] using init.regs p
      by_cases d : r = n
      · subst r; simpa [Store.copied,Store.filled,na,nt,ne,an] using init.regs n
      simpa [Store.copied,Store.filled,i,j,e,d] using init.regs r
    · exact fun i sep => init.outside i fun pair mem => sep pair (List.mem_cons_of_mem _ mem)
    · intro q hq
      simp only [Store.copied,Store.filled]
      split
      · exact init.memory q hq
      · trivial
  have step : ∀ k u, I (k+1) u → ∃ w, copyBody p n t a width stride ext last u =
      some (w,decide (k ≠ 0)) ∧ I k w := by
    intro k u pre
    have kn := readCount _ _ pre
    obtain ⟨le,x,y,lo,eq,ey,h⟩ := pre
    rw [Nat.mul_succ] at eq ey
    have xp : u.get p = x := by simpa [Store.copied,Store.filled,Word.rep,pa,pt] using h.regs p
    have ya : u.get a = y := by simpa [Store.copied,Word.rep] using h.regs a
    have read : y+width ≤ u.ram.length ∧ y+width ≤ modulus :=
      ⟨Nat.le_trans (by omega : y+width ≤ s.size) h.size,by omega⟩
    let l : Values := {u.set t (ext (Stride.fetch u.ram y width)) with log := u.log ++ [.load y width]}
    let m : Values := {l with ram := Stride.put l.ram x width (l.get t),
                              log := l.log ++ [.store x width (l.get t)]}
    let z := m.set a (y+stride)
    have lp : l.get p = x := by simpa [l,Values.get,Values.set,ht,pt] using xp
    have room : x+width ≤ l.ram.length ∧ x+width ≤ modulus := by
      simp only [l,Values.set,ite_eq_right ht]
      exact ⟨Nat.le_trans (by omega : x+width ≤ s.size) h.size,by omega⟩
    have ma : m.get a = y := by simpa [m,l,Values.get,Values.set,ht,at'] using ya
    have zp : z.get p = x := by simpa [z,m,Values.get,Values.set,ha,pa] using lp
    have zn : z.get n = k+1 := by simpa [z,m,l,Values.get,Values.set,ha,ht,na,nt] using kn
    refine ⟨(z.set n k).set p (x+stride),?_,by omega,x+stride,y+stride,by omega,by omega,by omega,?_⟩
    · unfold copyBody
      rw [seq_run _ (load_run ext ya (by omega) read),seq_run _ (store_run lp (by omega) room),tail_eq stride last hp hn ha pa na]
      unfold bump
      rw [assign_run]
      change finishCount p n stride (m.set a (addImm (m.get a) stride)) = _
      rw [ma,advanceImm (by omega)]
      exact finishCount_step hp hn ne zp zn (by omega) (by omega)
    · have mk : mask k = k := Nat.mod_eq_of_lt (by omega)
      have mx : mask (x+stride) = x+stride := Nat.mod_eq_of_lt (by omega)
      have my : mask (y+stride) = y+stride := Nat.mod_eq_of_lt (by omega)
      refine ⟨?_,?_,?_,?_,?_⟩
      · simpa [Store.copied,Store.filled,z,m,l,Values.set,hp,hn,ha,ht,Stride.length_put] using h.size
      · intro r
        simp only [z,m,l,Values.set,ite_eq_right hp,ite_eq_right hn,ite_eq_right ha,ite_eq_right ht]
        by_cases e : r = p
        · subst r; simp [Store.copied,Store.filled,Word.rep,Values.get,hp,pa,pt,mx]
        by_cases d : r = n
        · subst r; simp [Store.copied,Store.filled,Word.rep,Values.get,hn,na,nt,ne,mk]
        by_cases i : r = a
        · subst r; simp [Store.copied,Word.rep,Values.get,ha,Ne.symm pa,Ne.symm na,my]
        by_cases j : r = t
        · simp [Store.copied,j,Ne.symm at',Word.rep]
        simpa [Store.copied,Store.filled,Values.get,e,d,i,j] using h.regs r
      · intro i sep
        have out : i < start ∨ start+stride*len ≤ i := sep (start,stride*len) (List.mem_cons_self ..)
        simp only [z,m,l,Values.set,ite_eq_right hp,ite_eq_right hn,ite_eq_right ha,ite_eq_right ht]
        refine Eq.trans (Stride.get_put _ _ _ _ _ ?_) (h.outside i sep)
        intro j hj
        rw [mask,Nat.mod_eq_of_lt (show x+j < modulus by omega)]
        omega
      · intro q hq
        have prev := h.memory q hq
        simp only [Store.copied,Store.filled] at prev ⊢
        split
        next sep =>
          simp only [z,m,l,Values.set,ite_eq_right hp,ite_eq_right hn,ite_eq_right ha,ite_eq_right ht]
          rw [away _ _ _ _ _ (by omega) hq (by omega)]
          rwa [ite_eq_left sep] at prev
        · trivial
      · simp only [Values.get,z,m,l,Values.set,ite_eq_right hp,ite_eq_right hn,ite_eq_right ha,ite_eq_right ht,mask_mask, ↓reduceIte]
        have roomu : Stride.Fits u.ram.length width x := by simpa [Stride.Fits,l,Values.set,ht] using room
        exact copied_step (s:=s) (src:=src) (start:=start) (span:=stride*len) ext lo
          (by omega) space roomu (by omega) (by omega) h.bytes
  obtain ⟨w,run,_,x,y,_,hx,hy,out⟩ := counted n I readCount step len pos v initial
  simp only [Nat.mul_zero,Nat.add_zero] at hx hy
  rw [hx,hy] at out
  exact ⟨w,run,out⟩

def Cert.copy (p n t a : Reg) (width stride : Nat) (ext : Nat → Nat) (last : Bool) (regs : Distinct p n t a) (space : width ≤ stride) :
    Cert (Flow.loop (fun u => u.get n) (copyBody p n t a width stride ext last)) where
  check s := match s.reg p, s.reg n, s.reg a with
    | .known x,.known k,.known y =>
      if x+stride*k ≤ s.size ∧ x+stride*k < modulus ∧ y+stride*k ≤ s.size ∧
          y+stride*k < modulus ∧ k < modulus ∧ 0 < k then
        some (s.copied p n t a y width stride ext x (stride*k) (x+stride*k) (y+stride*k) 0,false)
      else none
    | _,_,_ => none
  safe := by
    intro base s v t' flag h e
    split at e
    next x k y ap an aa =>
      split at e
      next ok =>
        cases e
        exact copy_safe p n t a width stride ext last regs space x y k h ap an aa ok.1 ok.2.1
          ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2.1 ok.2.2.2.2.2
      · contradiction
    · contradiction

end RV2Lean.Flow.Layout
