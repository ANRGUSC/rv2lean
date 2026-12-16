import RV2Lean.Domain
import RV2Lean.Effect

/-! A certified abstraction for data-independent control and addressing.
Only public arguments and metadata are numbers. A saved register keeps its
identity across spills. No other data can justify a branch or an address. -/

open Machine.RiscV
namespace RV2Lean.Flow

structure Layout where
  size : Nat
  sp : Nat
  args : List Nat
  words : List (Nat × Nat) := []

namespace Layout

inductive Word where
  | known (n : Nat)
  | saved (r : Reg)
  | unknown
  deriving DecidableEq

/-- A persistent radix tree, indexed by low bits of a page number. Conflicts
    share a bucket, whose function still checks the full byte address. -/
inductive Banks where
  | flat (page : Nat → Word × Option Nat)
  | split (left right : Banks)

namespace Banks
abbrev Page := Nat → Word × Option Nat

def left : Banks → Banks
  | .flat f => .flat f
  | .split x _ => x

def right : Banks → Banks
  | .flat f => .flat f
  | .split _ y => y

def get (t : Banks) (d k : Nat) : Page :=
  match d with
  | 0 => match t with
    | .flat f => f
    | .split .. => fun _ => (.unknown, none)
  | n+1 => if k%2 = 0 then t.left.get n (k/2) else t.right.get n (k/2)

def set (t : Banks) (d k : Nat) (v : Page) : Banks :=
  match d with
  | 0 => .flat v
  | n+1 => if k%2 = 0 then .split (t.left.set n (k/2) v) t.right
    else .split t.left (t.right.set n (k/2) v)

theorem get_set (t : Banks) (d k j : Nat) (v : Page) (hk : k < 2^d) (hj : j < 2^d) :
    (t.set d k v).get d j = if j = k then v else t.get d j := by
  induction d generalizing t k j with
  | zero => simp [set,get,show j = k by simp at hk hj; omega]
  | succ d ih =>
    rw [Nat.pow_succ] at hk hj
    simp only [set,get]
    split <;> split <;> simp only [left,right]
    all_goals try rw [ih _ _ _ (by omega) (by omega)]
    all_goals
      by_cases eq : j = k
      · subst j; first | omega | simp
      · rw [ite_eq_right eq]
        try first | rfl | rw [ite_eq_right (show j/2 ≠ k/2 by omega)]

theorem get_flat (f : Page) (d k : Nat) : (flat f).get d k = f := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp [get,left,right,ih]

def key (i : Nat) := i/8/8192%2 + 2*(i/8%128)
def atByte (t : Banks) (i : Nat) := t.get 8 (key i) i
end Banks

structure Store where
  size : Nat
  reg : Reg → Word
  cell : Nat → Word
  octet : Nat → Option Nat := fun _ => none
  /-- Store addresses and byte widths, most recent first. -/
  writes : List (Nat × Nat) := []
  banks : Option {t : Banks // ∀ i, t.atByte i = (cell i,octet i)} := none

def Outside (writes : List (Nat × Nat)) (i : Nat) : Prop :=
  ∀ pair ∈ writes, i < pair.1 ∨ pair.1 + pair.2 ≤ i

/-- Check byte ranges (start, length) against the caller's writable regions. -/
def within (writes allowed : List (Nat × Nat)) : Bool :=
  writes.all fun w => allowed.any fun r =>
    decide (r.1 ≤ w.1 ∧ w.1 + w.2 ≤ r.1 + r.2)

theorem Outside.mono {writes allowed : List (Nat × Nat)} {i : Nat}
    (sep : Outside allowed i) (ok : within writes allowed = true) : Outside writes i := by
  intro w hw
  obtain ⟨r,hr,cover⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok w hw)
  have bounds := of_decide_eq_true cover
  have := sep r hr
  omega

def initial (l : Layout) : Store where
  size := l.size
  reg i := if i = 0 ∨ i = 1 then .known 0 else if i = 2 then .known l.sp else
    if 10 ≤ i.val ∧ i.val < 18 then
      match l.args[i.val - 10]? with
      | some x => .known x
      | none => .saved i
    else .saved i
  cell p := match l.words.lookup p with
    | some n => .known n
    | none => .unknown

def Word.rep (base : Values) (x : Nat) : Word → Prop
  | .known n => x = n
  | .saved r => x = base.get r
  | .unknown => True

structure Matches (base : Values) (s : Store) (v : Values) : Prop where
  size : s.size ≤ v.ram.length
  regs : ∀ r, (s.reg r).rep base (v.get r)
  outside : ∀ i, Outside s.writes i → v.ram[i]? = base.ram[i]?
  memory : ∀ p, p + 4 ≤ modulus → (s.cell p).rep base (mask (Stride.fetch v.ram p 4))

  bytes : ∀ i b, s.octet i = some b → (v.ram[i]?.getD 0).val = b

def Entry (l : Layout) (v : Values) := Matches v l.initial v
/-- A finite witness check for the quantified entry predicate. -/
def admits (l : Layout) (v : Values) : Bool :=
  decide (l.size ≤ v.ram.length) &&
  (List.finRange 32).all (fun i => match l.initial.reg i with
    | .known n => decide (v.get i = n)
    | .saved r => decide (v.get i = v.get r)
    | .unknown => true) &&
  l.words.all (fun pair => decide (mask (Stride.fetch v.ram pair.1 4) = pair.2))

theorem entry_of_admits {l : Layout} {v : Values} (h : l.admits v = true) : l.Entry v := by
  simp only [admits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨h.1.1,?_,fun _ _ => rfl,?_,by simp [initial]⟩
  · intro i
    have a := h.1.2 i (List.mem_finRange i)
    cases e : l.initial.reg i <;> simp [e,Word.rep] at a ⊢ <;> assumption
  · intro p _
    simp only [initial]
    split
    next x hx =>
      obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp hx
      exact h.2 (p,x) (by rw [eq]; simp)
    · trivial


def Store.set (s : Store) (d : Reg) (x : Word) : Store :=
  if d = 0 then s else {s with reg := fun i => bif Nat.beq i.val d.val then x else s.reg i}

theorem Matches.set {base v : Values} {s : Store} (h : Matches base s v)
    (d : Reg) {x : Nat} {a : Word} (ha : a.rep base (mask x)) :
    Matches base (s.set d a) (v.set d x) := by
  by_cases hd : d = 0
  · simpa [Store.set,Values.set,hd] using h
  simp only [Store.set,Values.set,ite_eq_right hd]
  refine ⟨h.size,?_,h.outside,h.memory,h.bytes⟩
  intro r
  by_cases hr : r = d
  · subst r
    simp [Values.get,hd,mask_mask,ha]
  · have hne : Nat.beq r.val d.val = false := by
      apply Bool.eq_false_iff.mpr
      exact fun e => hr (Fin.ext (Nat.eq_of_beq_eq_true e))
    simpa [Values.get,hr,hne] using h.regs r

def Store.write (s : Store) (p n : Nat) (x : Word) : Store :=
  {s with banks := none, octet := fun _ => none, writes := (p,n) :: s.writes, cell := fun q =>
    if p = q ∧ n = 4 then x else
    if q+4 ≤ p ∨ p+n ≤ q then s.cell q else .unknown}

theorem away (m : List Byte) (p n q x : Nat) (hp : p+n ≤ modulus) (hq : q+4 ≤ modulus)
    (sep : q+4 ≤ p ∨ p+n ≤ q) :
    Stride.fetch (Stride.put m p n x) q 4 = Stride.fetch m q 4 := by
  unfold Stride.fetch
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [Stride.get_put]
  intro j hj
  unfold mask
  rw [Nat.mod_eq_of_lt (show p+j < modulus by omega),
      Nat.mod_eq_of_lt (show q+i < modulus by omega)]
  omega

theorem Matches.write {base v : Values} {s : Store} (h : Matches base s v)
    (p n : Nat) (src : Reg) (ok : Stride.Fits s.size n p) (log : List Event) :
    Matches base (s.write p n (s.reg src))
      {v with ram := Stride.put v.ram p n (v.get src), log} := by
  refine ⟨by simpa [Store.write,Stride.length_put] using h.size,h.regs,?_,?_,by simp [Store.write]⟩
  · intro i hi
    have sep : i < p ∨ p+n ≤ i := hi (p,n) (List.mem_cons_self ..)
    refine Eq.trans (Stride.get_put _ _ _ _ _ ?_) (h.outside i ?_)
    · intro j hj
      have lim := ok.2
      rw [mask,Nat.mod_eq_of_lt (show p+j < modulus by omega)]
      omega
    · intro pair hp
      exact hi pair (List.mem_cons_of_mem _ hp)
  have fits : Stride.Fits v.ram.length n p := ⟨Nat.le_trans ok.1 h.size,ok.2⟩
  intro q hq
  simp only [Store.write]
  split
  next he =>
    obtain ⟨rfl,rfl⟩ := he
    rw [StackSlot.restore _ _ _ fits,mask_mask]
    simpa [Values.get,mask_mask,apply_ite,show mask 0 = 0 from rfl] using h.regs src
  split
  next sep =>
    rw [away _ _ _ _ _ ok.2 hq sep]
    exact h.memory q hq
  · exact True.intro

/-- Never traverse the accumulated register writes looking for x0.
    Instruction templates also use x0 for unused operands. -/
def Store.operand (s : Store) (r : Reg) : Word :=
  if r = 0 then .known 0 else s.reg r

theorem Matches.operand {base s v} (h : Matches base s v) (r : Reg) :
    (s.operand r).rep base (v.get r) := by
  unfold Store.operand
  split
  next z => subst r; rfl
  · exact h.regs r

structure Cert (f : Fn) where
  check : Store → Option (Store × Bool)
  safe : ∀ {base s v t b}, Matches base s v → check s = some (t,b) →
    ∃ w, f v = some (w,b) ∧ Matches base t w
  effect : Effect f := ⟨fun _ => false, by simp⟩

namespace Cert
variable {f g : Fn}

def leave : Cert Flow.leave where
  effect := Effect.leave
  check s := some (s,false)
  safe := by intro _ _ v _ _ h e; cases e; exact ⟨v,rfl,h⟩

def again : Cert Flow.again where
  effect := Effect.again
  check s := some (s,true)
  safe := by intro _ _ v _ _ h e; cases e; exact ⟨v,rfl,h⟩

def seq (a : Cert f) (b : Cert g) : Cert (Flow.seq f g) where
  effect := Effect.seq a.effect b.effect
  check s := match a.check s with
    | some (u,false) => b.check u
    | _ => none
  safe := by
    intro base s v t flag h e
    split at e
    next u step =>
      obtain ⟨w,run,hw⟩ := a.safe h step
      simpa [Flow.seq,run] using b.safe hw e
    · contradiction

def assign (d a b : Reg) (op : Nat → Nat → Nat) :
    Cert (Flow.assign d (fun v => op (v.get a) (v.get b))) where
  effect := Effect.assign
  check s := some (s.set d (match s.operand a, s.operand b with
    | .known x, .known y => .known (mask (op x y))
    | _, _ => .unknown),false)
  safe := by
    intro base s v t flag h e
    cases e
    refine ⟨_,rfl,h.set _ ?_⟩
    have ha := h.operand a
    have hb := h.operand b
    split
    next x y ax by' =>
      rw [ax] at ha
      rw [by'] at hb
      simp [Word.rep] at ha hb ⊢
      rw [ha,hb]
    · trivial

def fork (a b : Reg) (cond : Nat → Nat → Prop) [∀ x y, Decidable (cond x y)]
    (yes : Cert f) (no : Cert g) :
    Cert (Flow.fork (fun v => cond (v.get a) (v.get b)) f g) where
  effect := Effect.fork yes.effect no.effect
  check s := match s.operand a, s.operand b with
    | .known x, .known y => if cond x y then yes.check s else no.check s
    | _, _ => none
  safe := by
    intro base s v t flag h e
    split at e
    next x y ax by' =>
      have ha := h.operand a
      have hb := h.operand b
      rw [ax] at ha
      rw [by'] at hb
      simp [Word.rep] at ha hb
      dsimp only [Flow.fork]
      simp only [ha,hb]
      split at e
      next hc => rw [ite_eq_left hc]; exact yes.safe h e
      next hc => rw [ite_eq_right hc]; exact no.safe h e
    · contradiction

def indirect (src : Reg) (off : Int) (q : Nat) :
    Cert (Flow.guardTarget (fun v => addImm (v.get src) off &&& 0xfffffffe) q) where
  effect := Effect.target
  check s := match s.reg src with
    | .known x => if addImm x off &&& 0xfffffffe = q then some (s,false) else none
    | _ => none
  safe := by
    intro base s v t flag h e
    split at e
    next x ax =>
      have ha := h.regs src
      rw [ax] at ha
      change v.get src = x at ha
      split at e
      next ok =>
        cases e
        exact ⟨v,by simp [Flow.guardTarget,ha,ok,Flow.leave],h⟩
      · contradiction
    · contradiction

/-- A return is the same checked transfer through ra with zero displacement. -/
def target (q : Nat) := indirect 1 0 q

def readAt (d : Reg) (n : Nat) (a : Reg) (off : Int) (ext : Nat → Nat)
    (cell : Store → Nat → Word)
    (read : ∀ {base s v}, Matches base s v → ∀ p, p+n ≤ modulus →
      (cell s p).rep base (mask (ext (Stride.fetch v.ram p n)))) :
    Cert (Flow.load d n (fun v => addImm (v.get a) off) ext) where
  effect := Effect.load
  check s := match s.reg a with
    | .known x =>
      let p := addImm x off
      if p+n ≤ s.size ∧ p+n ≤ modulus then
        some (s.set d (cell s p), false)
      else none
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
        dsimp only [Flow.load]
        have fits := And.intro (Nat.le_trans ok.1 h.size) ok.2
        rw [ite_eq_left fits]
        have kept := h.set d (read h (addImm (v.get a) off) ok.2)
        exact ⟨_,rfl,⟨kept.size,kept.regs,kept.outside,kept.memory,kept.bytes⟩⟩
      · contradiction
    · contradiction

def wordLoad (d a : Reg) (off : Int) :
    Cert (Flow.load d 4 (fun v => addImm (v.get a) off) id) :=
  readAt d 4 a off id Store.cell (by
    intro base s v h p ok
    rw [id_eq]
    exact h.memory p ok)

def load (d : Reg) (n : Nat) (a : Reg) (off : Int) (ext : Nat → Nat) :
    Cert (Flow.load d n (fun v => addImm (v.get a) off) ext) :=
  readAt d n a off ext (fun _ _ => .unknown) (fun _ _ _ => True.intro)

def store (n : Nat) (a src : Reg) (off : Int) :
    Cert (Flow.store n (fun v => addImm (v.get a) off) (fun v => v.get src)) where
  effect := Effect.store
  check s := match s.reg a with
    | .known x =>
      let p := addImm x off
      if p+n ≤ s.size ∧ p+n ≤ modulus then some (s.write p n (s.reg src),false) else none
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
        exact ⟨_,rfl,h.write _ _ _ ok _⟩
      · contradiction
    · contradiction

def measureAt (a b : Reg) (rank : Nat → Nat → Nat) (s : Store) :=
  match s.operand a, s.operand b with
  | .known x, .known y => some (rank x y)
  | _, _ => none

theorem measure_ok {base s v} (h : Matches base s v) (a b : Reg)
    (rank : Nat → Nat → Nat) (n : Nat) (eq : measureAt a b rank s = some n) :
    rank (v.get a) (v.get b) = n := by
  unfold measureAt at eq
  split at eq
  next x y ax by' =>
    cases eq
    have ha := h.operand a
    have hb := h.operand b
    rw [ax] at ha
    rw [by'] at hb
    simp [Word.rep] at ha hb
    rw [ha,hb]
  · contradiction

def checkLoop (a b : Reg) (rank : Nat → Nat → Nat) (body : Cert f) (s : Store) :
    Option (Store × Bool) :=
  match body.check s with
  | some (t,false) => some (t,false)
  | some (t,true) =>
    if _ : (measureAt a b rank t).getD 0 < (measureAt a b rank s).getD 0 ∧
        (measureAt a b rank t).isSome ∧ (measureAt a b rank s).isSome then
      checkLoop a b rank body t
    else none
  | none => none
termination_by (measureAt a b rank s).getD 0
decreasing_by exact (by assumption : _ ∧ _ ∧ _).1

def loop (a b : Reg) (rank : Nat → Nat → Nat) (body : Cert f) :
    Cert (Flow.loop (fun v => rank (v.get a) (v.get b)) f) where
  effect := Effect.loop body.effect
  check := checkLoop a b rank body
  safe := by
    intro base s v t flag h e
    induction s using (measure (fun u => (measureAt a b rank u).getD 0)).wf.induction generalizing v with
    | h s ih =>
      rw [checkLoop] at e
      split at e
      next u run =>
        cases e
        obtain ⟨w,step,hw⟩ := body.safe h run
        exact ⟨w,by rw [Flow.loop,step]; rfl,hw⟩
      next u run =>
        split at e
        next ok =>
          obtain ⟨w,step,hw⟩ := body.safe h run
          have lt : rank (w.get a) (w.get b) < rank (v.get a) (v.get b) := by
            have known (x : Option Nat) (hx : x.isSome) : x = some (x.getD 0) := by
              cases x
              · contradiction
              · rfl
            rw [measure_ok hw a b rank _ (known _ ok.2.1),
                measure_ok h a b rank _ (known _ ok.2.2)]
            exact ok.1
          rw [Flow.loop,step]
          simp only [dite_eq_left lt]
          exact ih u ok.1 hw e
        · contradiction
      · contradiction

def preserved : List Reg := [2,3,4,8,9,18,19,20,21,22,23,24,25,26,27]

def accepts (c : Cert f) (l : Layout) : Bool :=
  match c.check l.initial with
  | some (t,false) => preserved.all fun i =>
      decide (t.reg i = l.initial.reg i ∧ t.reg i ≠ .unknown)
  | _ => false

theorem returns (c : Cert f) {l : Layout} (ok : c.accepts l = true)
    (v : Values) (entry : l.Entry v) :
    ∃ w, f v = some (w,false) ∧ frame (w.atPC 0) = frame (v.atPC 0) := by
  unfold accepts at ok
  split at ok
  next t run =>
    obtain ⟨w,hw,post⟩ := c.safe entry run
    refine ⟨w,hw,?_⟩
    unfold frame
    apply List.map_congr_left
    intro r hr
    change w.get r = v.get r
    obtain ⟨same,known⟩ := of_decide_eq_true (List.all_eq_true.mp ok r hr)
    have a := post.regs r
    have b := entry.regs r
    rw [← same] at b
    cases he : t.reg r <;> rw [he] at a b
    · exact Eq.trans a (Eq.symm b)
    · exact Eq.trans a (Eq.symm b)
    · contradiction
  · contradiction

def result (c : Cert f) {l : Layout} (ok : c.accepts l = true)
    (v : Values) (entry : l.Entry v) : Values :=
  ((f v).get (by obtain ⟨_,hw,_⟩ := c.returns ok v entry; rw [hw]; rfl)).1

/-- Read a proved constant from the abstract post-state. This lets a client
    establish a return value without reducing a concrete RAM or execution. -/
def postReg (c : Cert f) (l : Layout) (r : Reg) : Word :=
  match c.check l.initial with
  | some (s,false) => s.reg r
  | _ => .unknown

theorem result_known (c : Cert f) {l : Layout} (ok : c.accepts l = true)
    (v : Values) (entry : l.Entry v) (r : Reg) {n : Nat}
    (known : c.postReg l r = .known n) : (c.result ok v entry).get r = n := by
  unfold postReg at known
  split at known
  next t run =>
    obtain ⟨w,hw,post⟩ := c.safe entry run
    rw [show c.result ok v entry = w by simp [result,hw]]
    have fact := post.regs r
    rw [known] at fact
    exact fact
  · contradiction

/-- A conservative footprint. Only use it with a proof of acceptance. -/
def writes (c : Cert f) (l : Layout) : List (Nat × Nat) :=
  match c.check l.initial with
  | some (t,false) => t.writes
  | _ => []

theorem result_frame (c : Cert f) {l : Layout} (ok : c.accepts l = true)
    (v : Values) (entry : l.Entry v) (i : Nat) (sep : Outside (c.writes l) i) :
    (c.result ok v entry).ram[i]? = v.ram[i]? := by
  have accept := ok
  unfold accepts at accept
  split at accept
  next t run =>
    obtain ⟨w,hw,post⟩ := c.safe entry run
    rw [show c.result ok v entry = w by simp [result,hw]]
    exact post.outside i (by simpa [writes,run] using sep)
  · contradiction

theorem total {tick : Action} {p : Nat} (c : Cert f) (cert : Sound tick p 0 0 f)
    {l : Layout} (ok : c.accepts l = true) (v : Values) (entry : l.Entry v) :
    Total tick (v.atPC p) ((c.result ok v entry).get 10)
      (c.result ok v entry).ram (c.result ok v entry).log := by
  obtain ⟨w,hw,fr⟩ := c.returns ok v entry
  rw [show c.result ok v entry = w by simp [result,hw]]
  exact cert.total hw fr

end Cert
end Layout
end RV2Lean.Flow
