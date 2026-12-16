import RV2Lean.Rules

/-! Structured partial functions on values, without a PC, decoder or driver.
A successful result has a finite execution witness. A failed guard is never
a value. In particular it says nothing about divergence of the machine. -/
open Machine.RiscV
namespace RV2Lean.Flow

structure Values where
  regs : Reg → Nat
  ram : List Byte
  log : List Event

def Values.get (v : Values) (r : Reg) := if r = 0 then 0 else mask (v.regs r)
def Values.set (v : Values) (r : Reg) (x : Nat) : Values :=
  if r = 0 then v else {v with regs := fun i => if i = r then mask x else v.regs i}

def Values.atPC (v : Values) (pc : Nat) : State := ⟨pc, v.regs, v.ram, v.log, false, none⟩

/-- The flag distinguishes a back edge from the exit of the surrounding loop. -/
abbrev Fn := Values → Option (Values × Bool)
def leave : Fn := fun v => some (v,false)
def again : Fn := fun v => some (v,true)
def assign (r : Reg) (rhs : Values → Nat) : Fn := fun v => leave (v.set r (rhs v))
def guardTarget (addr : Values → Nat) (target : Nat) : Fn :=
  fun v => if addr v = target then leave v else none

def load (r : Reg) (width : Nat) (addr : Values → Nat) (extend : Nat → Nat) : Fn :=
  fun v =>
    let p := addr v
    if p + width ≤ v.ram.length ∧ p + width ≤ modulus then
      let w := v.set r (extend (Stride.fetch v.ram p width))
      leave {w with log := v.log ++ [.load p width]}
    else none

def store (width : Nat) (addr rhs : Values → Nat) : Fn :=
  fun v =>
    let p := addr v
    if p + width ≤ v.ram.length ∧ p + width ≤ modulus then
      leave {v with ram := Stride.put v.ram p width (rhs v),
                    log := v.log ++ [.store p width (rhs v)]}
    else none

def seq (f g : Fn) : Fn := fun v => do
  let (w,b) ← f v
  if b then none else g w

def fork (test : Values → Prop) [∀ v, Decidable (test v)] (yes no : Fn) : Fn :=
  fun v => if test v then yes v else no v

/-- Each iteration must decrease the inferred variant or exit.
    No arbitrary execution budget is supplied by the client. -/
def loop (rank : Values → Nat) (body : Fn) (v : Values) : Option (Values × Bool) :=
  match body v with
  | none => none
  | some (w,false) => leave w
  | some (w,true) => if _ : rank w < rank v then loop rank body w else none
termination_by rank v

/-- Prove membership in a loop's domain from a conventional invariant.
    P may include arbitrary relations on the initial and current memories. -/
theorem invariant {body : Fn} {rank : Values → Nat} (I P : Values → Prop)
    (step : ∀ (v : Values), I v → ∃ w b, body v = some (w,b) ∧
      (if b then I w ∧ rank w < rank v else P w))
    (v : Values) (init : I v) : ∃ w, loop rank body v = some (w,false) ∧ P w := by
  induction v using (measure rank).wf.induction with
  | h v ih =>
    obtain ⟨w,b,run,post⟩ := step v init
    rw [loop, run]
    cases b
    · exact ⟨w,rfl,post⟩
    · change I w ∧ rank w < rank v at post
      simp only [dite_eq_left post.2]
      exact ih w post.2 post.1

/-- A certificate is local to a fragment. Callers can reuse it with a
    continuation, including from inside another certified loop. -/
def Sound (tick : Action) (pc exit back : Nat) (f : Fn) :=
  ∀ v w b, f v = some (w,b) →
    ∃ n, Segment tick n (v.atPC pc) (w.atPC (if b then back else exit))

theorem atC {pc base : Nat} {v : Values} {z : Option State} {plan : C.Plan}
    (guard : base ≤ pc ∧ pc < modulus ∧ pc % 2 = 0)
    (h : (C.lookup plan (pc - base)).bind (fun a => a (v.atPC pc)) = z) :
    C.dispatch base plan (v.atPC pc) = z := by
  unfold C.dispatch
  rw [show (v.atPC pc).pc = pc from rfl, ite_eq_left guard]
  exact h

theorem atI {pc base : Nat} {v : Values} {z : Option State} {plan : Plan}
    (guard : index base pc = some ((pc-base)/4))
    (h : (plan[(pc-base)/4]?).bind (fun a => a (v.atPC pc)) = z) :
    dispatch base plan (v.atPC pc) = z := by
  unfold dispatch
  rw [show (v.atPC pc).pc = pc from rfl, guard]
  exact h

namespace Sound
variable {tick : Action} {p q r t back : Nat} {f g : Fn}

theorem leave : Sound tick p p back Flow.leave := by
  intro v w b h
  cases h
  exact ⟨0,fun n => by rw [Nat.zero_add]; rfl⟩

theorem again : Sound tick back p back Flow.again := by
  intro v w b h
  cases h
  exact ⟨0,fun n => by rw [Nat.zero_add]; rfl⟩

theorem seq (a : Sound tick p r r f) (c : Sound tick r q back g) :
    Sound tick p q back (Flow.seq f g) := by
  intro v w b h
  unfold Flow.seq at h
  cases h₁ : f v with
  | none => simp [h₁] at h
  | some x =>
    rcases x with ⟨u,_|_⟩
    · rw [h₁] at h
      obtain ⟨i,hi⟩ := a _ _ _ h₁
      obtain ⟨j,hj⟩ := c u w b h
      exact ⟨i+j,hi.append hj⟩
    · simp [h₁] at h

private theorem one (v w : Values) (hp : p ≠ 0)
    (h : tick (v.atPC p) = some (w.atPC q)) :
    Segment tick 1 (v.atPC p) (w.atPC q) := by
  intro n
  rw [Nat.add_comm, drive, h]
  simp [Values.atPC, hp]

theorem fork {test : Values → Prop} [∀ v, Decidable (test v)] (hp : p ≠ 0)
    (step : ∀ (v : Values), tick (v.atPC p) = some (if test v then v.atPC r else v.atPC t))
    (yes : Sound tick r q back f) (no : Sound tick t q back g) :
    Sound tick p q back (Flow.fork test f g) := by
  intro v w b h
  unfold Flow.fork at h
  specialize step v
  split at h
  next ht =>
    rw [ite_eq_left ht] at step
    obtain ⟨n,s⟩ := yes _ _ _ h
    exact ⟨1+n,(one v v hp step).append s⟩
  next ht =>
    rw [ite_eq_right ht] at step
    obtain ⟨n,s⟩ := no _ _ _ h
    exact ⟨1+n,(one v v hp step).append s⟩

theorem iter {rank : Values → Nat} (cert : Sound tick p q p f) :
    Sound tick p q back (loop rank f) := by
  intro v w b
  induction v using (measure rank).wf.induction with
  | h v ih =>
    intro h
    rw [loop] at h
    cases hb : f v with
    | none => simp [hb] at h
    | some x =>
      obtain ⟨u,c⟩ := x
      obtain ⟨i,s⟩ := cert _ _ _ hb
      rw [hb] at h
      cases c
      · cases h
        exact ⟨i,s⟩
      · simp only at h
        split at h
        next lt =>
          obtain ⟨j,s'⟩ := ih u lt h
          exact ⟨i+j,s.append s'⟩
        · contradiction

theorem assign {d : Reg} {rhs : Values → Nat} (hp : p ≠ 0)
    (step : ∀ (v : Values), tick (v.atPC p) = some ((v.set d (rhs v)).atPC q)) :
    Sound tick p q q (Flow.assign d rhs) := by
  intro v w b h
  cases h
  exact ⟨1,one _ _ hp (step v)⟩

theorem target {a : Values → Nat} (hp : p ≠ 0)
    (step : ∀ (v : Values), a v = q → tick (v.atPC p) = some (v.atPC q)) :
    Sound tick p q q (guardTarget a q) := by
  intro v w b h
  unfold guardTarget at h
  split at h
  next hq =>
    cases h
    exact ⟨1,one _ _ hp (step v hq)⟩
  · contradiction

theorem load {d : Reg} {n : Nat} {a : Values → Nat} {ext : Nat → Nat} (hp : p ≠ 0)
    (step : ∀ v x, loadLE (v.atPC p) (a v) n = some x →
      tick (v.atPC p) = some (({v.set d (ext x) with log := v.log ++ [.load (a v) n]} : Values).atPC q)) :
    Sound tick p q q (Flow.load d n a ext) := by
  intro v w b h
  unfold Flow.load at h
  dsimp only at h
  split at h
  next ok =>
    cases h
    exact ⟨1,one _ _ hp (step v _ (Stride.fetch_ok _ _ _ _ rfl ok))⟩
  · contradiction

theorem store {n : Nat} {a x : Values → Nat} (hp : p ≠ 0)
    (step : ∀ v m, storeLE (next (v.atPC p)) (a v) n (x v) =
      some {next (v.atPC p) with memory := m} →
      tick (v.atPC p) = some (({v with ram := m, log := v.log ++ [.store (a v) n (x v)]} : Values).atPC q)) :
    Sound tick p q q (Flow.store n a x) := by
  intro v w b h
  unfold Flow.store at h
  dsimp only at h
  split at h
  next ok =>
    cases h
    exact ⟨1,one _ _ hp (step v _ (Stride.put_ok _ _ _ _ _ rfl ok))⟩
  · contradiction

/-- Factor the load/store event and PC proof out of every instruction.
    Generated leaves only prove that the checked dispatch has this action. -/
theorem loadNext {d : Reg} {n : Nat} {a : Values → Nat} {ext : Nat → Nat}
    (hp : p ≠ 0) (nextPC : mask (p+4) = q)
    (step : ∀ v : Values, tick (v.atPC p) = loadResult (v.atPC p) (a v) n
      (fun z => next (write (v.atPC p) d (ext z)))) :
    Sound tick p q q (Flow.load d n a ext) := by
  apply load hp
  intro v x h
  rw [step,loadResult,h]
  cases keep : decide (d = 0) <;> simp at keep <;>
    simp [write,Values.set,Values.atPC,next,keep,nextPC]

theorem storeNext {n : Nat} {a x : Values → Nat}
    (hp : p ≠ 0) (nextPC : mask (p+4) = q)
    (step : ∀ v : Values, tick (v.atPC p) = storeResult (v.atPC p) (a v) n (x v)) :
    Sound tick p q q (Flow.store n a x) := by
  apply store hp
  intro v m h
  rw [step,storeResult,h]
  simp [Values.atPC,next,nextPC]

theorem branchNext {test : Values → Prop} [∀ v, Decidable (test v)] {off : Int}
    (hp : p ≠ 0) (fall : mask (p+4) = t) (dest : unsigned ((p : Int) + off) = r)
    (aligned : r % 4 = 0)
    (step : ∀ v : Values, tick (v.atPC p) =
      some (if test v then branchOrTrap (v.atPC p) off else next (v.atPC p)))
    (yes : Sound tick r q back f) (no : Sound tick t q back g) :
    Sound tick p q back (Flow.fork test f g) := by
  apply fork hp _ yes no
  intro v
  rw [step]
  simp [branchOrTrap,Values.atPC,next,fall,dest,aligned]

theorem returns (cert : Sound tick p 0 0 f) {v w : Values} (h : f v = some (w,false)) :
    ∃ n, drive tick 0 n (v.atPC p) = .returned (w.atPC 0) := by
  obtain ⟨n,seg⟩ := cert _ _ _ h
  exact ⟨n+0,by rw [seg 0]; rfl⟩

theorem total (cert : Sound tick p 0 0 f) {v w : Values} (h : f v = some (w,false))
    (pres : frame (w.atPC 0) = frame (v.atPC p)) :
    Total tick (v.atPC p) (w.get 10) w.ram w.log := by
  obtain ⟨n,done⟩ := cert.returns h
  exact ⟨n,by rw [done, ← pres]; rfl⟩

end Sound
end RV2Lean.Flow
