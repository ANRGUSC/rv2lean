import EmonRestartCPU

/-!
Symbolic execution on an arbitrary board. A run is computed on a register
file from a finite list of load facts. The soundness theorem transfers it to
every board on which those loads hold, whatever its other memory, previous
writes and registers. Stores and unlisted loads are rejected, so a run can
neither change memory nor use a value without a fact for it.
-/
namespace EmonOracle
open RV2Lean Machine.RiscV EmonRestartCPU
set_option maxHeartbeats 2000000

/-- Address, width and value. -/
abbrev Facts := List (Nat × Nat × Nat)

def Holds (b : C3.Board) (mem : Facts) : Prop :=
  ∀ p n v, (p,n,v) ∈ mem → C3.load b p n = some v

def find : Facts → Nat → Nat → Option Nat
  | [], _, _ => none
  | (p,n,v)::rest, a, k => if p = a ∧ n = k then some v else find rest a k

theorem find_sound {mem p n v} (h : find mem p n = some v) : (p,n,v) ∈ mem := by
  induction mem with
  | nil => simp [find] at h
  | cons x xs ih =>
    obtain ⟨a,k,w⟩ := x
    simp only [find] at h
    split at h
    · rename_i eq
      obtain ⟨rfl,rfl⟩ := eq
      obtain rfl := Option.some.inj h
      simp
    · exact List.mem_cons_of_mem _ (ih h)

structure Agree (t s : State) : Prop where
  pc : t.pc = s.pc
  halted : t.halted = s.halted
  trap : t.trap = s.trap
  regs : ∀ r, read t r = read s r

theorem Agree.write {t s : State} (h : Agree t s) (d : Reg) (v pc : Nat) :
    Agree {write t d v with pc := pc} {write s d v with pc := pc} := by
  refine ⟨rfl,?_,?_,fun r => ?_⟩
  · simp only [Machine.RiscV.write]; split <;> exact h.halted
  · simp only [Machine.RiscV.write]; split <;> exact h.trap
  · have eq := h.regs r
    by_cases r0 : r = 0
    · simp [Machine.RiscV.read,r0]
    · by_cases d0 : d = 0
      · simpa [Machine.RiscV.read,Machine.RiscV.write,r0,d0] using eq
      · by_cases rd : r = d
        · simp [Machine.RiscV.read,Machine.RiscV.write,d0,rd]
        · simpa [Machine.RiscV.read,Machine.RiscV.write,r0,d0,rd] using eq

theorem Agree.jump {t s : State} (h : Agree t s) (pc : Nat) :
    Agree {t with pc := pc} {s with pc := pc} := ⟨rfl,h.halted,h.trap,h.regs⟩

/-- The value written by each supported register instruction. -/
def value (s : State) : Instr → Option (Reg × Nat)
  | .lui d i => some (d,i*4096)
  | .auipc d i => some (d,s.pc+i*4096)
  | .addi d a i => some (d,unsigned (signed32 (read s a)+i))
  | .xori d a i => some (d,read s a ^^^ unsigned i)
  | .andi d a i => some (d,read s a &&& unsigned i)
  | .add d a x => some (d,read s a+read s x)
  | .sub d a x => some (d,read s a+modulus-read s x)
  | .and d a x => some (d,read s a &&& read s x)
  | _ => none


def eval (mem : Facts) (w : Nat) (i : Instr) (s : State) : Option State :=
  let fall := mask (s.pc+w)
  let move (d : Reg) (v pc : Nat) : State := {write s d v with pc := pc}
  let goto (p : Bool) (k : Int) : State :=
    {s with pc := if p then unsigned (Int.ofNat s.pc + k) else fall}
  let jump (d : Reg) (t : Nat) := if t%2 = 0 then some (move d (s.pc+w) t) else none
  match value s i with
  | some (d,v) => some (move d v fall)
  | none => match i with
    | .jal d k => jump d (unsigned (Int.ofNat s.pc + k))
    | .jalr d a k => jump d (addr s a k &&& 0xfffffffe)
    | .beq a x k => some (goto (read s a = read s x) k)
    | .bne a x k => some (goto (read s a ≠ read s x) k)
    | .bltu a x k => some (goto (read s a < read s x) k)
    | .bgeu a x k => some (goto (read s a ≥ read s x) k)
    | .lbu d a k => (find mem (addr s a k) 1).map (move d · fall)
    | .lw d a k => (find mem (addr s a k) 4).map (move d · fall)
    | _ => none

private theorem writePC (s : State) (d : Reg) (v : Nat) : (write s d v).pc = s.pc := by
  unfold Machine.RiscV.write; split <;> rfl

private theorem writeTrap (s : State) (d : Reg) (v : Nat) : (write s d v).trap = s.trap := by
  unfold Machine.RiscV.write; split <;> rfl

private theorem ofExec {t : State} {w : Nat} {i : Instr} {d : Reg} {v : Nat}
    (clean : t.trap = none) (run : exec i t = some (next (write t d v)))
    (alu : C.execute w i t = C.data w t (exec i t)) :
    C.execute w i t = some {write t d v with pc := mask (t.pc+w)} := by
  rw [alu,run]
  by_cases four : w = 4
  · subst four; simp [C.data,Machine.RiscV.next,writePC]
  · simp [C.data,four,Machine.RiscV.next,writeTrap,clean]

private theorem alu {t s : State} {w : Nat} {i : Instr} {d : Reg} {v : Nat}
    (h : Agree t s) (clean : t.trap = none) (val : value s i = some (d,v)) :
    C.execute w i t = some {write t d v with pc := mask (t.pc+w)} := by
  have pc := h.pc
  have r := h.regs
  cases i <;> simp only [value,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at val <;>
    obtain ⟨rfl,rfl⟩ := val <;>
    exact ofExec clean (by simp only [exec,pc,r]) rfl

private theorem target {t s : State} (h : Agree t s) (a : Reg) (k : Int) :
    addr t a k = addr s a k := by simp only [addr,h.regs]

structure Step (b c : C3.Board) (s : State) : Prop where
  agree : Agree c.cpu s
  regions : c.regions = b.regions
  writes : c.writes = b.writes

private theorem loaded {b : C3.Board} {s : State} {mem : Facts} {w n : Nat}
    {d a : Reg} {k : Int} {v : Nat}
    (h : Agree b.cpu s) (known : Holds b mem) (hit : find mem (addr s a k) n = some v) :
    ∃ c, C3.readMem b w d a k n id = some c ∧
      Step b c {write s d v with pc := mask (s.pc+w)} := by
  have load := known _ _ _ (find_sound hit)
  rw [← target h] at load
  have g := h.write d v (mask (s.pc+w))
  refine ⟨_,(by simp only [C3.readMem,load]; rfl),?_⟩
  refine ⟨⟨?_,g.halted,g.trap,g.regs⟩,rfl,rfl⟩
  change mask ((write b.cpu d v).pc + w) = _
  rw [writePC,h.pc]

theorem eval_sound {b : C3.Board} {s t : State} {mem : Facts} {w : Nat} {i : Instr}
    (h : Agree b.cpu s) (clean : b.cpu.trap = none) (known : Holds b mem)
    (run : eval mem w i s = some t) :
    ∃ c, C3.execute b w i = some c ∧ Step b c t := by
  have pc := h.pc
  have r := h.regs
  cases val : value s i with
  | some p =>
    obtain ⟨d,v⟩ := p
    simp only [eval,val,Option.some.injEq] at run
    subst run
    have go := alu (w:=w) h clean val
    refine ⟨{b with cpu := {write b.cpu d v with pc := mask (b.cpu.pc+w)}},?_,?_,rfl,rfl⟩
    · cases i <;> simp only [value,reduceCtorEq] at val <;>
        simp only [C3.execute,go,Option.map_some]
    · rw [pc]; exact h.write d v _
  | none =>
    have jumped (d : Reg) (q : Nat) (even : q%2 = 0) :
        Agree {write b.cpu d (b.cpu.pc+w) with pc := q} {write s d (s.pc+w) with pc := q} := by
      rw [pc]; exact h.write d _ q
    cases i <;> simp only [value,reduceCtorEq] at val <;>
      simp only [eval,value,reduceCtorEq] at run
    case jal d k =>
      split at run
      · rename_i even
        obtain rfl := Option.some.inj run
        refine ⟨{b with cpu := {write b.cpu d (b.cpu.pc+w) with pc := unsigned (Int.ofNat s.pc + k)}},
          ?_,jumped d _ even,rfl,rfl⟩
        simp only [C3.execute,C.execute,C.jumpTo,pc,even,ite_true,Option.map_some]
      · contradiction
    case jalr d a k =>
      split at run
      · rename_i even
        obtain rfl := Option.some.inj run
        refine ⟨{b with cpu := {write b.cpu d (b.cpu.pc+w) with pc := addr s a k &&& 0xfffffffe}},
          ?_,jumped d _ even,rfl,rfl⟩
        simp only [C3.execute,C.execute,C.jumpTo,target h,even,ite_true,Option.map_some]
      · contradiction
    case lw d a k =>
      cases hit : find mem (addr s a k) 4 with
      | none => simp [hit] at run
      | some v =>
        simp only [hit,Option.map_some,Option.some.injEq] at run
        subst run
        exact loaded h known hit
    case lbu d a k =>
      cases hit : find mem (addr s a k) 1 with
      | none => simp [hit] at run
      | some v =>
        simp only [hit,Option.map_some,Option.some.injEq] at run
        subst run
        exact loaded h known hit
    all_goals
      obtain rfl := Option.some.inj run
      refine ⟨_,(by simp only [C3.execute,C.execute,C.choose,Option.map_some]; rfl),?_⟩
      refine ⟨?_,rfl,rfl⟩
      simp only [r,C.fall,branch,pc,decide_eq_true_eq]
      split <;> exact h.jump _

/-- One step in the unique window containing the program counter. -/
def step (code : List C.Image) (mem : Facts) (s : State) : Option State :=
  match C3Segments.atPC code s.pc with
  | none => none
  | some im =>
    if (!s.halted && s.trap.isNone) && (im.base ≤ s.pc && s.pc < modulus && s.pc%2 == 0) then
      match C3.fetch im.text (s.pc-im.base) with
      | none => none
      | some (w,i) => eval mem w i s
    else none

def steps (code : List C.Image) (mem : Facts) : Nat → State → Option State
  | 0, s => some s
  | n+1, s => match step code mem s with
    | none => none
    | some t => steps code mem n t

theorem atPC_mem {code : List C.Image} {pc : Nat} {im : C.Image}
    (h : C3Segments.atPC code pc = some im) : im ∈ code := by
  unfold C3Segments.atPC at h
  split at h
  · rename_i a eq
    obtain rfl := Option.some.inj h
    exact (List.mem_filter.mp (by rw [eq]; simp : a ∈ code.filter _)).1
  · contradiction

theorem step_sound {code : List C.Image} (bound : ∀ im ∈ code, Allowed im)
    {b : C3.Board} {s t : State} {mem : Facts}
    (h : Agree b.cpu s) (known : Holds b mem) (run : step code mem s = some t) :
    ∃ c, Path b c ∧ Step b c t := by
  unfold step at run
  split at run
  · contradiction
  · rename_i im found
    split at run
    · rename_i ok
      simp only [Bool.and_eq_true] at ok
      obtain ⟨ready,range⟩ := ok
      split at run
      · contradiction
      · rename_i w i fetched
        have clean : b.cpu.trap = none := by
          rw [h.trap]; have := ready.2; cases e : s.trap <;> simp_all
        have ready' : (!b.cpu.halted && b.cpu.trap.isNone) = true := by
          rw [h.halted,h.trap]; simpa using ready
        obtain ⟨c,e,post⟩ := eval_sound h clean known run
        refine ⟨c,.one (bound im (atPC_mem found)) ?_,post⟩
        rw [C3Segments.step_from_fetch im b w i ready' (by rw [h.pc]; simpa using range)
          (by rw [h.pc]; exact fetched)]
        exact e
    · contradiction

theorem Holds.same {b c : C3.Board} {mem : Facts} (h : Holds b mem)
    (r : c.regions = b.regions) (w : c.writes = b.writes) : Holds c mem := by
  intro p n v hv
  have := h p n v hv
  simp only [C3.load,C3.mapped,C3.byteAt,r,w] at this ⊢
  exact this

/-- A successful symbolic run is a fetched machine path on the actual board. -/
theorem steps_sound {code : List C.Image} (bound : ∀ im ∈ code, Allowed im)
    {n : Nat} {b : C3.Board} {s t : State} {mem : Facts}
    (h : Agree b.cpu s) (known : Holds b mem) (run : steps code mem n s = some t) :
    ∃ c, Path b c ∧ Step b c t := by
  induction n generalizing b s with
  | zero =>
    obtain rfl := Option.some.inj run
    exact ⟨b,.stop,h,rfl,rfl⟩
  | succ n ih =>
    unfold steps at run
    split at run
    · contradiction
    · rename_i mid first
      obtain ⟨c,p,x⟩ := step_sound bound h known first
      obtain ⟨d,q,y⟩ := ih x.agree (known.same x.regions x.writes) run
      exact ⟨d,.seq p q,y.agree,y.regions.trans x.regions,y.writes.trans x.writes⟩

#print axioms steps_sound
end EmonOracle
