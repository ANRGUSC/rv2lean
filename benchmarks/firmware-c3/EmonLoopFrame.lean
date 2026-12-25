import EmonReceiveFrame
import EmonOracle
import EmonRestartCall
import RV2Lean.Caller

/-!
Register and stack frames for the linked EM-D loop. The handler proofs state
the registers they use. Leaving the loop also needs the read cursor, the
pending count and the caller's registers, which those proofs do not mention.
Here an instruction window keeps a register because no instruction in it
names that register as a destination. Spills and reloads are proved for any
list of stack slots.
-/
namespace EmonLoopFrame
open RV2Lean Machine.RiscV EmonRestartCPU EmonReceive EmonStreamWindows
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option Elab.async false

/-- The instruction does not write register r. -/
def leaves (r : Reg) : Instr → Bool
  | .fence .. | .ecall | .ebreak => false
  | .lui d _ | .auipc d _ | .jal d _ | .jalr d _ _ | .lb d _ _ | .lh d _ _ | .lw d _ _
  | .lbu d _ _ | .lhu d _ _ | .addi d _ _ | .slti d _ _ | .sltiu d _ _ | .xori d _ _
  | .ori d _ _ | .andi d _ _ | .slli d _ _ | .srli d _ _ | .srai d _ _ | .add d _ _
  | .sub d _ _ | .sll d _ _ | .slt d _ _ | .sltu d _ _ | .xor d _ _ | .srl d _ _
  | .sra d _ _ | .or d _ _ | .and d _ _ | .mul d _ _ | .mulh d _ _ | .mulhsu d _ _
  | .mulhu d _ _ | .div d _ _ | .divu d _ _ | .rem d _ _ | .remu d _ _ => d ≠ r
  | _ => true

theorem other {s : State} {d r : Reg} {v : Nat} (h : d ≠ r) :
    read (write s d v) r = read s r := by
  unfold Machine.RiscV.read Machine.RiscV.write
  by_cases z : d = 0 <;> simp [z,Ne.symm h]

theorem execute_leaves {b v : C3.Board} {w : Nat} {i : Instr} {r : Reg} (h : leaves r i = true)
    (run : C3.execute b w i = some v) : read v.cpu r = read b.cpu r := by
  have mem {d a : Reg} {k : Int} {n : Nat} {f : Nat → Nat} (nd : d ≠ r)
      (e : C3.readMem b w d a k n f = some v) : read v.cpu r = read b.cpu r := by
    unfold C3.readMem at e
    cases l : C3.load b (addr b.cpu a k) n with
    | none => simp [l] at e
    | some x =>
      simp only [l,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at e
      subst e
      exact other nd
  have out {a x : Reg} {k : Int} {n : Nat} (e : C3.writeMem b w a x k n = some v) :
      read v.cpu r = read b.cpu r := by
    unfold C3.writeMem at e
    cases s : C3.store b (addr b.cpu a k) n (read b.cpu x) with
    | none => simp [s] at e
    | some t =>
      have cpu : t.cpu = b.cpu := by
        unfold C3.store at s
        split at s
        · obtain rfl := Option.some.inj s; rfl
        · simp only [Option.bind_eq_bind,guard] at s
          split at s
          · simp only [Option.pure_def,Option.bind_some,Option.some.injEq] at s
            subst s; rfl
          · simp [failure] at s
      simp only [s,Option.pure_def,Option.bind_eq_bind,Option.bind_some,Option.some.injEq] at e
      subst e
      change read t.cpu r = _
      rw [cpu]
  have cpu (e : (C.execute w i b.cpu).map (fun c => {b with cpu := c}) = some v)
      (ok : ∀ c, C.execute w i b.cpu = some c → read c r = read b.cpu r) :
      read v.cpu r = read b.cpu r := by
    cases x : C.execute w i b.cpu with
    | none => simp [x] at e
    | some c =>
      simp only [x,Option.map_some,Option.some.injEq] at e
      subst e
      exact ok c x
  have alu {d : Reg} {x : Nat} (nd : d ≠ r) (c : State)
      (e : C.data w b.cpu (some (next (write b.cpu d x))) = some c) : read c r = read b.cpu r := by
    unfold C.data at e
    split at e
    · obtain rfl := Option.some.inj e; exact other nd
    · simp only [Option.map_some,Option.some.injEq] at e
      subst e
      split <;> exact other nd
  have hop {d : Reg} {t : Nat} (nd : d ≠ r) (c : State)
      (e : C.jumpTo b.cpu w d t = some c) : read c r = read b.cpu r := by
    obtain rfl := Option.some.inj e
    split
    · exact other nd
    · rfl
  have pick {p : Prop} [Decidable p] {k : Int} (c : State)
      (e : C.choose b.cpu w k p = some c) : read c r = read b.cpu r := by
    obtain rfl := Option.some.inj e
    split <;> rfl
  cases i <;> simp only [leaves,decide_eq_true_eq,Bool.false_eq_true] at h
  case lb => exact mem h run
  case lh => exact mem h run
  case lw => exact mem h run
  case lbu => exact mem h run
  case lhu => exact mem h run
  case sb => exact out run
  case sh => exact out run
  case sw => exact out run
  case jal => exact cpu run fun c e => hop h c e
  case jalr => exact cpu run fun c e => hop h c e
  case div =>
    refine cpu run fun c e => ?_
    change C.data w b.cpu (if _ then some _ else some _) = _ at e
    split at e <;> exact alu h c e
  case rem =>
    refine cpu run fun c e => ?_
    change C.data w b.cpu (if _ then some _ else some _) = _ at e
    split at e <;> exact alu h c e
  all_goals first
    | exact cpu run fun c e => pick c e
    | exact cpu run fun c e => alu h c e

theorem step_leaves {code : C.Image} {r : Reg} (all : every (leaves r) code = true)
    {b v : C3.Board} (h : C3.step code b .run = some v) : read v.cpu r = read b.cpu r := by
  obtain ⟨w,i,f,e⟩ := stepped h
  exact execute_leaves (fetched all f) e

theorem run_leaves {code : C.Image} {r : Reg} (all : every (leaves r) code = true) (n : Nat)
    {b v : C3.Board} (h : C3.run code b (List.replicate n .run) = some v) :
    read v.cpu r = read b.cpu r := by
  induction n generalizing b with
  | zero => obtain rfl := Option.some.inj h; rfl
  | succ n ih =>
    simp only [C3.run,List.replicate_succ,List.foldlM_cons,Option.bind_eq_bind] at h
    cases s : C3.step code b .run with
    | none => simp [s] at h
    | some m => exact (ih (by simpa [C3.run,s] using h)).trans (step_leaves all s)

/-- Registers no handler window writes. The saved read cursor x18 is not one
of them: the handler reloads it from its own frame. -/
def Untouched (r : Reg) := r ∈ ([19,20,21,22,23,24,25,26,27] : List Reg)

theorem allowed_leaves {im : C.Image} (h : Allowed im) :
    ∀ r, Untouched r → every (leaves r) im = true := by
  unfold Untouched
  cases h <;> decide +kernel

theorem path_leaves {b c : C3.Board} {r : Reg} (h : Path b c) (u : Untouched r) :
    read c.cpu r = read b.cpu r := by
  induction h with
  | stop => rfl
  | one allow run => exact step_leaves (allowed_leaves allow _ u) run
  | seq _ _ f g => exact g.trans f

/-- The handler windows and the bound remainder of the loop. -/
inductive Linked : C.Image → Prop where
  | handler {im} : Allowed im → Linked im
  | stored : Linked afterStore
  | epilogue : Linked handlerReturn
  | after : Linked afterHandler
  | version : Linked versionLine
  | next : Linked advance
  | count : Linked receive
  | enter : Linked loopPrologue
  | body : Linked loopEntry

/-- Fetched machine steps through those windows. There is no other transition. -/
inductive Trace : C3.Board → C3.Board → Prop where
  | stop {b} : Trace b b
  | one {b c code} : Linked code → C3.step code b .run = some c → Trace b c
  | seq {a b c} : Trace a b → Trace b c → Trace a c

theorem ofPath {b c : C3.Board} (h : Path b c) : Trace b c := by
  induction h with
  | stop => exact .stop
  | one a s => exact .one (.handler a) s
  | seq _ _ f g => exact .seq f g

theorem go {b c : C3.Board} {pc : Nat} (pt : Point b pc)
    {im : C.Image} (allow : Linked im) (w : Nat) (i : Instr)
    (range : (im.base ≤ pc && pc < modulus && pc%2 == 0) = true)
    (ins : C3.fetch im.text (pc-im.base) = some (w,i))
    (effect : C3.execute b w i = some c) : Trace b c := by
  apply Trace.one allow
  rw [C3Segments.step_from_fetch im b w i pt.ready (by rw [pt.site]; exact range)
    (by rw [pt.site]; exact ins)]
  exact effect

/-- The symbolic runs of EmonOracle, over all windows of the loop. -/
theorem steps_sound {code : List C.Image} (bound : ∀ im ∈ code, Linked im)
    {n : Nat} {b : C3.Board} {s t : State} {mem : EmonOracle.Facts}
    (h : EmonOracle.Agree b.cpu s) (known : EmonOracle.Holds b mem)
    (run : EmonOracle.steps code mem n s = some t) :
    ∃ c, Trace b c ∧ EmonOracle.Step b c t := by
  induction n generalizing b s with
  | zero =>
    obtain rfl := Option.some.inj run
    exact ⟨b,.stop,h,rfl,rfl⟩
  | succ n ih =>
    unfold EmonOracle.steps at run
    split at run
    · contradiction
    · rename_i mid first
      unfold EmonOracle.step at first
      split at first
      · contradiction
      · rename_i im found
        split at first
        · rename_i ok
          simp only [Bool.and_eq_true] at ok
          obtain ⟨ready,range⟩ := ok
          split at first
          · contradiction
          · rename_i w i got
            have clean : b.cpu.trap = none := by
              rw [h.trap]; have := ready.2; cases e : s.trap <;> simp_all
            have ready' : (!b.cpu.halted && b.cpu.trap.isNone) = true := by
              rw [h.halted,h.trap]; simpa using ready
            obtain ⟨c,e,x⟩ := EmonOracle.eval_sound h clean known first
            obtain ⟨d,q,y⟩ := ih x.agree (known.same x.regions x.writes) run
            refine ⟨d,.seq (.one (bound im (EmonOracle.atPC_mem found)) ?_) q,y.agree,
              y.regions.trans x.regions,y.writes.trans x.writes⟩
            rw [C3Segments.step_from_fetch im b w i ready' (by rw [h.pc]; simpa using range)
              (by rw [h.pc]; exact got)]
            exact e
        · contradiction

theorem small (b : C3.Board) (r : Reg) : read b.cpu r < modulus := by
  unfold Machine.RiscV.read; split
  · decide
  · exact Nat.mod_lt _ (by decide)

theorem regKeep {b : C3.Board} {d r : Reg} {v pc : Nat} (h : d ≠ r) :
    read (reg b d v pc).cpu r = read b.cpu r := other h

theorem getKeep {b : C3.Board} {d r : Reg} {v p n pc : Nat} (h : d ≠ r) :
    read (get b d v p n pc).cpu r = read b.cpu r := other h

theorem getLive {b : C3.Board} {d : Reg} {v p n pc : Nat} (h : live b) :
    live (get b d v p n pc) := by
  unfold live EmonRestartCPU.get Machine.RiscV.write at *
  by_cases z : d = 0 <;> simpa [z] using h

/-- A slot address from any aligned stack pointer in the low half. -/
theorem slot {b : C3.Board} {p k : Nat} (h : read b.cpu 2 = p) (low : p+k < 2147483648) :
    addr b.cpu 2 k = p+k :=
  EmonTimer.shiftAddr h (by omega) (by omega) (by omega)

/-- A return through a halfword-aligned link. -/
theorem jumpBack {b : C3.Board} {ra : Nat} (link : read b.cpu 1 = ra) (low : ra < 2147483648)
    (even : ra%2 = 0) : C3.execute b 2 (.jalr 0 1 0) = some (atPC b ra) := by
  have clear : ra &&& 0xfffffffe = ra := clear_low (by change ra < 4294967296; omega) even
  simp only [C3.execute,C.execute,C.jumpTo,addrZero link low,clear,even,ite_true,Option.map_some]
  rfl

abbrev Slots := List (Reg × Nat)

/-- The window reloads these registers from successive compressed loads. -/
def reloads (im : C.Image) (pc : Nat) : Slots → Bool
  | [] => true
  | (r,k)::rest => (im.base ≤ pc && pc < modulus && pc%2 == 0) &&
      decide (C3.fetch im.text (pc-im.base) = some (2,.lw r 2 k)) && decide (r ≠ 0 ∧ r ≠ 2) &&
      mask (pc+2) == pc+2 && reloads im (pc+2) rest

/-- The window saves these registers with successive compressed stores. -/
def saves (im : C.Image) (pc : Nat) : Slots → Bool
  | [] => true
  | (r,k)::rest => (im.base ≤ pc && pc < modulus && pc%2 == 0) &&
      decide (C3.fetch im.text (pc-im.base) = some (2,.sw 2 r k)) &&
      mask (pc+2) == pc+2 && saves im (pc+2) rest

structure Reloaded (b c : C3.Board) (ops : Slots) (val : Reg → Nat) : Prop where
  loaded : ∀ x ∈ ops, read c.cpu x.1 = val x.1
  others : ∀ r, (∀ x ∈ ops, x.1 ≠ r) → read c.cpu r = read b.cpu r
  regions : c.regions = b.regions
  writes : c.writes = b.writes

theorem reload {im : C.Image} (allow : Linked im) {p : Nat} (val : Reg → Nat) (ops : Slots)
    {b : C3.Board} {pc : Nat} (code : reloads im pc ops = true) (pt : Point b pc)
    (sp : read b.cpu 2 = p) (low : ∀ x ∈ ops, p+x.2 < 2147483648)
    (mem : ∀ x ∈ ops, val x.1 < modulus ∧ C3.load b (p+x.2) 4 = some (val x.1)) :
    ∃ c, Trace b c ∧ Point c (pc+2*ops.length) ∧ Reloaded b c ops val := by
  induction ops generalizing b pc with
  | nil => exact ⟨b,.stop,pt,by simp,fun _ _ => rfl,rfl,rfl⟩
  | cons x rest ih =>
    obtain ⟨r,k⟩ := x
    simp only [reloads,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at code
    obtain ⟨⟨⟨⟨range,ins⟩,nz,ns⟩,up⟩,more⟩ := code
    have here := mem _ (List.mem_cons_self ..)
    let a := get b r (val r) (p+k) 4 (pc+2)
    have one : Trace b a := go pt allow 2 (.lw r 2 k) (by simpa using range) ins
      (loadFour (slot sp (low _ (List.mem_cons_self ..))) here.2 (by rw [pt.site]; exact up))
    obtain ⟨c,q,at',h⟩ := ih (b:=a) more ⟨rfl,getLive pt.ready⟩ ((getKeep ns).trans sp)
      (fun y hy => low y (List.mem_cons_of_mem _ hy)) (fun y hy => mem y (List.mem_cons_of_mem _ hy))
    refine ⟨c,.seq one q,?_,?_,?_,h.regions,h.writes⟩
    · rw [List.length_cons,show pc+2*(rest.length+1) = pc+2+2*rest.length by omega]; exact at'
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · by_cases again : ∃ y ∈ rest, y.1 = r
        · obtain ⟨y,hy,eq⟩ := again
          have := h.loaded y hy
          rwa [eq] at this
        · exact (h.others r (fun y hy eq => again ⟨y,hy,eq⟩)).trans (getRead nz here.1)
      · exact h.loaded y hy
    · intro q out
      exact (h.others q (fun y hy => out y (List.mem_cons_of_mem _ hy))).trans
        (getKeep (out _ (List.mem_cons_self ..)))

/-- Slots do not overlap. -/
def Apart (ops : Slots) := ops.Pairwise fun x y => x.2+4 ≤ y.2 ∨ y.2+4 ≤ x.2

instance (ops : Slots) : Decidable (Apart ops) := by unfold Apart; infer_instance

structure Spilled (p : Nat) (b c : C3.Board) (ops : Slots) : Prop where
  kept : ∀ x ∈ ops, C3.load c (p+x.2) 4 = some (read b.cpu x.1)
  outside : ∀ q n, (∀ x ∈ ops, q+n ≤ p+x.2 ∨ p+x.2+4 ≤ q) → C3.load c q n = C3.load b q n
  regs : ∀ r, read c.cpu r = read b.cpu r
  regions : c.regions = b.regions

theorem spill {im : C.Image} (allow : Linked im) {p : Nat} (ops : Slots)
    {b : C3.Board} {pc : Nat} (code : saves im pc ops = true) (pt : Point b pc)
    (sp : read b.cpu 2 = p) (low : ∀ x ∈ ops, p+x.2 < 0x60000000) (apart : Apart ops)
    (room : ∀ x ∈ ops, C3.mapped b (p+x.2) 4 true = true) :
    ∃ c, Trace b c ∧ Point c (pc+2*ops.length) ∧ Spilled p b c ops := by
  induction ops generalizing b pc with
  | nil => exact ⟨b,.stop,pt,by simp,fun _ _ _ => rfl,fun _ => rfl,rfl⟩
  | cons x rest ih =>
    obtain ⟨r,k⟩ := x
    simp only [saves,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at code
    obtain ⟨⟨⟨range,ins⟩,up⟩,more⟩ := code
    obtain ⟨far,apart⟩ := List.pairwise_cons.mp apart
    have here : p+k < 0x60000000 := low _ (List.mem_cons_self ..)
    have cell : C3.mapped b (p+k) 4 true = true := room _ (List.mem_cons_self ..)
    let a := put b (p+k) 4 (read b.cpu r) (pc+2)
    have one : Trace b a := go pt allow 2 (.sw 2 r k) (by simpa using range) ins
      (storeFour (slot sp (by omega)) rfl (by omega) cell (by rw [pt.site]; exact up))
    obtain ⟨c,q,at',h⟩ := ih (b:=a) more ⟨rfl,pt.ready⟩ sp
      (fun y hy => low y (List.mem_cons_of_mem _ hy)) apart
      (fun y hy => room y (List.mem_cons_of_mem _ hy))
    refine ⟨c,.seq one q,?_,?_,?_,h.regs,h.regions⟩
    · rw [List.length_cons,show pc+2*(rest.length+1) = pc+2+2*rest.length by omega]; exact at'
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact (h.outside _ _ (fun y hy => by have := far y hy; simp only at this ⊢; omega)).trans
          (word cell (small b r))
      · exact h.kept y hy
    · intro s n out
      exact (h.outside s n (fun y hy => out y (List.mem_cons_of_mem _ hy))).trans
        (away (by have := out _ (List.mem_cons_self ..); simp only at this; omega))

#print axioms path_leaves
#print axioms steps_sound
#print axioms reload
#print axioms spill
end EmonLoopFrame
