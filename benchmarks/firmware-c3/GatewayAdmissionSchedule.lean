import GatewayGuardService

/-!
A schedule of observable calls with separate pre-lock reads and commits.
Producer identities only associate a paused call with its later resume.
The occurrence ID is assigned by the queue service at commit, so there
is no arrival-order or capacity reservation assumption. One drainer can
be suspended after its nonempty test, during which other producers may
finish in any order. The distance read itself must be a coherent sample.

This is an explicit environment relation. It does not establish task
eligibility, mutex linearizability, coherence of a racing multiword read,
or preservation of live strings and the cached word by omitted code.
The cache may start with the ELF initializer (signed -1) or a previously
refreshed zero. Only the linked drainer refresh can change it.
-/
namespace GatewayAdmissionSchedule
open RV2Lean Machine.RiscV GatewayQueueLocal GatewayDeque GatewayLedger
open GatewayGuard GatewayAdmission GatewayRelocation GatewayService GatewayGuardService
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

/-- The caller reached the nonempty arm and passed its actual signed
capacity check. Save the observation, not a claim about current length. -/
structure Permit where
  start : C3.Board
  count : C3.Board
  finish : C3.Board
  value : Nat
  pc : start.cpu.pc = 0x42055460
  live : GatewayFIFO.ready start
  branch : C3.step producerGuard start .run = some count
  next : count.cpu.pc = 0x420554a2
  gp : read count.cpu 3 = 0x3fc95000
  word : C3.load count cached 4 = some value
  bound : value < modulus
  test : runN producerCount count 3 = some finish
  exit : finish.cpu.pc = 0x420554d4

private theorem unchanged {m : Blocks} {b out : C3.Board}
    (regions : out.regions = b.regions) (writes : out.writes = b.writes) :
    Handoff m b out := by
  have loads := sameLoads regions writes
  refine ⟨fun a _ _ _ => loads a 4, fun a _ _ _ => loads a 4, ?_⟩
  intro _ _ p _
  simp only [GatewayPayload.payload,GatewayPayload.readBytes,loads]

theorem Permit.sound (p : Permit) (m : Blocks) :
    read p.start.cpu 18 ≠ 0 ∧ signed32 p.value ≤ 17 ∧ Handoff m p.start p.finish ∧
    C3.load p.finish cached 4 = some p.value ∧ C3.load p.start cached 4 = some p.value := by
  have route := p.branch
  rw [slotGate p.start p.pc p.live] at route
  have eq := Option.some.inj route
  have nonempty : read p.start.cpu 18 ≠ 0 := by
    intro empty
    have exit := p.next
    rw [←eq,ite_eq_left empty] at exit
    simp [GatewayAdmission.jump] at exit
  have ready : GatewayFIFO.ready p.count := by rw [←eq]; exact p.live
  obtain ⟨out,actual,pc,_,writes,regions,_⟩ :=
    producerCapacity p.next ready p.gp p.word p.bound
  obtain rfl := Option.some.inj (p.test.symm.trans actual)
  rw [p.exit] at pc
  have start : C3.load p.start cached 4 = some p.value := by
    have w := p.word
    rw [←eq] at w
    exact w
  refine ⟨nonempty,?_,unchanged ?_ ?_,(sameLoads regions writes _ _).trans p.word,start⟩
  · split at pc <;> omega
  · rw [regions,←eq]; rfl
  · rw [writes,←eq]; rfl

/-- The real iterator and cache windows for a drainer sample.
The start and end positions come from compiled queue memory. -/
structure Observation (m : Blocks) (b out : C3.Board) (n : Nat) : Prop where
  recorded : ∃ i j xs h measured,
    At m b (q+8) i ∧ At m b (q+24) j ∧ Segment i xs j ∧ xs.length = n ∧
    b.cpu.pc = 0x420523b0 ∧ GatewayFIFO.ready b ∧
    read b.cpu 11 = q+8 ∧ read b.cpu 10 = q+24 ∧
    read b.cpu 1 = 0x42054054 ∧ read b.cpu 3 = 0x3fc95000 ∧
    j.link ≠ 0 ∧ j.link < modulus ∧ m i.link + 504 < modulus ∧
    m j.link + 504 < modulus ∧ xs.length < 2147483648 ∧
    C3.load b highWater 4 = some h ∧ h < 2147483648 ∧
    C3.mapped b cached 4 true = true ∧ C3.mapped b highWater 4 true = true ∧
    runN GatewayEdge.distance b 23 = some measured ∧
    runN consumerGuard measured (if xs.length ≤ h then 5 else 6) = some out
  keep : Keep m b out 0

theorem Observation.sound {m b out n slots} (r : Observation m b out n)
    (res : Resident m b slots) :
    n = slots.length ∧ C3.load out cached 4 = some n ∧ Handoff m b out ∧
    (n = 0 → ∃ gate, Rejected gate .emptyDrain out) ∧
    (n ≠ 0 → out.cpu.pc = 0x4205406c) := by
  obtain ⟨i,j,xs,h,measured,l,u,seg,rfl,pc,live,f,e,ra,gp,alloc,bound,room,space,
    size,prev,peak,wc,wh,run,test⟩ := r.recorded
  obtain ⟨mid,after,first,last,cache,_,lo,hi,empty,next⟩ :=
    sample l u seg pc live f e ra gp alloc bound room space size prev peak wc wh
  obtain rfl := Option.some.inj (first.symm.trans run)
  obtain rfl := Option.some.inj (last.symm.trans test)
  refine ⟨?_,cache,⟨?_,?_,r.keep⟩,?_,?_⟩
  · obtain ⟨a,c,ys,left,right,s,rfl⟩ := res
    obtain rfl := left.unique l
    obtain rfl := right.unique u
    obtain ⟨_,links,xlen⟩ := segmentLength seg
    obtain ⟨_,links',ylen⟩ := segmentLength s
    rw [List.length_map]
    omega
  · intro a lower upper aligned
    have h : a = q+8 ∨ a = q+8+4 ∨ a = q+8+8 ∨ a = q+8+12 := by omega
    rcases h with rfl|rfl|rfl|rfl
    · exact lo.cur.trans l.cur.symm
    · exact lo.first.trans l.first.symm
    · exact lo.last.trans l.last.symm
    · exact lo.node.trans l.node.symm
  · intro a lower upper aligned
    have h : a = q+24 ∨ a = q+24+4 ∨ a = q+24+8 ∨ a = q+24+12 := by omega
    rcases h with rfl|rfl|rfl|rfl
    · exact hi.cur.trans u.cur.symm
    · exact hi.first.trans u.first.symm
    · exact hi.last.trans u.last.symm
    · exact hi.node.trans u.node.symm

  · intro zero
    exact ⟨_,empty (List.length_eq_zero_iff.mp zero)⟩
  · intro positive
    exact next (fun h => positive (by simp [h]))

structure Waiting where
  producer : Nat → Option Permit := fun _ => none
  drainer : Option Nat := none

def Waiting.set (w : Waiting) (id : Nat) (p : Option Permit) : Waiting :=
  {w with producer := fun k => if k = id then p else w.producer k}

structure State where
  blocks : Blocks
  board : C3.Board
  counters : Counters := {}
  waiting : Waiting := {}

/-- A positive suspended observation bounds the cache by the current
length. After a removal the cache may exceed that length by one. There
is no converse bound on how many records a producer can add. -/
structure Bounds (w : Waiting) (s : Ledger Record) (k : Nat) : Prop where
  upper : k = 0xffffffff ∨ k ≤ s.pending.length + 1
  suspended : ∀ n, w.drainer = some n → n = k ∧ 0 < n ∧ n ≤ s.pending.length

structure Valid (a : State) (s : Ledger Record) : Prop where
  core : Represents a.blocks a.board a.counters s
  cache : ∃ k, C3.load a.board cached 4 = some k ∧ Bounds a.waiting s k

/-- A paused call can be resumed exactly once. Timeouts consume their
observations just as a commit does. Empty/full decisions terminate before
the paused phase and are checked by the compiled rejection predicate. -/
inductive Resume (w : Waiting) : GatewayLedger.Event Record → Waiting → Prop
  | put {id p x} : w.producer id = some p → Resume w (.push x) (w.set id none)
  | putTimeout {id p} : w.producer id = some p →
      Resume w (.reject .producerMutexTimeout) (w.set id none)
  | take {n x} : w.drainer = some n → Resume w (.pop x) {w with drainer := none}
  | takeTimeout {n} : w.drainer = some n →
      Resume w (.reject .consumerMutexTimeout) {w with drainer := none}
  | empty : Resume w (.reject .empty) w
  | full : Resume w (.reject .full) w
  | classify {x o} : Resume w (.outcome x o) w

/-- Steps with no ledger event still update either the sampled word or
the producer's continuation. All visible steps use the guarded service. -/
inductive Tick (a : State) : Option (GatewayLedger.Event Record) → State → Prop
  | prepare (id : Nat) (p : Permit) : a.waiting.producer id = none →
      Handoff a.blocks a.board p.start →
      C3.load p.start cached 4 = C3.load a.board cached 4 →
      Tick a none {a with board := p.finish, waiting := a.waiting.set id (some p)}
  | measure {start out n} : a.waiting.drainer = none → a.counters.active = none →
      Handoff a.blocks a.board start → Observation a.blocks start out n → out.cpu.pc = 0x4205406c →
      Tick a none {a with board := out, waiting := {a.waiting with drainer := some n}}
  | idle {start out} : a.waiting.drainer = none → a.counters.active = none →
      Handoff a.blocks a.board start → Observation a.blocks start out 0 →
      Tick a (some (.reject .emptyDrain)) {a with board := out}
  | visible {start e z} : Resume a.waiting e z.waiting →
      Handoff a.blocks a.board start →
      Checked a.blocks start a.counters e z.blocks z.board z.counters →
      C3.load start cached 4 = C3.load a.board cached 4 →
      C3.load z.board cached 4 = C3.load a.board cached 4 →
      Tick a (some e) z

def permission (w : Waiting) (s : Ledger Record) : GatewayLedger.Event Record → Prop
  | .push _ | .reject .producerMutexTimeout =>
      ∃ id p, w.producer id = some p ∧ read p.start.cpu 18 ≠ 0 ∧ signed32 p.value ≤ 17
  | .pop _ | .reject .consumerMutexTimeout =>
      ∃ n, w.drainer = some n ∧ 0 < n ∧ n ≤ s.pending.length
  | .reject .full => 17 ≤ s.pending.length
  | .reject .emptyDrain => s.pending = [] ∧ w.drainer = none
  | _ => True

private theorem Resume.advance {w e v s t k b} (r : Resume w e v) (old : Bounds w s k)
    (before : C3.load b cached 4 = some k) (why : justification b e)
    (step : GatewayLedger.step s e = some t) :
    permission w s e ∧ Bounds v t k := by
  have upper := old.upper
  cases r with
  | put held =>
    rename_i id p x
    obtain ⟨slot,cap,_⟩ := p.sound (fun _ => 0)
    refine ⟨⟨id,p,held,slot,cap⟩,?_⟩
    simp only [GatewayLedger.step,Option.some.injEq] at step
    subst t
    refine ⟨by simp; omega,?_⟩
    intro n wait
    obtain ⟨same,pos,le⟩ := old.suspended n wait
    exact ⟨same,pos,by simp; omega⟩
  | putTimeout held =>
    rename_i id p
    obtain ⟨slot,cap,_⟩ := p.sound (fun _ => 0)
    simp only [GatewayLedger.step,Option.some.injEq] at step
    subst t
    exact ⟨⟨id,p,held,slot,cap⟩,old.upper,old.suspended⟩
  | take waiting =>
    obtain ⟨rfl,pos,le⟩ := old.suspended _ waiting
    refine ⟨⟨_,waiting,pos,le⟩,?_,fun _ impossible => by contradiction⟩
    cases pend : s.pending with
    | nil => simp [GatewayLedger.step,pend] at step
    | cons head tail =>
      simp only [GatewayLedger.step,pend] at step
      split at step
      · obtain rfl := Option.some.inj step
        exact Or.inr (by simpa [pend] using le)
      · contradiction
  | takeTimeout waiting =>
    obtain ⟨_,pos,le⟩ := old.suspended _ waiting
    simp only [GatewayLedger.step,Option.some.injEq] at step
    subst t
    exact ⟨⟨_,waiting,pos,le⟩,upper,fun _ impossible => by contradiction⟩
  | empty =>
    simp only [GatewayLedger.step,Option.some.injEq] at step
    subst t
    exact ⟨True.intro,old.upper,old.suspended⟩
  | full =>
    simp only [GatewayLedger.step,Option.some.injEq] at step
    subst t
    refine ⟨?_,old.upper,old.suspended⟩
    obtain ⟨u,sample,full⟩ := why
    obtain rfl := Option.some.inj (sample.symm.trans before)
    change 17 ≤ s.pending.length
    change 17 < (if u % 4294967296 < 2147483648 then ((u % 4294967296 : Nat) : Int)
      else ((u % 4294967296 : Nat) : Int) - 4294967296) at full
    rcases upper with h | upper
    · subst u; exact False.elim ((by decide : ¬ 17 < signed32 0xffffffff) full)
    have := Nat.mod_le u 4294967296
    split at full <;> omega
  | classify =>
    cases active : s.inflight with
    | nil => simp [GatewayLedger.step,active] at step
    | cons x xs =>
      simp only [GatewayLedger.step,active] at step
      split at step
      · obtain rfl := Option.some.inj step
        exact ⟨True.intro,old.upper,old.suspended⟩
      · contradiction

abbrev Beat := Option (GatewayLedger.Event Record)

def update (s : Ledger Record) : Beat → Option (Ledger Record)
  | none => some s
  | some e => GatewayLedger.step s e

/-- A successful producer can only consume its own earlier positive
slot decision and signed size test. A successful drainer or a drainer
timeout still has a nonempty queue at the resume point. -/
theorem Tick.advance {a o z s} (tick : Tick a o z) (v : Valid a s) :
    ∃ t, update s o = some t ∧ Valid z t ∧
      ∀ e, o = some e → permission a.waiting s e ∧ ∃ gate, justification gate e := by
  obtain ⟨k,word,bounds⟩ := v.cache
  cases tick with
  | prepare id p _ gap old =>
    obtain ⟨_,_,frame,after,before⟩ := p.sound a.blocks
    obtain rfl := Option.some.inj (before.symm.trans (old.trans word))
    exact ⟨s,rfl,⟨frame.transfer (gap.transfer v.core),_,after,bounds.upper,bounds.suspended⟩,by simp⟩
  | measure _ _ gap obs exit =>
    have middle := gap.transfer v.core
    obtain ⟨eq,cache,frame,zero,_⟩ := obs.sound middle.physical
    rw [List.length_map] at eq
    have pos : 0 < s.pending.length := by
      by_cases h : s.pending.length = 0
      · obtain ⟨_,rejection⟩ := zero (eq.trans h)
        cases rejection with
        | emptyDrain _ _ _ _ _ _ _ _ _ _ fail => omega
      · omega
    refine ⟨s,rfl,⟨frame.transfer middle,_,cache,by omega,?_⟩,by simp⟩
    intro n wait
    obtain rfl := Option.some.inj wait
    exact ⟨rfl,by omega,by omega⟩
  | idle idle _ gap obs =>
    have middle := gap.transfer v.core
    obtain ⟨eq,cache,frame,zero,_⟩ := obs.sound middle.physical
    rw [List.length_map] at eq
    obtain ⟨gate,rejected⟩ := zero rfl
    have core := frame.transfer middle
    refine ⟨{s with rejections := s.rejections ++ [.emptyDrain]},rfl,⟨?_,0,cache,by simp,?_⟩,?_⟩
    · exact ⟨core.physical,core.stored,core.issued,core.retired,core.waiting,core.count,core.active⟩
    · intro n wait
      change a.waiting.drainer = some n at wait
      rw [idle] at wait
      contradiction
    · intro e h
      obtain rfl := Option.some.inj h
      exact ⟨⟨List.length_eq_zero_iff.mp eq.symm,idle⟩,gate,rejected.sound.1⟩
  | visible resume gap action start postWord =>
    obtain ⟨why,step⟩ := action.sound
    obtain ⟨t,h,post⟩ := GatewayService.advance (gap.transfer v.core) step
    obtain ⟨allow,bound⟩ := resume.advance bounds (start.trans word) why h
    refine ⟨t,h,⟨post,k,postWord.trans word,bound⟩,?_⟩
    intro e eq
    obtain rfl := Option.some.inj eq
    exact ⟨allow,_,why⟩

inductive Schedule : State → List Beat → State → Prop
  | stop {a} : Schedule a [] a
  | more {a o b os z} : Tick a o b → Schedule b os z → Schedule a (o::os) z

/-- Keep evidence in chronological order, with the actual state of
each resume. The waiting set comes from the same schedule, not from
a separate existential history for each successful push. -/
inductive Certified : State → Ledger Record → List Beat → State → Ledger Record → Prop
  | stop {a s} : Valid a s → Certified a s [] a s
  | more {a s o b t os z u} : Valid a s → Tick a o b → update s o = some t →
      (∀ e, o = some e → permission a.waiting s e ∧ ∃ gate, justification gate e) →
      Certified b t os z u → Certified a s (o::os) z u

theorem Schedule.run {a os z s} (path : Schedule a os z) (v : Valid a s) :
    ∃ t, GatewayLedger.run s (os.filterMap id) = some t ∧ Valid z t ∧ Certified a s os z t := by
  induction path generalizing s with
  | stop => exact ⟨s,rfl,v,.stop v⟩
  | more tick _ ih =>
    obtain ⟨t,h,mid,reason⟩ := tick.advance v
    obtain ⟨u,run,post,cert⟩ := ih mid
    refine ⟨u,?_,post,.more v tick h reason cert⟩
    rename_i a o b os z _
    cases o with
    | none =>
      obtain rfl := Option.some.inj h
      exact run
    | some e =>
      change GatewayLedger.step s e = some t at h
      simp [GatewayLedger.run,h,run]

theorem Schedule.cut {a os z} (path : Schedule a os z) (k : Nat) :
    ∃ b, Schedule a (os.take k) b ∧ Schedule b (os.drop k) z := by
  induction path generalizing k with
  | stop => exact ⟨_,by simp; exact .stop,by simp; exact .stop⟩
  | more tick _ ih =>
    cases k with
    | zero => exact ⟨_,.stop,.more tick (by assumption)⟩
    | succ k =>
      obtain ⟨_,first,last⟩ := ih k
      exact ⟨_,.more tick first,last⟩

def initial (m : Blocks) (b : C3.Board) : State := {blocks := m,board := b}

/-- Prefixes may end even in the middle of one or many paused calls.
The ledger projection erases only these explicitly silent reads. -/
theorem everyPrefixFrom {m b os z i seed} (lo : At m b (q+8) i) (hi : At m b (q+24) i)
    (cache : C3.load b cached 4 = some seed) (initWord : seed = 0 ∨ seed = 0xffffffff)
    (path : Schedule (initial m b) os z) (k : Nat) :
    ∃ a t, Certified (initial m b) {} (os.take k) a t ∧ Schedule a (os.drop k) z ∧
      GatewayLedger.run {} ((os.take k).filterMap id) = some t ∧ Valid a t ∧
      (t.pushed.map Record.id).Nodup ∧ t.removed ++ t.pending = t.pushed ∧
      t.classified.map Prod.fst ++ a.counters.active.toList = t.removed ∧
      t.rejections = ((os.take k).filterMap id).filterMap GatewayService.reason := by
  have init : Valid (initial m b) {} :=
    ⟨⟨⟨_,_,_,lo,hi,.nil _,rfl⟩,by simp,rfl,rfl,rfl,rfl,rfl⟩,seed,cache,
      by simp; omega,fun _ h => by contradiction⟩
  obtain ⟨a,left,right⟩ := path.cut k
  obtain ⟨t,run,post,cert⟩ := left.run init
  obtain ⟨order,classified⟩ := order_and_accounting _ _ run
  exact ⟨a,t,cert,right,run,post,by rw [post.core.issued]; exact List.nodup_range,
    order,by rwa [← post.core.active], GatewayService.rejections run⟩

/-- Prefixes may end even in the middle of one or many paused calls.
The ledger projection erases only these explicitly silent reads. -/
theorem everyPrefix {m b os z i} (lo : At m b (q+8) i) (hi : At m b (q+24) i)
    (cache : C3.load b cached 4 = some 0) (path : Schedule (initial m b) os z) (k : Nat) :
    ∃ a t, Certified (initial m b) {} (os.take k) a t ∧ Schedule a (os.drop k) z ∧
      GatewayLedger.run {} ((os.take k).filterMap id) = some t ∧ Valid a t ∧
      (t.pushed.map Record.id).Nodup ∧ t.removed ++ t.pending = t.pushed ∧
      t.classified.map Prod.fst ++ a.counters.active.toList = t.removed ∧
      t.rejections = ((os.take k).filterMap id).filterMap GatewayService.reason := by
  exact everyPrefixFrom lo hi cache (.inl rfl) path k

/-- GW-D initializes the cache to all ones. Both examples start with
equal deque cursors and a cache that has not been refreshed. -/
def bootBoard (isProducer : Bool) := board isProducer true "ffffffff" "0060ca3f"

theorem firstOperations :
    (producer (bootBoard true) 1).map summary =
      some (.pushEntry, 0x42055544, 1, some 0xffffffff, some 1, some 0, some 0, true) ∧
    (consumer (bootBoard false) 1).map summary =
      some (.rejected .emptyDrain, caller, 0, some 0, some 0, some 0, some 0, true) := by
  constructor <;> rfl

#print axioms firstOperations
#print axioms everyPrefixFrom
#print axioms Permit.sound
#print axioms Observation.sound
#print axioms Tick.advance
#print axioms everyPrefix
end GatewayAdmissionSchedule
