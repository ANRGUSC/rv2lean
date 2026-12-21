import EmonStream

/-!
The inner-loop line invariant. A handoff provides the next stack byte,
the linked entry PC and the object register, with no changes to the
buffer or length. This includes normal iteration and the gap between
reads. The agreement of those handoffs with the driver and outer-loop
code is a separate obligation. No handoff supplies the next length,
any newly assembled byte, or a parse result.
-/
namespace EmonStream
open RV2Lean Machine.RiscV EmonBinary EmonStreamWindows
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def bytes (b : C3.Board) (xs : List Nat) :=
  ∀ i (h : i < xs.length), C3.byteAt b (line+i) = some (C3.tx xs[i])

def permits (b : C3.Board) :=
  C3.mapped b count 2 true = true ∧ ∀ i, i ≤ 1024 → C3.mapped b (line+i) 1 true = true

structure Buffer (b : C3.Board) (xs : List Nat) : Prop where
  room : permits b
  len : C3.load b count 2 = some xs.length
  data : bytes b xs

structure Sample (last b : C3.Board) (x : Nat) : Prop where
  site : b.cpu.pc = 0x4201129c
  ok : live b
  base : read b.cpu 8 = obj
  stack : C3.load b (addr b.cpu 18 0) 1 = some x
  frame : ∀ i, i ≤ 1024 → C3.byteAt b (line+i) = C3.byteAt last (line+i)
  length : C3.load b count 2 = C3.load last count 2
  regions : b.regions = last.regions

private theorem permitsKeep {b v} (h : permits b) (r : v.regions = b.regions) :
    permits v := by
  unfold permits C3.mapped at *
  rw [r]
  exact h

private theorem Sample.keep {last b x xs} (s : Sample last b x) (old : Buffer last xs)
    (bound : xs.length ≤ 1024) : Buffer b xs :=
  ⟨permitsKeep old.room s.regions, s.length.trans old.len,
    fun i hi => (s.frame i (by omega)).trans (old.data i hi)⟩

private theorem half {b : C3.Board} (w : C3.mapped b count 2 true = true) {n}
    (h : n ≤ 1024) (a : C3.byteAt b count = some (C3.tx n))
    (c : C3.byteAt b (count+1) = some (C3.tx (n/256))) : C3.load b count 2 = some n := by
  have m : C3.mapped b count 2 false = true := by
    simp [C3.mapped, List.any_eq_true] at w ⊢
    obtain ⟨ha,d,hd,hs,_⟩ := w
    exact ⟨ha,d,hd,hs⟩
  simp only [C3.load, m, guard, show List.range 2 = [0,1] from rfl, List.mapM_cons,
    List.mapM_nil, Nat.add_zero, a, c, Option.map_some, Option.bind_eq_bind,
    Option.bind_some, ↓reduceIte, Option.pure_def, Option.some.injEq]
  change [n%256*1, (n/256)%256*256].sum = n
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

private theorem distance {i : Nat} (hi : i ≤ 1024) :
    (line+i == count) = false ∧ (line+i == count+1) = false := by
  unfold line count
  simp only [beq_eq_false_iff_ne]
  omega

private theorem keep {b v xs} (old : Buffer b xs) (r : v.regions = b.regions)
    (w : v.writes = b.writes) : Buffer v xs :=
  ⟨permitsKeep old.room r, by simp only [C3.load,C3.mapped,C3.byteAt,w,r]; exact old.len,
    fun i hi => by simpa only [C3.byteAt,w,r] using old.data i hi⟩

private theorem values (x : Nat) : newWrites count 2 x =
    [(count,C3.tx x), (count+1,C3.tx (x/256))] := by
  simp [newWrites, show List.range 2 = [0,1] from rfl]

private theorem single (i x : Nat) : newWrites (line+i) 1 x = [(line+i,C3.tx x)] := by
  simp [newWrites, show List.range 1 = [0] from rfl]

private theorem appended {b v xs x} (old : Buffer b xs) (hn : xs.length < 1024)
    (r : v.regions = b.regions)
    (w : v.writes = newWrites count 2 (xs.length+1) ++
      (newWrites (line+xs.length) 1 x ++ b.writes)) :
    Buffer v (xs ++ [x]) := by
  have room := permitsKeep old.room r
  rw [values, single] at w
  refine ⟨room, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    apply half room.1 (by omega)
    · simp [C3.byteAt,w]
    · simp [C3.byteAt,w,List.lookup_cons, show (count+1 == count) = false by decide]
  · intro i hi
    simp only [List.length_append, List.length_cons, List.length_nil] at hi
    obtain ⟨lo,hi'⟩ := distance (i := i) (by omega)
    by_cases h : i < xs.length
    · have ne : (line+i == line+xs.length) = false := by rw [beq_eq_false_iff_ne]; omega
      rw [List.getElem_append_left h]
      simpa only [C3.byteAt,w,List.cons_append,List.nil_append,List.lookup_cons,lo,hi',ne,
        Bool.false_eq_true,ite_false,r] using old.data i h
    · have eq : i = xs.length := by omega
      subst i
      simp [C3.byteAt,w,List.lookup_cons,lo,hi']

private theorem terminated {b v xs} (old : Buffer b xs) (hn : xs.length ≤ 1024)
    (r : v.regions = b.regions)
    (w : v.writes = newWrites (line+xs.length) 1 0 ++ (newWrites count 2 0 ++ b.writes)) :
    Buffer v [] ∧ bytes v xs ∧ C3.byteAt v (line+xs.length) = some (C3.tx 0) := by
  have room := permitsKeep old.room r
  rw [values,single] at w
  have lo : (count == line+xs.length) = false := by
    rw [beq_eq_false_iff_ne]; unfold count line; omega
  have hi : (count+1 == line+xs.length) = false := by
    rw [beq_eq_false_iff_ne]; unfold count line; omega
  refine ⟨⟨room, half room.1 (by decide) ?_ ?_, by simp [bytes]⟩, ?_, ?_⟩
  · simp [C3.byteAt,w,List.lookup_cons,lo]
  · simp [C3.byteAt,w,List.lookup_cons,hi,show (count+1 == count) = false by decide]
  · intro i h
    have ne : (line+i == line+xs.length) = false := by rw [beq_eq_false_iff_ne]; omega
    obtain ⟨a,c⟩ := distance (i:=i) (by omega)
    simpa only [C3.byteAt,w,List.cons_append,List.nil_append,List.lookup_cons,ne,a,c,
      Bool.false_eq_true,ite_false,r] using old.data i h
  · simp [C3.byteAt,w]


def payload (xs : List Nat) : List Nat := xs.filter (· != 13)

def consume (b : C3.Board) (x : Nat) : Option C3.Board := do
  let v ← C3.run ingest b (List.replicate (if x = 13 then 6 else 8) .run)
  if x = 13 then return v
  C3.run accumulate v [.run,.run,.run,.run,.run,.run]

def finish (b : C3.Board) : Option C3.Board := do
  let v ← C3.run ingest b (List.replicate 8 .run)
  C3.run ingest v [.run,.run,.run,.run,.run,.run,.run]

structure Eligible (xs : List Nat) : Prop where
  bounded : (payload xs).length ≤ 1024
  regular : ∀ x ∈ xs, x < 256 ∧ x ≠ 10

/-- The append and CR paths cannot overwrite the unconsumed stack array
or the device table. The frame includes the actual cursor registers. -/
structure Preserved (b v : C3.Board) : Prop extends LoopRegs b v where
  ok : live v
  base : read v.cpu 8 = obj
  regions : v.regions = b.regions
  outside : ∀ p, p < line ∨ count+2 ≤ p → C3.byteAt v p = C3.byteAt b p

theorem consumeWithFrame {last b x xs}
    (old : Buffer last xs) (s : Sample last b x)
    (allowed : x < 256 ∧ x ≠ 10) (bound : (xs ++ payload [x]).length ≤ 1024) :
    ∃ v, consume b x = some v ∧ v.cpu.pc = 0x4201136c ∧
      Buffer v (xs ++ payload [x]) ∧ v.regions = last.regions ∧ Preserved b v := by
  have hn : xs.length ≤ 1024 := by rw [List.length_append] at bound; omega
  have fresh := s.keep old hn
  obtain ⟨mid,run,site,ok,base,rn,rx,writes,regions,regs⟩ :=
    select b xs.length x s.site s.ok s.base fresh.len s.stack hn allowed.1
  have initial := keep fresh regions writes
  by_cases cr : x = 13
  · exact ⟨mid, by unfold consume; rw [run]; simp [cr], by simpa [classify,cr] using site,
      by simpa [payload,cr] using initial, regions.trans s.regions,
      ⟨regs,ok,base,regions,fun _ _ => by simp only [C3.byteAt,writes,regions]⟩⟩
  · have h : xs.length < 1024 := by simp [payload,cr] at bound; omega
    obtain ⟨v,hr,hpc,okv,basev,frame,w,after⟩ := appendByte mid xs.length x
      (by simpa [classify,cr,allowed.2] using site) ok base rn rx h
      (initial.room.2 _ hn) initial.room.1
    refine ⟨v, by unfold consume; rw [run]; simp [cr,hr],
      hpc, by simpa [payload,cr] using appended initial h frame w, frame.trans (regions.trans s.regions),
      ⟨⟨after.stack.trans regs.stack,after.first.trans regs.first,after.pending.trans regs.pending,
        after.stop.trans regs.stop⟩,okv,basev,frame.trans regions,?_⟩⟩
    intro p outside
    have ne : (p == line+xs.length) = false := by
      rw [beq_eq_false_iff_ne]; unfold count line at *; omega
    have lo : (p == count) = false := by
      rw [beq_eq_false_iff_ne]; unfold count line at *; omega
    have hi : (p == count+1) = false := by
      rw [beq_eq_false_iff_ne]; unfold count line at *; omega
    rw [values,single] at w
    simp [C3.byteAt,w,writes,frame,regions,List.lookup_cons,ne,lo,hi]

theorem consumeCorrect {last b x xs}
    (old : Buffer last xs) (s : Sample last b x)
    (allowed : x < 256 ∧ x ≠ 10) (bound : (xs ++ payload [x]).length ≤ 1024) :
    ∃ v, consume b x = some v ∧ v.cpu.pc = 0x4201136c ∧
      Buffer v (xs ++ payload [x]) ∧ v.regions = last.regions := by
  obtain ⟨v,hr,site,buf,regions,_⟩ := consumeWithFrame old s allowed bound
  exact ⟨v,hr,site,buf,regions⟩

structure Complete (v : C3.Board) (xs : List Nat) : Prop where
  atExit : v.cpu.pc = 0x420112da
  ready : live v
  base : read v.cpu 8 = obj
  length : read v.cpu 9 = xs.length
  pointer : read v.cpu 19 = line
  cleared : Buffer v []
  data : bytes v xs
  nul : C3.byteAt v (line+xs.length) = some (C3.tx 0)

theorem finishCorrect {last b xs}
    (old : Buffer last xs) (s : Sample last b 10) (hn : xs.length ≤ 1024) :
    ∃ v, finish b = some v ∧ Complete v xs := by
  have fresh := s.keep old hn
  obtain ⟨mid,run,site,ok,base,rn,_,writes,regions,_⟩ :=
    select b xs.length 10 s.site s.ok s.base fresh.len s.stack hn (by decide)
  have initial := keep fresh regions writes
  obtain ⟨v,hr,hpc,live',obj',n,p,frame,w⟩ := endLine mid xs.length site ok base rn hn
    (initial.room.2 _ hn) initial.room.1
  obtain ⟨reset,data,term⟩ := terminated initial hn frame w
  refine ⟨v, ?_, hpc, live', obj', n, p, reset, data, term⟩
  change C3.run ingest b (List.replicate 8 .run) = some mid at run
  unfold finish; rw [run]; exact hr

/-- The only inputs across a handoff are the byte sampled from RAM,
the object base, and the frame preserving the existing line and its count.
A prefix can stop in the middle of a line or on any chunk boundary. -/
inductive Reads : C3.Board → List Nat → C3.Board → Prop
  | stop {b} : Reads b [] b
  | cons {b start x mid xs final} : Sample b start x → consume start x = some mid →
      Reads mid xs final → Reads b (x::xs) final

inductive Chunks : C3.Board → List (List Nat) → C3.Board → Prop
  | stop {b} : Chunks b [] b
  | cons {b chunk mid rest final} : chunk.length ≤ 64 → Reads b chunk mid →
      Chunks mid rest final → Chunks b (chunk::rest) final

theorem Reads.append {a xs b ys c} (first : Reads a xs b) (second : Reads b ys c) :
    Reads a (xs ++ ys) c := by
  induction first with
  | stop => exact second
  | cons s r _ ih => exact .cons s r (ih second)

theorem Chunks.flatten {b chunks v} (run : Chunks b chunks v) :
    Reads b chunks.flatten v := by
  induction run with
  | stop => exact .stop
  | cons _ r _ ih => exact r.append ih

theorem Reads.exact {b xs out prev} (run : Reads b xs out)
    (old : Buffer b prev) (bound : (prev ++ payload xs).length ≤ 1024)
    (valid : ∀ x ∈ xs, x < 256 ∧ x ≠ 10) : Buffer out (prev ++ payload xs) := by
  induction run generalizing prev with
  | stop => simpa [payload] using old
  | @cons b start x mid xs final s r _ ih =>
    have eq : prev ++ payload (x::xs) = (prev ++ payload [x]) ++ payload xs := by
      rw [List.append_assoc]
      exact congrArg (prev ++ ·) (List.filter_append (l₁ := [x]) (l₂ := xs))
    rw [eq] at bound ⊢
    obtain ⟨v,hr,_,buf,_⟩ := consumeCorrect old s (valid x (by simp))
      (by rw [List.length_append] at bound; omega)
    obtain rfl := Option.some.inj (hr.symm.trans r)
    exact ih buf bound (fun y hy => valid y (by simp [hy]))

/-- Every admissible grouping of the byte stream into hardware reads
produces exactly the same byte sequence, pointer, terminator, length and
reset count. CRs are removed in the linked code. LF ends the line. -/
theorem chunkIndependent {b chunks last lf final stream} (old : Buffer b [])
    (input : chunks.flatten = stream) (valid : Eligible stream)
    (run : Chunks b chunks last) (sample : Sample last lf 10)
    (done : finish lf = some final) :
    Complete final (payload stream) := by
  have r := run.flatten
  rw [input] at r
  have buf := r.exact old (by simpa using valid.bounded) valid.regular
  rw [List.nil_append] at buf
  obtain ⟨v,hr,post⟩ := finishCorrect buf sample valid.bounded
  exact Option.some.inj (hr.symm.trans done) ▸ post

#print axioms chunkIndependent

/-! Nonvacuity. At the open driver boundary model an incoming byte
by overlaying one stack cell and setting the CPU context. This constructs
an admissible execution for every eligible input and partition. It does
not establish driver conformance, scheduling or overall loop progress. -/

def stackSpace (b : C3.Board) := C3.mapped b sp 1 true = true

def prepare (last : C3.Board) (x : Nat) : C3.Board :=
  {last with
    cpu := {pc := 0x4201129c, memory := last.cpu.memory, regs := fun r => if r = 8 then obj else if r = 18 then sp else 0},
    writes := (sp,C3.tx x) :: last.writes}

theorem prepareSample (last : C3.Board) (x : Nat) (hx : x < 256) (w : stackSpace last) :
    Sample last (prepare last x) x := by
  let b := prepare last x
  have outside (p : Nat) (ne : (p == sp) = false) :
      C3.byteAt b p = C3.byteAt last p := by
    simp only [b, prepare, C3.byteAt, List.lookup_cons, ne]
  refine ⟨rfl,rfl,rfl,?_,?_,?_,rfl⟩
  · have m : C3.mapped b sp 1 false = true := by
      change C3.mapped last sp 1 false = true
      simp [stackSpace,C3.mapped,List.any_eq_true] at w ⊢
      obtain ⟨_,d,hd,hs,_⟩ := w
      exact ⟨rfl,d,hd,hs⟩
    have a : C3.byteAt b sp = some (C3.tx x) := by simp [b,prepare,C3.byteAt]
    change C3.load b sp 1 = some x
    simp [C3.load,m,show List.range 1 = [0] from rfl, a, guard, C3.tx, Nat.mod_eq_of_lt hx]
  · intro i _
    exact outside _ (by rw [beq_eq_false_iff_ne]; unfold line obj sp; omega)
  · change C3.load b count 2 = C3.load last count 2
    simp only [C3.load, show List.range 2 = [0,1] from rfl, List.mapM_cons,
      outside (count+0) (by decide), outside (count+1) (by decide)]
    rfl

private theorem readsExist {b xs prev} (old : Buffer b prev) (scratch : stackSpace b)
    (bound : (prev ++ payload xs).length ≤ 1024)
    (valid : ∀ x ∈ xs, x < 256 ∧ x ≠ 10) :
    ∃ v, Reads b xs v ∧ Buffer v (prev ++ payload xs) ∧ stackSpace v := by
  induction xs generalizing b prev with
  | nil => exact ⟨b,.stop,by simpa [payload] using old,scratch⟩
  | cons x xs ih =>
    have eq : prev ++ payload (x::xs) = (prev ++ payload [x]) ++ payload xs := by
      rw [List.append_assoc]
      exact congrArg (prev ++ ·) (List.filter_append (l₁ := [x]) (l₂ := xs))
    rw [eq] at bound ⊢
    have s := prepareSample b x (valid x (by simp)).1 scratch
    obtain ⟨mid,hr,_,buf,reg⟩ := consumeCorrect old s (valid x (by simp))
      (by rw [List.length_append] at bound; omega)
    have space : stackSpace mid := by unfold stackSpace C3.mapped; rw [reg]; exact scratch
    obtain ⟨v,path,final,w⟩ := ih buf space bound (fun y hy => valid y (by simp [hy]))
    exact ⟨v,.cons s hr path,final,w⟩

private theorem chunksExist {b chunks prev} (old : Buffer b prev) (scratch : stackSpace b)
    (size : ∀ c ∈ chunks, c.length ≤ 64)
    (bound : (prev ++ payload chunks.flatten).length ≤ 1024)
    (valid : ∀ x ∈ chunks.flatten, x < 256 ∧ x ≠ 10) :
    ∃ v, Chunks b chunks v ∧ Buffer v (prev ++ payload chunks.flatten) ∧ stackSpace v := by
  induction chunks generalizing b prev with
  | nil => exact ⟨b,.stop,by simpa [payload] using old,scratch⟩
  | cons c cs ih =>
    have eq : prev ++ payload (c::cs).flatten =
        (prev ++ payload c) ++ payload cs.flatten := by
      simp [payload,List.filter_append]
    rw [eq] at bound ⊢
    obtain ⟨mid,path,buf,w⟩ := readsExist (xs:=c) old scratch
      (by rw [List.length_append] at bound; omega) (fun x hx => valid x (by simp [hx]))
    obtain ⟨v,rest,final,w'⟩ := ih buf w (fun x hx => size x (by simp [hx])) bound
      (fun x hx => valid x (by simp [hx]))
    exact ⟨v,.cons (size c (by simp)) path rest,final,w'⟩

theorem anyPartition {b chunks stream} (old : Buffer b []) (scratch : stackSpace b)
    (size : ∀ c ∈ chunks, c.length ≤ 64)
    (input : chunks.flatten = stream) (valid : Eligible stream) :
    ∃ last lf final, Chunks b chunks last ∧ Sample last lf 10 ∧ finish lf = some final ∧
      Complete final (payload stream) := by
  subst stream
  obtain ⟨last,path,buf,w⟩ := chunksExist old scratch size (by simpa using valid.bounded) valid.regular
  rw [List.nil_append] at buf
  have s := prepareSample last 10 (by decide) w
  obtain ⟨v,hr,post⟩ := finishCorrect buf s valid.bounded
  exact ⟨last,_,v,path,s,hr,post⟩

#print axioms anyPartition
end EmonStream
