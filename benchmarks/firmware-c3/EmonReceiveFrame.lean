import EmonAvailability
import Lean.Elab.Tactic

/-!
Memory frame for the EM-D receive loop. The availability theorems identify
the assembled line. These results add what the same executions leave alone:
every load outside the line buffer, its cursor and the 64-byte read array.
In particular the MSG counter at object offset 28 survives every poll, read,
byte append and line completion. No frame for the linked code is assumed.
The read model writes only the requested stack bytes.
-/
namespace EmonReceive
open RV2Lean Machine.RiscV EmonBinary EmonStream EmonStreamWindows
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option Elab.async false

/-- Neither a store nor a write to the stack pointer. -/
def plain : Instr → Bool
  | .sb .. | .sh .. | .sw .. | .fence .. | .ecall | .ebreak => false
  | .lui d _ | .auipc d _ | .jal d _ | .jalr d _ _ | .lb d _ _ | .lh d _ _ | .lw d _ _
  | .lbu d _ _ | .lhu d _ _ | .addi d _ _ | .slti d _ _ | .sltiu d _ _ | .xori d _ _
  | .ori d _ _ | .andi d _ _ | .slli d _ _ | .srli d _ _ | .srai d _ _ | .add d _ _
  | .sub d _ _ | .sll d _ _ | .slt d _ _ | .sltu d _ _ | .xor d _ _ | .srl d _ _
  | .sra d _ _ | .or d _ _ | .and d _ _ | .mul d _ _ | .mulh d _ _ | .mulhsu d _ _
  | .mulhu d _ _ | .div d _ _ | .divu d _ _ | .rem d _ _ | .remu d _ _ => d ≠ 2
  | _ => true

/-- No write to the stack pointer. Stores are allowed. -/
def fixed : Instr → Bool
  | .sb .. | .sh .. | .sw .. => true
  | i => plain i

def every (test : Instr → Bool) (code : C.Image) : Bool :=
  code.text.all fun p => match C.unpack p with | some (_,i) => test i | none => false

theorem fetched {test code} (h : every test code = true) {k w i}
    (f : C3.fetch code.text k = some (w,i)) : test i = true := by
  unfold every at h
  generalize code.text = ps at h f
  induction ps generalizing k with
  | nil => simp [C3.fetch] at f
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    unfold C3.fetch at f
    cases u : C.unpack p with
    | none => simp [u] at f
    | some q =>
      obtain ⟨w',i'⟩ := q
      simp only [u,Option.bind_eq_bind,Option.bind_some] at f h
      split at f
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj f); exact h.1
      · unfold guard at f
        split at f
        · exact ih h.2 f
        · simp [failure] at f

/-- Same memory and stack pointer. -/
structure Quiet (b v : C3.Board) : Prop where
  regions : v.regions = b.regions
  writes : v.writes = b.writes
  stack : read v.cpu 2 = read b.cpu 2

theorem Quiet.trans {a b c} (f : Quiet a b) (g : Quiet b c) : Quiet a c :=
  ⟨g.regions.trans f.regions,g.writes.trans f.writes,g.stack.trans f.stack⟩

private theorem other {s : State} {d : Reg} {v : Nat} (h : d ≠ 2) :
    read (write s d v) 2 = read s 2 := by
  unfold Machine.RiscV.read Machine.RiscV.write
  by_cases z : d = 0 <;> simp [z,Ne.symm h]

private theorem fallen (w : Nat) (s : State) (r : Reg) : read (C.fall w s) r = read s r := rfl

theorem execute_plain {b v : C3.Board} {w : Nat} {i : Instr} (h : plain i = true)
    (run : C3.execute b w i = some v) : Quiet b v := by
  have mem {d a : Reg} {k : Int} {n : Nat} {f : Nat → Nat} (nd : d ≠ 2)
      (r : C3.readMem b w d a k n f = some v) : Quiet b v := by
    unfold C3.readMem at r
    cases l : C3.load b (addr b.cpu a k) n with
    | none => simp [l] at r
    | some x =>
      simp only [l,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at r
      subst r
      exact ⟨rfl,rfl,other nd⟩
  have cpu (r : (C.execute w i b.cpu).map (fun c => {b with cpu := c}) = some v)
      (ok : ∀ c, C.execute w i b.cpu = some c → read c 2 = read b.cpu 2) : Quiet b v := by
    cases e : C.execute w i b.cpu with
    | none => simp [e] at r
    | some c =>
      simp only [e,Option.map_some,Option.some.injEq] at r
      subst r
      exact ⟨rfl,rfl,ok c e⟩
  have alu {d : Reg} {x : Nat} (nd : d ≠ 2) (c : State)
      (r : C.data w b.cpu (some (next (write b.cpu d x))) = some c) : read c 2 = read b.cpu 2 := by
    unfold C.data at r
    split at r
    · obtain rfl := Option.some.inj r; exact other nd
    · simp only [Option.map_some,Option.some.injEq] at r
      subst r
      split <;> exact other nd
  have hop {d : Reg} {t : Nat} (nd : d ≠ 2) (c : State)
      (r : C.jumpTo b.cpu w d t = some c) : read c 2 = read b.cpu 2 := by
    obtain rfl := Option.some.inj r
    split
    · exact other nd
    · rfl
  have pick {p : Prop} [Decidable p] {k : Int} (c : State)
      (r : C.choose b.cpu w k p = some c) : read c 2 = read b.cpu 2 := by
    obtain rfl := Option.some.inj r
    split <;> rfl
  cases i <;> simp only [plain,decide_eq_true_eq,Bool.false_eq_true] at h
  case lb => exact mem h run
  case lh => exact mem h run
  case lw => exact mem h run
  case lbu => exact mem h run
  case lhu => exact mem h run
  case jal => exact cpu run fun c r => hop h c r
  case jalr => exact cpu run fun c r => hop h c r
  case div =>
    refine cpu run fun c r => ?_
    change C.data w b.cpu (if _ then some _ else some _) = _ at r
    split at r <;> exact alu h c r
  case rem =>
    refine cpu run fun c r => ?_
    change C.data w b.cpu (if _ then some _ else some _) = _ at r
    split at r <;> exact alu h c r
  all_goals first
    | exact cpu run fun c r => pick c r
    | exact cpu run fun c r => alu h c r

private theorem stored {b t : C3.Board} {p n x : Nat} (h : C3.store b p n x = some t) :
    t.regions = b.regions ∧ t.cpu = b.cpu := by
  unfold C3.store at h
  split at h
  · obtain rfl := Option.some.inj h; exact ⟨rfl,rfl⟩
  · simp only [Option.bind_eq_bind,guard] at h
    split at h
    · simp only [Option.pure_def,Option.bind_some,Option.some.injEq] at h
      subst h; exact ⟨rfl,rfl⟩
    · simp [failure] at h

theorem execute_fixed {b v : C3.Board} {w : Nat} {i : Instr} (h : fixed i = true)
    (run : C3.execute b w i = some v) : v.regions = b.regions ∧ read v.cpu 2 = read b.cpu 2 := by
  have mem {a x : Reg} {k : Int} {n : Nat} (r : C3.writeMem b w a x k n = some v) :
      v.regions = b.regions ∧ read v.cpu 2 = read b.cpu 2 := by
    unfold C3.writeMem at r
    cases s : C3.store b (addr b.cpu a k) n (read b.cpu x) with
    | none => simp [s] at r
    | some t =>
      obtain ⟨rt,ct⟩ := stored s
      simp only [s,Option.pure_def,Option.bind_eq_bind,Option.bind_some,Option.some.injEq] at r
      subst r
      refine ⟨rt,?_⟩
      change read t.cpu 2 = _
      rw [ct]
  cases i
  case sb => exact mem run
  case sh => exact mem run
  case sw => exact mem run
  all_goals
    refine (fun q : Quiet b v => ⟨q.regions,q.stack⟩) (execute_plain ?_ run)
    exact h

theorem stepped {code : C.Image} {b v : C3.Board} (h : C3.step code b .run = some v) :
    ∃ w i, C3.fetch code.text (b.cpu.pc-code.base) = some (w,i) ∧ C3.execute b w i = some v := by
  unfold C3.step at h
  simp only [Option.bind_eq_bind,guard] at h
  split at h
  · simp only [Option.pure_def,Option.bind_some] at h
    split at h
    · simp only [Option.bind_some] at h
      cases f : C3.fetch code.text (b.cpu.pc-code.base) with
      | none => simp [f] at h
      | some p =>
        obtain ⟨w,i⟩ := p
        exact ⟨w,i,rfl,by simpa [f] using h⟩
    · simp [failure] at h
  · simp [failure] at h

theorem step_plain {code : C.Image} (all : every plain code = true) {b v : C3.Board}
    (h : C3.step code b .run = some v) : Quiet b v := by
  obtain ⟨w,i,f,e⟩ := stepped h
  exact execute_plain (fetched all f) e

theorem run_plain {code : C.Image} (all : every plain code = true) (n : Nat) {b v : C3.Board}
    (h : C3.run code b (List.replicate n .run) = some v) : Quiet b v := by
  induction n generalizing b with
  | zero => obtain rfl := Option.some.inj h; exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    simp only [C3.run,List.replicate_succ,List.foldlM_cons,Option.bind_eq_bind] at h
    cases s : C3.step code b .run with
    | none => simp [s] at h
    | some m => exact (step_plain all s).trans (ih (by simpa [C3.run,s] using h))

theorem run_fixed {code : C.Image} (all : every fixed code = true) (n : Nat) {b v : C3.Board}
    (h : C3.run code b (List.replicate n .run) = some v) :
    v.regions = b.regions ∧ read v.cpu 2 = read b.cpu 2 := by
  induction n generalizing b with
  | zero => obtain rfl := Option.some.inj h; exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [C3.run,List.replicate_succ,List.foldlM_cons,Option.bind_eq_bind] at h
    cases s : C3.step code b .run with
    | none => simp [s] at h
    | some m =>
      obtain ⟨w,i,f,e⟩ := stepped s
      have a := execute_fixed (fetched all f) e
      have b := ih (by simpa [C3.run,s] using h)
      exact ⟨b.1.trans a.1,b.2.trans a.2⟩

/-- The polling and read-request window contains no store. -/
theorem receivePlain : every plain receive = true := by decide +kernel
theorem ingestFixed : every fixed ingest = true := by decide +kernel

theorem resumeQuiet {t r : Nat} {b v : C3.Board} (h : resume t r b = some v) : Quiet b v := by
  unfold resume at h
  simp only [Option.bind_eq_bind,guard] at h
  split at h
  · simp only [Option.pure_def,Option.bind_some,Option.some.injEq] at h
    subst h
    exact ⟨rfl,rfl,(other (by decide) : read (write b.cpu 10 r) 2 = read b.cpu 2)⟩
  · simp [failure] at h

/-- Bytes outside the assembled line, its cursor and the read array. -/
def Free (top p : Nat) := (p < line ∨ count+2 ≤ p) ∧ (p < top ∨ top+64 ≤ p)

structure Kept (b v : C3.Board) : Prop where
  regions : v.regions = b.regions
  stack : reg v 2 = reg b 2
  outside : ∀ p, Free (reg b 2) p → C3.byteAt v p = C3.byteAt b p

theorem Kept.trans {a b c} (f : Kept a b) (g : Kept b c) : Kept a c :=
  ⟨g.regions.trans f.regions,g.stack.trans f.stack,fun p h =>
    (g.outside p (by rw [f.stack]; exact h)).trans (f.outside p h)⟩

theorem Quiet.kept {b v} (h : Quiet b v) : Kept b v :=
  ⟨h.regions,h.stack,fun _ _ => by simp only [C3.byteAt,h.regions,h.writes]⟩

theorem Kept.load {b v} (h : Kept b v) {p n : Nat} (free : ∀ i, i < n → Free (reg b 2) (p+i)) :
    C3.load v p n = C3.load b p n := by
  have bytes : (List.range n).mapM (fun i => (C3.byteAt v (p+i)).map (fun x => x.val * 256^i)) =
      (List.range n).mapM (fun i => (C3.byteAt b (p+i)).map (fun x => x.val * 256^i)) :=
    EmonTimer.sameMap fun i hi => by rw [h.outside _ (free i (List.mem_range.mp hi))]
  simp only [C3.load,C3.mapped,h.regions,bytes]
  rfl

theorem bound {α β : Type} {x : Option α} {f : α → Option β} {v : β}
    (h : (x >>= f) = some v) : ∃ m, x = some m ∧ f m = some v := by
  cases x with
  | none => contradiction
  | some m => exact ⟨m,rfl,h⟩

theorem pollKept {b v : C3.Board} {n : Nat} (h : poll b n = some v) : Kept b v := by
  obtain ⟨call,e,h⟩ := bound h
  obtain ⟨_,_,h⟩ := bound h
  obtain ⟨back,r,h⟩ := bound h
  exact ((run_plain receivePlain 5 e).trans
    ((resumeQuiet r).trans (run_plain receivePlain 5 h))).kept

/-- The private list written by the existing read model. Naming it lets this
module derive its frame from the model's own definition. -/
local elab "uploadedBytes" : term => do
  return .const (Lean.mkPrivateNameCore `EmonStreamLoop `EmonStream.upload) []

private theorem uploadAway {p q : Nat} {xs : List Nat} {w : List (Nat × Byte)}
    (h : q < p ∨ p+xs.length ≤ q) :
    (uploadedBytes p xs ++ w).lookup q = w.lookup q := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at h
    have ne : (q == p) = false := by rw [beq_eq_false_iff_ne]; omega
    change List.lookup q ((p,C3.tx x) :: (uploadedBytes (p+1) xs ++ w)) = _
    simp only [List.lookup_cons,ne]
    exact ih (by omega)

theorem arrayKept {b v : C3.Board} {xs : List Nat} (h : arrayModel b xs = some v) :
    v.regions = b.regions ∧ reg v 2 = reg b 2 ∧
      ∀ p, p < reg b 11 ∨ reg b 11+xs.length ≤ p → C3.byteAt v p = C3.byteAt b p := by
  obtain ⟨_,_,h⟩ := bound h
  obtain ⟨back,r,h⟩ := bound h
  obtain rfl := Option.some.inj h
  have q := resumeQuiet r
  refine ⟨q.regions,q.stack,fun p out => ?_⟩
  simp only [C3.byteAt,q.regions]
  rw [uploadAway out]

/-- One linked request, the read model, and the linked return. -/
theorem requestKept {b v : C3.Board} {prev : List Nat} {n : Nat} {xs : List Nat}
    (h : Ready b prev n) (site : b.cpu.pc = 0x42011272) (pos : 0 < n)
    (size : xs.length ≤ 64) (run : requestArray b xs = some v) : Kept b v := by
  have cnt : reg b 20 = n := h.left
  obtain ⟨call,ask,run⟩ := bound run
  rw [cnt] at ask
  obtain ⟨call',ask',_,_,_,dest,sp,_,_,_,_,_,rc,wc⟩ :=
    readArrayRequest b n site h.ok h.left (by omega) h.base h.device
  obtain rfl := Option.some.inj (ask.symm.trans ask')
  obtain ⟨back,read,run⟩ := bound run
  obtain ⟨mid,r1,r2⟩ := bound run
  obtain ⟨rb,sb,wb⟩ := arrayKept read
  have q := (run_plain receivePlain 2 r1).trans (run_plain receivePlain 3 r2)
  refine ⟨q.regions.trans (rb.trans rc),q.stack.trans (sb.trans sp),fun p free => ?_⟩
  change reg call 11 = reg b 2 at dest
  have a : C3.byteAt v p = C3.byteAt back p := by simp only [C3.byteAt,q.regions,q.writes]
  have c : C3.byteAt call p = C3.byteAt b p := by simp only [C3.byteAt,rc,wc]
  rw [a,wb p (by rw [dest]; have := free.2; omega),c]

/-- Payload bytes and CRs. Appending changes the line and its cursor only. -/
theorem walkKept {b v : C3.Board} {prev : List Nat} {pending : Nat} {xs rest : List Nat}
    (h : Current b prev pending (xs ++ rest))
    (valid : ∀ x ∈ xs, x < 256 ∧ x ≠ 10)
    (size : (prev ++ payload xs).length ≤ 1024) (run : walk b xs = some v) : Kept b v := by
  induction xs generalizing b prev with
  | nil => obtain rfl := Option.some.inj run; exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | cons x xs ih =>
    have eq : prev ++ payload (x::xs) = (prev ++ payload [x]) ++ payload xs := by
      rw [List.append_assoc]
      exact congrArg (prev ++ ·) (List.filter_append (l₁ := [x]) (l₂ := xs))
    rw [eq] at size
    have fits : (prev ++ payload [x]).length ≤ 1024 := by rw [List.length_append] at size; omega
    obtain ⟨m,one,more⟩ := bound run
    have single : walk b [x] = some m := by
      rw [walk,one]; rfl
    obtain ⟨m',one',_,next⟩ := walkCorrect (xs:=[x]) (rest:=xs++rest) h
      (fun y hy => by rw [List.mem_singleton] at hy; subst hy; exact valid _ (by simp)) fits
    obtain rfl := Option.some.inj (single.symm.trans one')
    refine Kept.trans ?_ (ih next (fun y hy => valid y (by simp [hy])) size more)
    have now : Current b prev pending (x::(xs++rest)) := h
    obtain ⟨a,eaten,site,buf,_,keep⟩ :=
      consumeWithFrame now.buf now.sample (valid x (by simp)) fits
    have c := now.cursor
    simp only [List.length_cons] at c
    have stop := now.stop
    have low := now.layout.low
    obtain ⟨z,tail,_,_,_,_,_,_,stack,regions,writes⟩ :=
      loopTailCorrect (p:=reg b 18) (stop:=reg b 21) site keep.ok keep.base buf.len fits
        keep.first keep.stop (by omega) (by omega)
    have same : (consume b x >>= loopTail) = some z := by rw [eaten]; exact tail
    obtain rfl := Option.some.inj (one.symm.trans same)
    refine ⟨regions.trans keep.regions,stack.trans keep.stack,fun p free => ?_⟩
    simp only [C3.byteAt,writes,regions]
    exact keep.outside p free.1

/-- The LF path stores the terminator and clears the cursor. -/
theorem finishKept {b v : C3.Board} {prev : List Nat} {pending : Nat}
    (h : Current b prev pending [10]) (run : finish b = some v) : Kept b v := by
  obtain ⟨mid,first,site,ok,base,rn,_,writes,regions,regs⟩ :=
    select b prev.length 10 h.site h.ok h.base h.buf.len h.sample.stack h.bounded (by decide)
  have room := h.buf.room
  have rm : ∀ p n s, C3.mapped mid p n s = C3.mapped b p n s := fun p n s => by
    simp only [C3.mapped,regions]
  obtain ⟨out,second,_,_,_,_,_,frame,w⟩ := endLine mid prev.length site ok base rn h.bounded
    ((rm _ _ _).trans (room.2 _ h.bounded)) ((rm _ _ _).trans room.1)
  have done : finish b = some out := by
    change C3.run ingest b (List.replicate 8 .run) = some mid at first
    unfold finish; rw [first]; exact second
  obtain rfl := Option.some.inj (run.symm.trans done)
  have sp := (run_fixed ingestFixed 7 second).2
  refine ⟨frame.trans regions,sp.trans regs.stack,fun p free => ?_⟩
  have small := h.bounded
  have out := free.1
  have a : (p == line+prev.length) = false := by
    rw [beq_eq_false_iff_ne]; unfold line count at *; omega
  have c : (p == count) = false := by rw [beq_eq_false_iff_ne]; unfold line count at *; omega
  have d : (p == count+1) = false := by rw [beq_eq_false_iff_ne]; unfold line count at *; omega
  simp [C3.byteAt,w,writes,frame,regions,newWrites,show List.range 1 = [0] from rfl,
    show List.range 2 = [0,1] from rfl,List.lookup_cons,a,c,d]

private theorem shorter {xs : List Nat} (large : ¬xs.length < 64) :
    (xs.drop 64).length < xs.length := by rw [List.length_drop]; omega

private theorem parts (prev xs : List Nat) :
    prev ++ payload xs = (prev ++ payload (xs.take 64)) ++ payload (xs.drop 64) := by
  rw [List.append_assoc]
  unfold payload
  rw [← List.filter_append,List.take_append_drop]

/-- All requests, bytes and the final LF of a report. -/
theorem batchKept {b v : C3.Board} {prev : List Nat} {xs : List Nat}
    (h : Ready b prev (xs.length+1)) (site : b.cpu.pc = 0x42011272)
    (word : xs.length+1 < modulus) (valid : ∀ x ∈ xs, x < 256 ∧ x ≠ 10)
    (size : (prev ++ payload xs).length ≤ 1024) (run : receiveBatch b xs = some v) : Kept b v := by
  rw [receiveBatch] at run
  split at run
  · rename_i small
    have len : (xs ++ [10]).length = min (xs.length+1) 64 := by
      simp only [List.length_append,List.length_cons,List.length_nil]; omega
    obtain ⟨a,ask,run⟩ := bound run
    obtain ⟨w,walked,last⟩ := bound run
    obtain ⟨a',ask',_,now⟩ := requestArrayCorrect h site (by omega) word len (by
      intro x member
      simp only [List.mem_append,List.mem_singleton] at member
      rcases member with hx|rfl
      · exact (valid x hx).1
      · decide)
    obtain rfl := Option.some.inj (ask.symm.trans ask')
    obtain ⟨w',walked',_,lf⟩ := walkCorrect now valid size
    obtain rfl := Option.some.inj (walked.symm.trans walked')
    exact (requestKept h site (by omega) (by omega) ask).trans
      ((walkKept now valid size walked).trans (finishKept lf last))
  · rename_i large
    have allowed : ∀ x ∈ xs.take 64, x < 256 ∧ x ≠ 10 :=
      fun x hx => valid x (List.mem_of_mem_take hx)
    rw [parts] at size
    have first : (prev ++ payload (xs.take 64)).length ≤ 1024 := by
      rw [List.length_append] at size; omega
    obtain ⟨a,ask,run⟩ := bound run
    obtain ⟨w,walked,rest⟩ := bound run
    obtain ⟨a',ask',_,now⟩ := requestArrayCorrect h site (by omega) word
      (show (xs.take 64).length = _ by rw [List.length_take]; omega) (fun x hx => (allowed x hx).1)
    obtain rfl := Option.some.inj (ask.symm.trans ask')
    have now' : Current a prev (xs.length+1-min (xs.length+1) 64) (xs.take 64 ++ []) := by
      rw [List.append_nil]; exact now
    obtain ⟨w',walked',_,more⟩ := walkCorrect now' allowed first
    obtain rfl := Option.some.inj (walked.symm.trans walked')
    rw [show xs.length+1-min (xs.length+1) 64 = (xs.drop 64).length+1 by
      rw [List.length_drop]; omega] at more
    have dec := shorter large
    exact (requestKept h site (by omega) (by rw [List.length_take]; omega) ask).trans
      ((walkKept now' allowed first walked).trans
        (batchKept more.toReady more.site (by omega)
          (fun y hy => valid y (List.mem_of_mem_drop hy)) size rest))
termination_by xs.length

/-- A report without LF, up to the zero-count exit. -/
theorem drainKept {b v : C3.Board} {prev : List Nat} {xs : List Nat}
    (h : Ready b prev xs.length) (site : b.cpu.pc = 0x42011272)
    (word : xs.length < modulus) (valid : ∀ x ∈ xs, x < 256 ∧ x ≠ 10)
    (size : (prev ++ payload xs).length ≤ 1024) (run : drain b xs = some v) : Kept b v := by
  rw [drain] at run
  split at run
  · exact (step_plain receivePlain run).kept
  · rename_i ne
    have pos := List.length_pos_iff.mpr ne
    have allowed : ∀ x ∈ xs.take 64, x < 256 ∧ x ≠ 10 :=
      fun x hx => valid x (List.mem_of_mem_take hx)
    rw [parts] at size
    have first : (prev ++ payload (xs.take 64)).length ≤ 1024 := by
      rw [List.length_append] at size; omega
    obtain ⟨a,ask,run⟩ := bound run
    obtain ⟨w,walked,rest⟩ := bound run
    obtain ⟨a',ask',_,now⟩ := requestArrayCorrect h site pos word
      (show (xs.take 64).length = _ by rw [List.length_take]; omega) (fun x hx => (allowed x hx).1)
    obtain rfl := Option.some.inj (ask.symm.trans ask')
    have now' : Current a prev (xs.length-min xs.length 64) (xs.take 64 ++ []) := by
      rw [List.append_nil]; exact now
    obtain ⟨w',walked',_,more⟩ := walkCorrect now' allowed first
    obtain rfl := Option.some.inj (walked.symm.trans walked')
    rw [show xs.length-min xs.length 64 = (xs.drop 64).length by
      rw [List.length_drop]; omega] at more
    have dec : (xs.drop 64).length < xs.length := by rw [List.length_drop]; omega
    exact (requestKept h site pos (by rw [List.length_take]; omega) ask).trans
      ((walkKept now' allowed first walked).trans
        (drainKept more.toReady more.site (by omega)
          (fun y hy => valid y (List.mem_of_mem_drop hy)) size rest))
termination_by xs.length

private theorem moved (b : C3.Board) (p : Nat) : Kept b (pc b p) := ⟨rfl,rfl,fun _ _ => rfl⟩

/-- Every load outside the line, its cursor and the read array survives the
complete reception of a line over any admitted sequence of reports. -/
theorem reportsKept {b v : C3.Board} {prev : List Nat} {pending : Nat} {last : List Nat}
    (batches : List (List Nat))
    (h : Ready b prev pending) (site : b.cpu.pc = 0x42011254) (slot : PollSlot b)
    (word : ∀ xs ∈ batches, xs.length < modulus) (finalWord : last.length+1 < modulus)
    (valid : ∀ x ∈ batches.flatten ++ last, x < 256 ∧ x ≠ 10)
    (size : (prev ++ payload (batches.flatten ++ last)).length ≤ 1024)
    (run : reports b last batches = some v) : Kept b v := by
  induction batches generalizing b prev pending with
  | nil =>
    simp only [List.flatten_nil,List.nil_append] at valid size
    obtain ⟨a,polled,rest⟩ := bound run
    obtain ⟨a',polled',ready,_,first,_⟩ := pollCorrect h slot site finalWord
    obtain rfl := Option.some.inj (polled.symm.trans polled')
    exact (pollKept polled).trans (batchKept ready first finalWord valid size rest)
  | cons xs rest ih =>
    simp only [List.flatten_cons,List.append_assoc] at valid
    have shape : prev ++ payload ((xs::rest).flatten ++ last) =
        (prev ++ payload xs) ++ payload (rest.flatten ++ last) := by
      simp only [List.flatten_cons,List.append_assoc,payload,List.filter_append]
    rw [shape] at size
    have small := word xs (by simp)
    have head : (prev ++ payload xs).length ≤ 1024 := by rw [List.length_append] at size; omega
    have good : ∀ x ∈ xs, x < 256 ∧ x ≠ 10 := fun x hx => valid x (List.mem_append_left _ hx)
    obtain ⟨a,polled,run⟩ := bound run
    obtain ⟨w,drained,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨a',polled',ready,table,first,_⟩ := pollCorrect h slot site small
    obtain rfl := Option.some.inj (polled.symm.trans polled')
    obtain ⟨w',drained',more,carry,_,_⟩ := drainCorrect ready first table small good head
    obtain rfl := Option.some.inj (drained.symm.trans drained')
    have resumed : Ready (pc w 0x42011254) (prev ++ payload xs) 0 :=
      ⟨more.ok,more.base,more.left,more.layout,more.bounded,more.stack,
        ⟨more.device.receiver,more.device.table,more.device.method⟩,
        ⟨more.buf.room,more.buf.len,more.buf.data⟩⟩
    exact (pollKept polled).trans ((drainKept ready first small good head drained).trans
      ((moved w _).trans (ih resumed rfl carry (fun ys hy => word ys (by simp [hy]))
        (fun x hx => valid x (List.mem_append_right _ hx)) size run)))

#print axioms reportsKept
end EmonReceive
