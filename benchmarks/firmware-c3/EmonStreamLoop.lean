import EmonStreamDriver
import EmonStreamAdvance
import EmonStreamParser

/-!
A complete nonpaused EM-D receive batch ending in LF. All byte and chunk
iterations execute on the same board. The read_array model writes the
requested contiguous stack array once per request. The availability count
and bytes returned by the UART, and the logger return, remain external.
-/
namespace EmonStream
open RV2Lean Machine.RiscV EmonBinary
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private theorem readWord {a b : C3.Board} {p : Nat}
    (r : b.regions = a.regions) (mem : ∀ i, i < 4 → C3.byteAt b (p+i) = C3.byteAt a (p+i)) :
    C3.load b p 4 = C3.load a p 4 := by
  simp only [C3.load,C3.mapped,r,show List.range 4 = [0,1,2,3] from rfl,List.mapM_cons,List.mapM_nil,
    mem 0 (by decide),mem 1 (by decide),mem 2 (by decide),mem 3 (by decide)]
  rfl

private theorem readByte {a b : C3.Board} {p : Nat}
    (r : b.regions = a.regions) (mem : C3.byteAt b p = C3.byteAt a p) :
    C3.load b p 1 = C3.load a p 1 := by
  simp only [C3.load,C3.mapped,r,show List.range 1 = [0] from rfl,List.mapM_cons,List.mapM_nil,Nat.add_zero,mem]
  rfl

private theorem moveDevice {a b : C3.Board} (d : Device a)
    (r : b.regions = a.regions)
    (mem : ∀ p, p < line ∨ count+2 ≤ p → C3.byteAt b p = C3.byteAt a p) : Device b := by
  constructor
  · refine (readWord r ?_).trans d.receiver
    intro i hi
    exact mem _ (by unfold line; omega)
  · refine (readWord r ?_).trans d.table
    intro i hi
    exact mem _ (by unfold count obj uart; omega)
  · refine (readWord r ?_).trans d.method
    intro i hi
    exact mem _ (by unfold line obj uartDispatch; omega)

private theorem moveBuffer {a b : C3.Board} {prev : List Nat} (buf : Buffer a prev)
    (r : b.regions = a.regions) (w : b.writes = a.writes) : Buffer b prev := by
  constructor
  · unfold permits C3.mapped; rw [r]; exact buf.room
  · simp only [C3.load,C3.mapped,C3.byteAt,w,r]; exact buf.len
  · intro i hi; simp only [C3.byteAt,w,r]; exact buf.data i hi

abbrev reg (b : C3.Board) (i : Reg) : Nat := read b.cpu i

def loaded (b : C3.Board) (p : Nat) (xs : List Nat) :=
  ∀ i (h : i < xs.length), C3.load b (p+i) 1 = some xs[i]

/-- The caller's 64-byte UART destination must be separate from the
tracked static fields and the virtual method. Either address ordering
relative to the object is supported. The cursor arithmetic below uses
signed addresses in the low half of the 32-bit address space. -/
structure StackLayout (p : Nat) : Prop where
  disjoint : p+64 ≤ obj ∨ uart+4 ≤ p
  tableBelow : uartDispatch+12 ≤ p
  low : p+64 < 2147483648

/-- The selected EM-D stack is above the linked static DRAM range. -/
theorem fixtureStack : 0x3fc9a180 ≤ sp ∧ sp+64 ≤ 0x3fce0000 ∧ StackLayout sp := by
  refine ⟨?_,?_,⟨?_,?_,?_⟩⟩ <;> decide +kernel

private theorem StackLayout.preserve {p q : Nat} (layout : StackLayout p)
    (lo : obj ≤ q) (hi : q < uart+4) : q < p ∨ p+64 ≤ q := by
  have h := layout.disjoint
  omega

private theorem StackLayout.scratch {p q : Nat} (layout : StackLayout p)
    (lo : p ≤ q) (hi : q < p+64) : q < line ∨ count+2 ≤ q := by
  have h := layout.disjoint
  unfold line count obj uart at *
  omega

structure Ready (b : C3.Board) (prev : List Nat) (pending : Nat) : Prop where
  ok : live b
  base : read b.cpu 8 = obj
  left : reg b 20 = pending
  layout : StackLayout (reg b 2)
  bounded : prev.length ≤ 1024
  stack : ∀ i, i < 64 → C3.mapped b (reg b 2+i) 1 true = true
  device : Device b
  buf : Buffer b prev

def bytePC (xs : List Nat) := if xs = [] then 0x42011272 else 0x4201129c

structure Current (b : C3.Board) (prev : List Nat) (pending : Nat) (xs : List Nat) : Prop
    extends Ready b prev pending where
  site : b.cpu.pc = bytePC xs
  start : reg b 2 ≤ reg b 18
  cursor : reg b 18 + xs.length = reg b 21
  stop : reg b 21 ≤ reg b 2+64
  array : loaded b (reg b 18) xs

theorem Current.sample {b prev pending x xs} (h : Current b prev pending (x::xs)) :
    Sample b b x := by
  have low : reg b 18 < 2147483648 := by
    have c := h.cursor
    have s := h.stop
    have r := h.layout.low
    simp only [List.length_cons] at c
    omega
  have limit : reg b 18 < 4294967296 := by omega
  have addrEq : addr b.cpu 18 0 = reg b 18 := by
    change unsigned (signed32 (reg b 18) + 0) = _
    unfold signed32 sext unsigned modulus
    simp only [show (2:Nat)^32 = 4294967296 from rfl, show (2:Nat)^(32-1) = 2147483648 from rfl,
      Nat.mod_eq_of_lt limit,ite_eq_left low,Int.add_zero,Int.ofNat_eq_natCast]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  exact ⟨by simpa [bytePC] using h.site,h.ok,h.base,
    by rw [addrEq]; exact h.array 0 (by simp),fun _ _ => rfl,rfl,rfl⟩

def rawCallback (b : C3.Board) := C3.load b (obj+16) 4

/-- The next virtual slot is needed only for multiple availability reports. -/
def PollSlot (b : C3.Board) :=
  uartDispatch+16 ≤ reg b 2 ∧ C3.load b (uartDispatch+12) 4 = some 0x4201808c

private theorem Current.next {b prev pending x xs} (h : Current b prev pending (x::xs))
    (allowed : x < 256 ∧ x ≠ 10) (bound : (prev ++ payload [x]).length ≤ 1024) :
    ∃ v, (consume b x >>= loopTail) = some v ∧ rawCallback v = rawCallback b ∧ (PollSlot b → PollSlot v) ∧ Current v (prev ++ payload [x]) pending xs := by
  obtain ⟨a,run,site,buf,_,keep⟩ := consumeWithFrame h.buf h.sample allowed bound
  have c := h.cursor
  simp only [List.length_cons] at c
  have s := h.stop
  have r := h.layout.low
  have start := h.start
  obtain ⟨v,done,atNext,ok,base,first,last,left,stack,regions,writes⟩ :=
    loopTailCorrect (p:=reg b 18) (stop:=reg b 21) site keep.ok keep.base buf.len bound keep.first keep.stop (by omega) (by omega)
  have region := regions.trans keep.regions
  have spEq : reg v 2 = reg b 2 := stack.trans keep.stack
  change reg v 18 = reg b 18+1 at first
  change reg v 21 = reg b 21 at last
  change v.cpu.pc = (if reg b 18+1 = reg b 21 then _ else _) at atNext
  have same (p : Nat) (hp : p < line ∨ count+2 ≤ p) : C3.byteAt v p = C3.byteAt b p := by
    simp only [C3.byteAt,writes,regions]
    exact keep.outside _ hp
  have raw : rawCallback v = rawCallback b :=
    readWord region (fun i hi => same _ (by unfold line; omega))
  have poll : PollSlot b → PollSlot v := fun slot =>
    ⟨spEq.symm ▸ slot.1, (readWord region (fun i hi => same _
      (by unfold line obj uartDispatch; omega))).trans slot.2⟩
  refine ⟨v, by rw [run]; exact done, raw, poll, ⟨ok,base,left.trans (keep.pending.trans h.left),
    by rw [spEq]; exact h.layout,bound,?_,
    moveDevice h.device region same,moveBuffer buf regions writes⟩,?_,?_,?_,?_,?_⟩
  · intro i hi
    unfold C3.mapped; rw [region,spEq]; exact h.stack i hi
  · rw [atNext,bytePC]
    have test : reg b 18+1 = reg b 21 ↔ xs = [] := by rw [← List.length_eq_zero_iff]; omega
    simp only [test]
  · rw [first,spEq]; omega
  · rw [first,last]; omega
  · rw [last,spEq]; exact h.stop
  · intro i hi
    rw [first,readByte region (same _ (h.layout.scratch (by omega) (by omega)))]
    have fromArray := h.array (i+1) (by simp; omega)
    rw [show reg b 18+1+i = reg b 18+(i+1) by omega]
    exact fromArray

def walk (b : C3.Board) : List Nat → Option C3.Board
  | [] => some b
  | x::xs => do
    let v ← consume b x >>= loopTail
    walk v xs

theorem walkFramed {b prev pending xs rest}
    (h : Current b prev pending (xs ++ rest))
    (valid : ∀ x ∈ xs, x < 256 ∧ x ≠ 10)
    (bound : (prev ++ payload xs).length ≤ 1024) :
    ∃ v, walk b xs = some v ∧ rawCallback v = rawCallback b ∧ (PollSlot b → PollSlot v) ∧ Current v (prev ++ payload xs) pending rest := by
  induction xs generalizing b prev with
  | nil => exact ⟨b,rfl,rfl,id,by simpa [payload] using h⟩
  | cons x xs ih =>
    have eq : prev ++ payload (x::xs) = (prev ++ payload [x]) ++ payload xs := by
      rw [List.append_assoc]
      exact congrArg (prev ++ ·) (List.filter_append (l₁ := [x]) (l₂ := xs))
    rw [eq] at bound ⊢
    obtain ⟨a,step,raw,poll,more⟩ := h.next (valid x (by simp)) (by rw [List.length_append] at bound; omega)
    obtain ⟨v,done,callback,slot,out⟩ := ih more (fun y hy => valid y (by simp [hy])) bound
    exact ⟨v,by rw [walk,step]; exact done,callback.trans raw,slot ∘ poll,out⟩

theorem walkCorrect {b prev pending xs rest}
    (h : Current b prev pending (xs ++ rest))
    (valid : ∀ x ∈ xs, x < 256 ∧ x ≠ 10)
    (bound : (prev ++ payload xs).length ≤ 1024) :
    ∃ v, walk b xs = some v ∧ rawCallback v = rawCallback b ∧ Current v (prev ++ payload xs) pending rest := by
  obtain ⟨v,run,raw,_,out⟩ := walkFramed h valid bound
  exact ⟨v,run,raw,out⟩

private def upload (p : Nat) : List Nat → List (Nat × Byte)
  | [] => []
  | x::xs => (p,C3.tx x) :: upload (p+1) xs

private theorem uploadOut {p q : Nat} {xs : List Nat} {w : List (Nat × Byte)}
    (h : q < p ∨ p+xs.length ≤ q) :
    (upload p xs ++ w).lookup q = w.lookup q := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at h
    have ne : (q == p) = false := by rw [beq_eq_false_iff_ne]; omega
    simp only [upload,List.cons_append,List.lookup_cons,ne]
    exact ih (by omega)

private theorem uploadIn {p i : Nat} {xs : List Nat} {w : List (Nat × Byte)}
    (h : i < xs.length) :
    (upload p xs ++ w).lookup (p+i) = some (C3.tx xs[i]) := by
  induction xs generalizing p i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp [upload]
    | succ i =>
      have ne : (p+i.succ == p) = false := by rw [beq_eq_false_iff_ne]; omega
      simp only [upload,List.cons_append,List.lookup_cons,ne]
      rw [show p+i.succ = p+1+i by omega]
      exact ih (by simp at h; exact h)

private theorem afterUpload {b v : C3.Board} {xs prev : List Nat} {n : Nat}
    (h : Ready b prev n) (size : xs.length ≤ 64)
    (valid : ∀ x ∈ xs, x < 256)
    (r : v.regions = b.regions) (w : v.writes = upload (reg b 2) xs ++ b.writes) :
    rawCallback v = rawCallback b ∧ Device v ∧ Buffer v prev ∧ loaded v (reg b 2) xs := by
  have low := h.layout.tableBelow
  have same (q : Nat) (outside : q < reg b 2 ∨ reg b 2+xs.length ≤ q) :
      C3.byteAt v q = C3.byteAt b q := by
    simp only [C3.byteAt,w,r,uploadOut outside]
  have fields (q : Nat) (lo : obj ≤ q) (hi : q < uart+4) :
      C3.byteAt v q = C3.byteAt b q := by
    have d := h.layout.preserve lo hi
    exact same _ (by omega)
  have span : obj+0x424 ≤ uart := by decide
  refine ⟨readWord r (fun i hi => fields _ (by omega) (by omega)),
    ⟨(readWord r ?_).trans h.device.receiver,(readWord r ?_).trans h.device.table,
    (readWord r ?_).trans h.device.method⟩,⟨?_,?_,?_⟩,?_⟩
  · intro i hi; exact fields _ (by omega) (by omega)
  · intro i hi; exact fields _ (by omega) (by omega)
  · intro i hi; exact same _ (by omega)
  · unfold permits C3.mapped; rw [r]; exact h.buf.room
  · have countEq : C3.load v count 2 = C3.load b count 2 := by
      simp only [C3.load,C3.mapped,r,show List.range 2 = [0,1] from rfl,List.mapM_cons,
        fields (count+0) (by decide) (by decide),fields (count+1) (by decide) (by decide)]
      rfl
    exact countEq.trans h.buf.len
  · intro i hi
    have bound := h.bounded
    exact (fields _ (by unfold line; omega) (by unfold line; omega)).trans (h.buf.data _ hi)
  · intro i hi
    have map : C3.mapped v (reg b 2+i) 1 false = true := by
      have m := h.stack i (by omega)
      simp [C3.mapped,r,List.any_eq_true] at m ⊢
      obtain ⟨hm,d,hd,hs,_⟩ := m
      exact ⟨hm,d,hd,hs⟩
    have present : C3.byteAt v (reg b 2+i) = some (C3.tx xs[i]) := by
      simp only [C3.byteAt,w,uploadIn hi]; rfl
    have tiny := valid xs[i] (List.getElem_mem _)
    simp [C3.load,map,show List.range 1 = [0] from rfl,present,guard,C3.tx,Nat.mod_eq_of_lt tiny]

/-- A successful UART call. The length and destination must come from
the argument registers, and execution resumes through the linked call. -/
def arrayModel (b : C3.Board) (xs : List Nat) : Option C3.Board := do
  guard (reg b 10 == uart && reg b 12 == xs.length)
  let ret ← resume 0x420181ba 1 b
  return {ret with writes := upload (reg b 11) xs ++ b.writes}

def requestArray (b : C3.Board) (xs : List Nat) : Option C3.Board := do
  let call ← cap b (reg b 20) >>= fun s => C3.run EmonStreamWindows.receive s (List.replicate 6 .run)
  let back ← arrayModel call xs
  C3.run EmonStreamWindows.receive back [.run,.run] >>= fun d =>
    C3.run EmonStreamWindows.receive d [.run,.run,.run]

theorem requestArrayFramed {b prev n} {xs : List Nat} (h : Ready b prev n)
    (site : b.cpu.pc = 0x42011272)
    (pos : 0 < n) (word : n < modulus)
    (len : xs.length = min n 64) (valid : ∀ x ∈ xs, x < 256) :
    ∃ v, requestArray b xs = some v ∧ rawCallback v = rawCallback b ∧ (PollSlot b → PollSlot v) ∧ Current v prev (n-min n 64) xs := by
  obtain ⟨call,run,target,link,recv,dest,spReg,baseReg,size,old,chosen,ok,regC,wC⟩ :=
    readArrayRequest b n site h.ok h.left (by omega) h.base h.device
  let back := {put call 0x4201128e 10 1 with writes := upload (reg b 2) xs ++ call.writes}
  have reply : arrayModel call xs = some back := by
    simp [arrayModel,reg,recv,size,←len,dest,resume,target,link,guard,put,back]
  have high := h.layout.low
  obtain ⟨v,done,first,liveV,baseV,stackV,ptr,stop,remaining,r,w⟩ :=
    readArrayReturn back n (reg b 2) (by unfold modulus; omega) rfl ok baseReg spReg old
      chosen pos word (by change (1:Nat) ≠ 0; decide)
  have regions := r.trans regC
  have writes : v.writes = upload (reg b 2) xs ++ b.writes := by
    rw [w]; change upload (reg b 2) xs ++ call.writes = _; rw [wC]
  obtain ⟨raw,dev,buf,arr⟩ := afterUpload h (by rw [len]; omega) valid regions writes
  have stack : reg v 2 = reg b 2 := by
    exact stackV
  change reg v 18 = reg b 2 at ptr
  change reg v 21 = reg b 2 + min n 64 at stop
  have poll : PollSlot b → PollSlot v := by
    intro slot
    refine ⟨by rw [stack]; exact slot.1,(readWord regions ?_).trans slot.2⟩
    intro i hi
    have low := slot.1
    have away : uartDispatch+12+i < reg b 2 ∨ reg b 2+xs.length ≤ uartDispatch+12+i := by omega
    simp only [C3.byteAt,writes,regions,uploadOut away]
  refine ⟨v,?_,raw,poll,⟨liveV,baseV,remaining,by rw [stack]; exact h.layout,
    h.bounded,?_,dev,buf⟩,?_,?_,?_,?_,?_⟩
  · have nEq : reg b 20 = n := h.left
    unfold requestArray; rw [nEq,run]
    simp only [Option.bind_eq_bind,Option.bind_some,reply]
    exact done
  · intro i hi; unfold C3.mapped; rw [regions,stack]; exact h.stack i hi
  · have ne : xs ≠ [] := by rw [← List.length_pos_iff]; omega
    simpa [bytePC,ne] using first
  · rw [ptr,stack]; exact Nat.le_refl _
  · rw [ptr,stop,len]
  · rw [stop,stack]; omega
  · rw [ptr]; exact arr

theorem requestArrayCorrect {b prev n} {xs : List Nat} (h : Ready b prev n)
    (site : b.cpu.pc = 0x42011272)
    (pos : 0 < n) (word : n < modulus)
    (len : xs.length = min n 64) (valid : ∀ x ∈ xs, x < 256) :
    ∃ v, requestArray b xs = some v ∧ rawCallback v = rawCallback b ∧ Current v prev (n-min n 64) xs := by
  obtain ⟨v,run,raw,_,out⟩ := requestArrayFramed h site pos word len valid
  exact ⟨v,run,raw,out⟩

private theorem finishRaw {b v prev pending} (h : Current b prev pending [10])
    (bound : prev.length ≤ 1024) (path : finish b = some v) :
    rawCallback v = rawCallback b := by
  obtain ⟨mid,run,site,ok,base,rn,_,writes,regions,_⟩ :=
    select b prev.length 10 h.site h.ok h.base h.buf.len h.sample.stack bound (by decide)
  have buf := moveBuffer h.buf regions writes
  obtain ⟨out,hr,_,_,_,_,_,frame,w⟩ := endLine mid prev.length site ok base rn bound
    (buf.room.2 _ bound) buf.room.1
  have done : finish b = some out := by
    change C3.run EmonStreamWindows.ingest b (List.replicate 8 .run) = some mid at run
    unfold finish; rw [run]; exact hr
  obtain rfl := Option.some.inj (path.symm.trans done)
  apply readWord (frame.trans regions)
  intro i hi
  have ne : (obj+16+i == line+prev.length) = false := by
    rw [beq_eq_false_iff_ne]; unfold line; omega
  have lo : (obj+16+i == count) = false := by
    rw [beq_eq_false_iff_ne]; unfold count; omega
  have high : (obj+16+i == count+1) = false := by
    rw [beq_eq_false_iff_ne]; unfold count; omega
  simp [C3.byteAt,w,writes,frame,regions,newWrites,show List.range 1 = [0] from rfl,
    show List.range 2 = [0,1] from rfl,List.lookup_cons,ne,lo,high]

/-- A single reported availability of xs.length + 1 bytes, ending with
LF. The request lengths and number of iterations follow from the code.
walk uses the linked cursor test even at the last byte of a full chunk. -/
def receiveBatch (b : C3.Board) (xs : List Nat) : Option C3.Board :=
  if xs.length < 64 then do
    let a ← requestArray b (xs ++ [10])
    let v ← walk a xs
    finish v
  else do
    let a ← requestArray b (xs.take 64)
    let v ← walk a (xs.take 64)
    receiveBatch v (xs.drop 64)
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

theorem batchCorrect {b prev} {xs : List Nat}
    (h : Ready b prev (xs.length+1)) (site : b.cpu.pc = 0x42011272)
    (word : xs.length+1 < modulus) (valid : ∀ x ∈ xs, x < 256 ∧ x ≠ 10)
    (bound : (prev ++ payload xs).length ≤ 1024) :
    ∃ v, receiveBatch b xs = some v ∧ Complete v (prev ++ payload xs) ∧
      rawCallback v = rawCallback b := by
  rw [receiveBatch]
  split
  · rename_i small
    have legal : ∀ x ∈ xs ++ [10], x < 256 := by
      intro x member
      simp only [List.mem_append,List.mem_singleton] at member
      rcases member with hx|rfl
      · exact (valid x hx).1
      · decide
    obtain ⟨a,first,callRaw,now⟩ := requestArrayCorrect h site (by omega) word
      (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) legal
    obtain ⟨v,run,walkRaw,lf⟩ := walkCorrect now valid bound
    obtain ⟨final,done,post⟩ := finishCorrect lf.buf lf.sample bound
    exact ⟨final,by simp [first,run,done],post,
      (finishRaw lf bound done).trans (walkRaw.trans callRaw)⟩
  · rename_i large
    have allowed : ∀ x ∈ xs.take 64, x < 256 ∧ x ≠ 10 :=
      fun x hx => valid x (List.mem_of_mem_take hx)
    have shape : prev ++ payload xs = (prev ++ payload (xs.take 64)) ++ payload (xs.drop 64) := by
      rw [List.append_assoc]
      unfold payload
      rw [← List.filter_append,List.take_append_drop]
    rw [shape] at bound ⊢
    obtain ⟨a,first,callRaw,now⟩ := requestArrayCorrect h site (by omega) word
      (show (xs.take 64).length = _ by rw [List.length_take]; omega)
      (fun x hx => (allowed x hx).1)
    obtain ⟨v,run,walkRaw,more⟩ := walkCorrect (b:=a) (prev:=prev) (pending:=xs.length+1-min (xs.length+1) 64) (rest:=[]) (by rw [List.append_nil]; exact now) allowed
      (by rw [List.length_append] at bound; omega)
    have remaining : xs.length+1-min (xs.length+1) 64 = (xs.drop 64).length+1 := by
      rw [List.length_drop]; omega
    rw [remaining] at more
    obtain ⟨final,done,post,raw⟩ := batchCorrect (xs:=xs.drop 64) more.toReady more.site
      (by rw [List.length_drop]; omega) (fun y hy => valid y (List.mem_of_mem_drop hy)) bound
    exact ⟨final,by simp [first,run,done],post,raw.trans (walkRaw.trans callRaw)⟩
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

theorem batchToJSON {b} {xs tail : List Nat}
    (h : Ready b [] (xs.length+1)) (site : b.cpu.pc = 0x42011272)
    (word : xs.length+1 < modulus) (valid : Eligible xs) (json : payload xs = 123::tail)
    (noneRegistered : C3.load b (obj+16) 4 = some 0) :
    ∃ final, receiveBatch b xs = some final ∧ Complete final (123::tail) ∧
      ∃ v, toJSON final = some v ∧ v.cpu.pc = 0x42010ef0 ∧ read v.cpu 1 = 0x42011320 ∧
          read v.cpu 10 = obj ∧ read v.cpu 11 = line ∧ read v.cpu 12 = (123::tail).length ∧
          bytes v (123::tail) ∧ C3.byteAt v (line+(123::tail).length) = some (C3.tx 0) := by
  obtain ⟨final,done,complete,raw⟩ := batchCorrect h site word valid.regular (by simpa using valid.bounded)
  rw [List.nil_append,json] at complete
  exact ⟨final,done,complete,jsonEntry complete (raw.trans noneRegistered)⟩

/-- A model at the availability check, with dynamic stack, static fields
and three explicit device bindings. The table entry is a fixture for the
virtual read_array method. This model makes no boot or allocation claim. -/
def batchFixture (pending : Nat) : C3.Board :=
  { cpu := {pc := 0x42011272, memory := [], regs := fun r =>
      if r = 2 then sp else if r = 8 then obj else if r = 20 then pending else 0}
    regions := [⟨⟨sp,64,true⟩,""⟩, ⟨⟨line,1025,true⟩,""⟩, ⟨⟨count,2,true⟩,""⟩,
      ⟨⟨obj+8,4,true⟩,"d852c93f"⟩, ⟨⟨obj+16,4,true⟩,""⟩,
      ⟨⟨uart,4,true⟩,"10340c3c"⟩, ⟨⟨uartDispatch+8,8,false⟩,"ba8101428c800142"⟩] }

private theorem mappedCell {b : C3.Board} {p n i : Nat}
    (region : (⟨⟨p,n,true⟩,""⟩ : DataSegment) ∈ b.regions)
    (bound : p+n ≤ modulus) (hi : i < n) : C3.mapped b (p+i) 1 true = true := by
  simp only [C3.mapped,Bool.and_eq_true,List.any_eq_true]
  refine ⟨by simp; omega,_,region,?_⟩
  simp [bound,show p+i+1 ≤ p+n by omega]

/-- Nonvacuity for all word-sized counts. The concrete stack lies above
the UART, the static line storage and the heap start, and satisfies every
precondition for receiveBatch and its JSON-entry corollary. -/
theorem batchFixtureReady {n : Nat} (word : n < modulus) :
    Ready (batchFixture n) [] n ∧ (batchFixture n).cpu.pc = 0x42011272 ∧
      rawCallback (batchFixture n) = some 0 ∧ uart+4 ≤ reg (batchFixture n) 2 := by
  refine ⟨⟨rfl,rfl,?_,fixtureStack.2.2,by decide,?_,⟨rfl,rfl,rfl⟩,
      ⟨⟨rfl,?_⟩,rfl,?_⟩⟩,rfl,rfl,?_⟩
  · change mask n = n; exact Nat.mod_eq_of_lt word
  · intro i hi
    change C3.mapped (batchFixture n) (sp+i) 1 true = true
    exact mappedCell (p:=sp) (n:=64) (by simp [batchFixture]) (by decide) hi
  · intro i hi
    exact mappedCell (p:=line) (n:=1025) (by simp [batchFixture]) (by decide) (by omega)
  · intro i hi; simp at hi
  · change uart+4 ≤ sp; decide

/-- Instantiate the complete path without an implicit board hypothesis. -/
theorem batchFixtureToJSON {xs tail : List Nat}
    (word : xs.length+1 < modulus) (valid : Eligible xs) (json : payload xs = 123::tail) :
    ∃ final, receiveBatch (batchFixture (xs.length+1)) xs = some final ∧
      Complete final (123::tail) ∧
      ∃ v, toJSON final = some v ∧ v.cpu.pc = 0x42010ef0 ∧ read v.cpu 1 = 0x42011320 ∧
        read v.cpu 10 = obj ∧ read v.cpu 11 = line ∧ read v.cpu 12 = (123::tail).length ∧
        bytes v (123::tail) ∧ C3.byteAt v (line+(123::tail).length) = some (C3.tx 0) := by
  obtain ⟨ready,site,raw,_⟩ := batchFixtureReady word
  exact batchToJSON ready site word valid json raw

#print axioms batchFixtureToJSON
#print axioms batchFixtureReady
#print axioms batchCorrect
#print axioms batchToJSON
end EmonStream
