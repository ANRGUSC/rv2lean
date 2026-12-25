import EmonDispatch
import EmonReceiveFrame

/-!
Consecutive EM-D observations on one machine state. The second MSG line is
assembled by the linked receive loop from arbitrary availability reports,
and the handler runs on the board that loop leaves. The previous counter is
the word stored by the first handler. It is carried through reception and
dispatch by proof, not reloaded into a new fixture.

One interval between the observations remains a premise, Resumes. It starts
after the counter store at 0x4201105e and ends at the next availability call
at 0x42011254. It contains the handler's epilogue, the rest of the line loop
and the scheduler. EmonLoopReentry runs the linked code of that interval and
keeps only a condition between calls of loop(). The logger, the JSON handler, the UART and the ROM are
external contracts, listed in Environment.
-/
namespace EmonContinuity
open RV2Lean Machine.RiscV EmonStream EmonDispatch EmonReceive
open EmonRestartCPU (Path Point)
open EmonRestartScan (Bytes)
open EmonRestartLedger (digits decimal)
open EmonRestartPrefix (width)
open EmonTimer (Refresh Registered Service Command)
open EmonBinary (obj uart line)
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- The component with its line buffer, the UART pointer and the DROM
constants. Contracts say nothing about any other address. -/
def Tracked (p n : Nat) := (obj ≤ p ∧ p+n ≤ uart+4) ∨ (0x3c0b4e8c ≤ p ∧ p+n ≤ 0x3c0c3420)

/-- A returning call that obeys the calling convention for the registers the
loop still uses, and leaves the tracked memory alone. Caller-save registers
and all untracked memory may change. -/
structure Returned (b c : C3.Board) : Prop where
  resume : Point c (read b.cpu 1)
  stack : read c.cpu 2 = read b.cpu 2
  component : read c.cpu 8 = read b.cpu 8
  length : read c.cpu 9 = read b.cpu 9
  pointer : read c.cpu 19 = read b.cpu 19
  regions : c.regions = b.regions
  memory : ∀ p n, Tracked p n → C3.load c p n = C3.load b p n

structure Environment where
  calls : EmonTimer.ABI
  log : C3.Board → C3.Board
  json : C3.Board → C3.Board
  logged : ∀ {b}, Point b 0x4200f380 → read b.cpu 1 = 0x42011306 → Returned b (log b)
  parsed : ∀ {b}, Point b 0x42010ef0 → read b.cpu 1 = 0x42011320 → read b.cpu 10 = obj →
    read b.cpu 11 = line → Returned b (json b)

/-- The loop at an availability call with an empty line buffer. -/
structure Poll (b : C3.Board) (top pending : Nat) : Prop where
  ready : Ready b [] pending
  site : b.cpu.pc = 0x42011254
  slot : C3.load b (uartDispatch+12) 4 = some 0x4201808c
  stack : read b.cpu 2 = top
  config : Config b top
  unhooked : C3.load b (obj+16) 4 = some 0
  buffer : C3.mapped b line 4 false = true

/-- What an observation keeps from the start of its reception. -/
structure Carried (b d : C3.Board) : Prop where
  regions : d.regions = b.regions
  component : ∀ p n, obj ≤ p → p+n ≤ line → C3.load d p n = C3.load b p n
  device : C3.load d uart 4 = C3.load b uart 4
  constants : ∀ p n, 0x3c0b4e8c ≤ p → p+n ≤ 0x3c0c3420 → C3.load d p n = C3.load b p n
  cleared : C3.load d count 2 = some 0

/-- The prefix bytes, MSG: or {"MSG": -/
def prefixBytes : Bool → List Nat
  | false => [77,83,71,58]
  | true => [123,34,77,83,71,34,58]

theorem prefixWidth (json : Bool) : (prefixBytes json).length = width json := by cases json <;> rfl

/-- The instructions from the dispatch site into the JSON handler. They set only
argument, temporary and link registers. -/
structure Handed (b c : C3.Board) : Prop where
  link : read c.cpu 1 = 0x42011320
  receiver : read c.cpu 10 = obj
  pointer : read c.cpu 11 = line
  regs : ∀ r ∈ ([2,8,9,18,19,20,21,22,23,24,25,26,27] : List Reg), read c.cpu r = read b.cpu r
  regions : c.regions = b.regions
  writes : c.writes = b.writes

/-- An execution from the availability call to dispatch. Each stage is a
successful run of linked instructions or a call in the environment. -/
def Arrival (env : Environment) (b : C3.Board) (batches : List (List Nat)) (last : List Nat)
    (json : Bool) (d : C3.Board) : Prop :=
  ∃ full call back, reports b last batches = some full ∧
    C3.run EmonStreamWindows.ingest full (List.replicate 11 .run) = some call ∧
    C3.run EmonStreamWindows.ingest (env.log call) [.run,.run] = some back ∧
    match json with
    | false => d = back
    | true => ∃ entry, Path back entry ∧ Point entry 0x42010ef0 ∧ Handed back entry ∧
        d = env.json entry

/-- The state at dispatch in terms of the received line. -/
structure Arrived (b d : C3.Board) (top : Nat) (json : Bool) (bs : List Nat) : Prop where
  site : Site d top json (width json + bs.length)
  config : Config d top
  head : Head d json
  input : Bytes d (line+width json) bs
  carried : Carried b d

private theorem toBytes {b : C3.Board} {p : Nat} {xs : List Nat}
    (h : ∀ i (hi : i < xs.length), xs[i] < 256 ∧ C3.load b (p+i) 1 = some xs[i]) : Bytes b p xs := by
  induction xs generalizing p with
  | nil => exact trivial
  | cons x xs ih =>
    have first := h 0 (by simp)
    refine ⟨first.1,first.2,ih fun i hi => ?_⟩
    have next := h (i+1) (by simp; omega)
    rwa [show p+(i+1) = p+1+i by omega] at next

private theorem readable {b : C3.Board} {p n : Nat} (h : C3.mapped b p n true = true) :
    C3.mapped b p n false = true := by
  simp [C3.mapped,List.any_eq_true] at h ⊢
  obtain ⟨a,d,hd,hs,_⟩ := h
  exact ⟨a,d,hd,hs⟩

/-- The assembled line as loads, from the bytes left by the linked stores. -/
private theorem lineLoads {v : C3.Board} {xs : List Nat} (h : Complete v xs)
    (small : ∀ x ∈ xs, x < 256) (size : xs.length ≤ 1024) (i : Nat) (hi : i < xs.length) :
    C3.load v (line+i) 1 = some xs[i] :=
  FirmwareBytes.single (readable (h.cleared.room.2 i (by omega))) (small _ (List.getElem_mem _))
    (h.data i hi)

private theorem firstWord {v : C3.Board} {xs : List Nat} (h : Complete v xs)
    (map : C3.mapped v line 4 false = true) (w x y z : Nat) (rest : List Nat)
    (shape : xs = w::x::y::z::rest) :
    C3.load v line 4 = some (w%256 + (x%256*256 + (y%256*65536 + z%256*16777216))) := by
  subst shape
  apply FirmwareBytes.four map
  intro i n hn
  match i with
  | 0 => obtain rfl := Option.some.inj hn; exact h.data 0 (by simp)
  | 1 => obtain rfl := Option.some.inj hn; exact h.data 1 (by simp)
  | 2 => obtain rfl := Option.some.inj hn; exact h.data 2 (by simp)
  | 3 => obtain rfl := Option.some.inj hn; exact h.data 3 (by simp)
  | i+4 => simp at hn

private theorem afterLog {full call : C3.Board} {xs : List Nat} (env : Environment)
    (done : Complete full xs) (nonempty : xs.length ≠ 0)
    (unhooked : C3.load full (obj+16) 4 = some 0)
    (run : C3.run EmonStreamWindows.ingest full (List.replicate 11 .run) = some call) :
    ∃ back, C3.run EmonStreamWindows.ingest (env.log call) [.run,.run] = some back ∧
      Point back 0x4201130a ∧ read back.cpu 2 = read full.cpu 2 ∧ read back.cpu 8 = obj ∧
      read back.cpu 9 = xs.length ∧ read back.cpu 19 = line ∧ back.regions = full.regions ∧
      ∀ p n, Tracked p n → C3.load back p n = C3.load full p n := by
  obtain ⟨call',run',site,link,base,n,ptr,ok,regions,writes⟩ := reachesLog done nonempty
  obtain rfl := Option.some.inj (run.symm.trans run')
  have sp := (run_fixed ingestFixed 11 run).2
  have r := env.logged (b:=call) ⟨site,ok⟩ link
  have pcr := r.resume.site
  have okr := r.resume.ready
  rw [link] at pcr
  have keep (p n : Nat) (t : Tracked p n) : C3.load (env.log call) p n = C3.load full p n :=
    (r.memory p n t).trans (EmonRestartReading.equalLoad regions writes p n)
  let a := env.log call
  let c := ld a 0x42011308 15 (obj+16) 4 0
  let d := pc c 0x4201130a
  have base' : read a.cpu 8 = obj := r.component.trans base
  have sc : C3.step EmonStreamWindows.ingest a .run = some c := by
    rw [decoded EmonStreamWindows.ingest a 0x42011306 2 (.lw 15 8 16) pcr okr
      (by decide +kernel) (by decide +kernel)]
    have addrEq : addr a.cpu 8 16 = obj+16 := by rw [addr,base']; rfl
    have load : C3.load a (obj+16) 4 = some 0 :=
      (keep _ _ (.inl (by decide))).trans unhooked
    simp only [C3.execute,C3.readMem,addrEq,load]
    change some (ld a (mask (a.cpu.pc+2)) 15 (obj+16) 4 0) = _
    rw [pcr]; rfl
  have sd : C3.step EmonStreamWindows.ingest c .run = some d := by
    rw [decoded EmonStreamWindows.ingest c 0x42011308 2 (.bne 15 0 124) rfl okr
      (by decide +kernel) (by decide +kernel)]
    rfl
  refine ⟨d,?_,⟨rfl,okr⟩,r.stack.trans sp,base',r.length.trans n,r.pointer.trans ptr,
    r.regions.trans regions,keep⟩
  simp [C3.run,List.foldlM,a,sc,sd]

/-- The JSON branch of the caller, on the board the logger returned. -/
private theorem jsonCall {b : C3.Board} {top n : Nat} (at' : Point b 0x4201130a)
    (sp : read b.cpu 2 = top) (base : read b.cpu 8 = obj) (len : read b.cpu 9 = n)
    (ptr : read b.cpu 19 = line) (brace : C3.load b line 1 = some 123) :
    ∃ c, Path b c ∧ Point c 0x42010ef0 ∧ read c.cpu 1 = 0x42011320 ∧ read c.cpu 10 = obj ∧
      read c.cpu 11 = line ∧ read c.cpu 2 = top ∧ read c.cpu 8 = obj ∧ read c.cpu 9 = n ∧
      read c.cpu 19 = line ∧ c.regions = b.regions ∧ c.writes = b.writes ∧ Handed b c := by
  have ok := at'.ready
  let c1 := EmonRestartCPU.get b 14 123 line 1 0x4201130e
  let c2 := EmonRestartCPU.reg c1 15 123 0x42011312
  let c3 := EmonRestartCPU.atPC c2 0x42011316
  let c4 := EmonRestartCPU.reg c3 12 n 0x42011318
  let c5 := EmonRestartCPU.reg c4 11 line 0x4201131a
  let c6 := EmonRestartCPU.reg c5 10 obj 0x4201131c
  let c7 := EmonRestartCPU.reg c6 1 0x42011320 0x42010ef0
  have p1 : Path b c1 := EmonRestartCPU.go at' .parser 4 (.lbu 14 19 0)
    (by decide +kernel) (by decide +kernel)
    (EmonRestartCPU.loadOne (EmonRestartCPU.addrZero ptr (by decide)) brace (by rw [at'.site]; rfl))
  have p2 : Path c1 c2 := EmonRestartCPU.go (b:=c1) (pc:=0x4201130e) ⟨rfl,ok⟩ .parser 4 (.addi 15 0 123)
    (by decide +kernel) (by decide +kernel) (EmonTimer.plus (b:=c1) rfl rfl)
  have p3 : Path c2 c3 := EmonRestartCPU.go (b:=c2) (pc:=0x42011312) ⟨rfl,ok⟩ .parser 4 (.bne 14 15 14)
    (by decide +kernel) (by decide +kernel) rfl
  have p4 : Path c3 c4 := EmonRestartCPU.go (b:=c3) (pc:=0x42011316) ⟨rfl,ok⟩ .parser 2 (.add 12 0 9)
    (by decide +kernel) (by decide +kernel) (EmonRestartCall.mv (b:=c3) at'.clean len rfl)
  have p5 : Path c4 c5 := EmonRestartCPU.go (b:=c4) (pc:=0x42011318) ⟨rfl,ok⟩ .parser 2 (.add 11 0 19)
    (by decide +kernel) (by decide +kernel) (EmonRestartCall.mv (b:=c4) at'.clean ptr rfl)
  have p6 : Path c5 c6 := EmonRestartCPU.go (b:=c5) (pc:=0x4201131a) ⟨rfl,ok⟩ .parser 2 (.add 10 0 8)
    (by decide +kernel) (by decide +kernel) (EmonRestartCall.mv (b:=c5) at'.clean base rfl)
  have p7 : Path c6 c7 := EmonRestartCPU.go (b:=c6) (pc:=0x4201131c) ⟨rfl,ok⟩ .parser 4 (.jal 1 (-1068))
    (by decide +kernel) (by decide +kernel) (by
      simp only [C3.execute,C.execute,C.jumpTo,show c6.cpu.pc = 0x4201131c from rfl,
        show unsigned (Int.ofNat 0x4201131c + (-1068)) = 0x42010ef0 by decide +kernel,
        show (0x42010ef0:Nat) % 2 = 0 by decide,ite_true,Option.map_some]
      rfl)
  exact ⟨c7,.seq p1 (.seq p2 (.seq p3 (.seq p4 (.seq p5 (.seq p6 p7))))),⟨rfl,ok⟩,
    rfl,rfl,rfl,sp,base,len,ptr,rfl,rfl,rfl,rfl,rfl,(by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl),rfl,rfl⟩

private theorem prefixSmall (json : Bool) : ∀ x ∈ prefixBytes json, x < 256 := by
  cases json <;> decide

/-- The loop at an availability call with the bytes prev already assembled. -/
structure PollAt (b : C3.Board) (prev : List Nat) (top pending : Nat) : Prop where
  ready : Ready b prev pending
  site : b.cpu.pc = 0x42011254
  slot : C3.load b (uartDispatch+12) 4 = some 0x4201808c
  stack : read b.cpu 2 = top
  config : Config b top
  unhooked : C3.load b (obj+16) 4 = some 0
  buffer : C3.mapped b line 4 false = true

/-- Reception of any supported line under any sequence of availability
reports reaches the dispatch site with the exact line. The counter and the
rest of the component are those of the starting board. The first bytes of
the line may have been assembled before this board. -/
theorem observeFrom {b : C3.Board} {prev : List Nat} {top pending : Nat} (env : Environment)
    (s : Stack top) (start : PollAt b prev top pending) (json : Bool) (bs : List Nat)
    (batches : List (List Nat)) (last : List Nat)
    (word : ∀ xs ∈ batches, xs.length < modulus) (finalWord : last.length+1 < modulus)
    (old : ∀ x ∈ prev, x < 256) (regular : ∀ x ∈ batches.flatten ++ last, x < 256 ∧ x ≠ 10)
    (fits : width json + bs.length ≤ 1024)
    (text : prev ++ payload (batches.flatten ++ last) = prefixBytes json ++ bs) :
    ∃ d, Arrival env b batches last json d ∧ Arrived b d top json bs := by
  have hi := s.below
  have lo := s.above
  have o : obj = 0x3fc94e98 := rfl
  have u : uart = 0x3fc952d8 := rfl
  have ln : line = 0x3fc94eb8 := rfl
  have cn : count = 0x3fc952ba := rfl
  have dn : uartDispatch = 0x3c0c3410 := rfl
  have spb : reg b 2 = top := start.stack
  have slot : PollSlot b := ⟨by rw [spb]; omega,start.slot⟩
  let xs := prefixBytes json ++ bs
  have size : xs.length ≤ 1024 := by
    change (prefixBytes json ++ bs).length ≤ 1024
    rw [List.length_append,prefixWidth]; exact fits
  have small : ∀ x ∈ xs, x < 256 := by
    intro x hx
    have : x ∈ prev ++ payload (batches.flatten ++ last) := by rw [text]; exact hx
    rcases List.mem_append.mp this with h|h
    · exact old x h
    · exact (regular x (List.mem_filter.mp h).1).1
  have nonempty : xs.length ≠ 0 := by
    change (prefixBytes json ++ bs).length ≠ 0
    rw [List.length_append,prefixWidth]; cases json <;> simp [width] <;> omega
  have total : xs.length = width json + bs.length := by
    change (prefixBytes json ++ bs).length = _
    rw [List.length_append,prefixWidth]
  obtain ⟨full,run,done,raw⟩ := reportsCorrect batches start.ready start.site slot word finalWord
    regular (by rw [text]; exact size)
  have kept := reportsKept batches start.ready start.site slot word finalWord regular
    (by rw [text]; exact size) run
  rw [text] at done
  change Complete full xs at done
  have free (p n : Nat) (h : (p+n ≤ line ∨ count+2 ≤ p) ∧ (p+n ≤ top ∨ top+64 ≤ p)) :
      C3.load full p n = C3.load b p n :=
    kept.load fun i hi => by rw [spb]; unfold Free; omega
  have unhooked : C3.load full (obj+16) 4 = some 0 := raw.trans start.unhooked
  obtain ⟨call,ask,_⟩ := reachesLog done nonempty
  obtain ⟨back,resumed,atSite,sp,base,len,ptr,regions,keep⟩ := afterLog env done nonempty unhooked ask
  have spBack : read back.cpu 2 = top := sp.trans (kept.stack.trans spb)
  -- The line, seen from the dispatch board.
  have loads (i : Nat) (hi : i < xs.length) : C3.load back (line+i) 1 = some xs[i] :=
    (keep _ _ (.inl (by omega))).trans (lineLoads done small size i hi)
  have map : C3.mapped full line 4 false = true :=
    (mappedSame kept.regions _ _ _).trans start.buffer
  have carriedBack : Carried b back := by
    refine ⟨regions.trans kept.regions,?_,?_,?_,?_⟩
    · intro p n h k; exact (keep _ _ (.inl (by omega))).trans (free _ _ (by omega))
    · exact (keep _ _ (.inl (by omega))).trans (free _ _ (by omega))
    · intro p n h k; exact (keep _ _ (.inr ⟨h,k⟩)).trans (free _ _ (by omega))
    · exact (keep _ _ (.inl (by omega))).trans done.cleared.len
  have configured {d : C3.Board} (c : Carried b d) : Config d top :=
    start.config.keep c.regions (fun p n h k => c.component p n (by omega) (by omega))
      c.device c.constants
  have inputs {d : C3.Board} (all : ∀ i (hi : i < xs.length), C3.load d (line+i) 1 = some xs[i]) :
      Bytes d (line+width json) bs := by
    apply toBytes
    intro i hi
    have w := prefixWidth json
    have inside : width json+i < xs.length := by omega
    have value : xs[width json+i] = bs[i] := by
      change (prefixBytes json ++ bs)[width json+i]'_ = _
      rw [List.getElem_append_right (by omega)]
      simp only [w,Nat.add_sub_cancel_left]
    refine ⟨value ▸ small _ (List.getElem_mem inside),?_⟩
    rw [Nat.add_assoc,← value]
    exact all _ inside
  cases json with
  | false =>
    refine ⟨back,⟨full,call,back,run,ask,resumed,rfl⟩,
      ⟨atSite,spBack,base,len.trans total,ptr⟩,configured carriedBack,⟨?_,loads 0 (by omega)⟩,
      inputs loads,carriedBack⟩
    exact (keep _ _ (.inl (by omega))).trans (firstWord done map 77 83 71 58 bs rfl)
  | true =>
    obtain ⟨entry,path,pt,ra,a0,a1,sp',b',n',p',re,we,handed⟩ :=
      jsonCall atSite spBack base len ptr (loads 0 (by omega))
    have r := env.parsed pt ra a0 a1
    have seven : width true = 7 := rfl
    let d := env.json entry
    have back' (p n : Nat) (t : Tracked p n) : C3.load d p n = C3.load back p n :=
      (r.memory p n t).trans (EmonRestartReading.equalLoad re we p n)
    have all (i : Nat) (hi : i < xs.length) : C3.load d (line+i) 1 = some xs[i] :=
      (back' _ _ (.inl (by omega))).trans (loads i hi)
    have carried : Carried b d := by
      refine ⟨r.regions.trans (re.trans carriedBack.regions),?_,?_,?_,?_⟩
      · intro p n h k; exact (back' _ _ (.inl (by omega))).trans (carriedBack.component p n h k)
      · exact (back' _ _ (.inl (by omega))).trans carriedBack.device
      · intro p n h k; exact (back' _ _ (.inr ⟨h,k⟩)).trans (carriedBack.constants p n h k)
      · exact (back' _ _ (.inl (by omega))).trans carriedBack.cleared
    have pcd := r.resume
    rw [ra] at pcd
    refine ⟨d,⟨full,call,back,run,ask,resumed,entry,path,pt,handed,rfl⟩,
      ⟨pcd,r.stack.trans sp',r.component.trans b',(r.length.trans n').trans total,r.pointer.trans p'⟩,
      configured carried,⟨?_,all 4 (by omega),all 5 (by omega),all 6 (by omega)⟩,inputs all,carried⟩
    exact (back' _ _ (.inl (by omega))).trans ((keep _ _ (.inl (by omega))).trans
      (firstWord done map 123 34 77 83 (71::34::58::bs) rfl))

/-- Reception that starts with an empty line. -/
theorem observe {b : C3.Board} {top pending : Nat} (env : Environment) (s : Stack top)
    (start : Poll b top pending) (json : Bool) (bs : List Nat)
    (batches : List (List Nat)) (last : List Nat)
    (word : ∀ xs ∈ batches, xs.length < modulus) (finalWord : last.length+1 < modulus)
    (valid : Eligible (batches.flatten ++ last))
    (text : payload (batches.flatten ++ last) = prefixBytes json ++ bs) :
    ∃ d, Arrival env b batches last json d ∧ Arrived b d top json bs :=
  observeFrom env s ⟨start.ready,start.site,start.slot,start.stack,start.config,start.unhooked,
    start.buffer⟩ json bs batches last word finalWord (by simp) valid.regular
    (by have := valid.bounded; rwa [text,List.length_append,prefixWidth] at this)
    (by rw [List.nil_append]; exact text)

/-- The remaining interval, from the successor of the counter store to the
next availability call. The tracked component words from the UART pointer
through the counter, the empty line's cursor, the UART vtable pointer and
the DROM constants must be unchanged, with the loop's frame and object
registers restored. The old line bytes, the first two component words, all
stack contents and all other memory and registers are unconstrained. -/
structure Resumes (top : Nat) (c d : C3.Board) : Prop where
  site : Point d 0x42011254
  stack : read d.cpu 2 = top
  component : read d.cpu 8 = obj
  regions : d.regions = c.regions
  fields : ∀ p n, obj+8 ≤ p → p+n ≤ line → C3.load d p n = C3.load c p n
  cursor : C3.load d count 2 = C3.load c count 2
  device : C3.load d uart 4 = C3.load c uart 4
  constants : ∀ p n, 0x3c0b4e8c ≤ p → p+n ≤ 0x3c0c3420 → C3.load d p n = C3.load c p n

/-- The first observation's final state, relative to its starting board. -/
structure Stored (b c : C3.Board) (top count' : Nat) : Prop where
  site : Point c 0x4201105e
  stack : read c.cpu 2 = top-32
  counter : C3.load c (obj+28) 4 = some count'
  regions : c.regions = b.regions
  fields : ∀ p n, obj ≤ p → p+n ≤ obj+28 → C3.load c p n = C3.load b p n
  cursor : C3.load c count 2 = some 0
  device : C3.load c uart 4 = C3.load b uart 4
  constants : ∀ p n, 0x3c0b4e8c ≤ p → p+n ≤ 0x3c0c3420 → C3.load c p n = C3.load b p n
  /-- Return address, object, line length and read cursor in the frame. -/
  saved : ∃ d, Saved d c top ∧ read d.cpu 8 = obj

/-- An increasing count is stored on the board the receive loop produced. -/
theorem first {b : C3.Board} {top pending old : Nat} (env : Environment) (s : Stack top)
    (start : Poll b top pending) (json : Bool) (bs : List Nat)
    (batches : List (List Nat)) (last : List Nat)
    (word : ∀ xs ∈ batches, xs.length < modulus) (finalWord : last.length+1 < modulus)
    (valid : Eligible (batches.flatten ++ last))
    (text : payload (batches.flatten ++ last) = prefixBytes json ++ bs)
    (previous : C3.load b (obj+28) 4 = some old) (more : old < decimal (digits bs))
    (quiet : C3.load b (obj+25) 1 = some 0) :
    ∃ d c, Arrival env b batches last json d ∧ Path d c ∧ Stored b c top (decimal (digits bs)) := by
  have hi := s.below
  have lo := s.above
  have o : obj = 0x3fc94e98 := rfl
  have u : uart = 0x3fc952d8 := rfl
  have ln : line = 0x3fc94eb8 := rfl
  have cn : count = 0x3fc952ba := rfl
  have fits : width json + bs.length ≤ 1024 := by
    have := valid.bounded
    rwa [text,List.length_append,prefixWidth] at this
  obtain ⟨d,arrival,h⟩ := observe env s start json bs batches last word finalWord valid text
  have k := h.carried
  obtain ⟨c,path,site,sp,stored,f,saved⟩ := increasing s bs fits h.site h.config h.head h.input
    ((k.component _ _ (by omega) (by omega)).trans previous) more
    ((k.component _ _ (by omega) (by omega)).trans quiet)
  refine ⟨d,c,arrival,path,site,sp,stored,f.regions.trans k.regions,?_,?_,?_,?_,d,saved,h.site.component⟩
  · intro p n a z
    exact (f.outside _ _ (.inl z)).trans (k.component _ _ a (by omega))
  · exact (f.outside _ _ (.inr (.inl (by omega)))).trans k.cleared
  · exact (f.outside _ _ (.inr (.inl (by omega)))).trans k.device
  · intro p n a z
    exact (f.outside _ _ (.inl (by omega))).trans (k.constants _ _ a z)

/-- The next observation can start whenever Resumes holds. -/
theorem polls {b c d : C3.Board} {top pending n : Nat} (s : Stack top)
    (start : Poll b top pending) (h : Stored b c top n) (r : Resumes top c d) :
    Poll d top (reg d 20) := by
  have hi := s.below
  have lo := s.above
  have o : obj = 0x3fc94e98 := rfl
  have u : uart = 0x3fc952d8 := rfl
  have ln : line = 0x3fc94eb8 := rfl
  have dn : uartDispatch = 0x3c0c3410 := rfl
  have regions := r.regions.trans h.regions
  have maps := mappedSame regions
  have field (p n : Nat) (a : obj+8 ≤ p) (z : p+n ≤ obj+28) : C3.load d p n = C3.load b p n :=
    (r.fields _ _ a (by omega)).trans (h.fields _ _ (by omega) z)
  have const (p n : Nat) (a : 0x3c0b4e8c ≤ p) (z : p+n ≤ 0x3c0c3420) :
      C3.load d p n = C3.load b p n := (r.constants _ _ a z).trans (h.constants _ _ a z)
  have dev := r.device.trans h.device
  have spb : reg b 2 = top := start.stack
  have spd : reg d 2 = top := r.stack
  refine ⟨⟨r.site.ready,r.component,rfl,?_,by simp,?_,⟨?_,dev.trans start.ready.device.table,?_⟩,
    ⟨⟨(maps _ _ _).trans start.ready.buf.room.1,
      fun i hi => (maps _ _ _).trans (start.ready.buf.room.2 i hi)⟩,r.cursor.trans h.cursor,
      by intro i hi; simp at hi⟩⟩,r.site.site,?_,r.stack,?_,?_,(maps _ _ _).trans start.buffer⟩
  · rw [spd]; constructor <;> omega
  · intro i hi
    rw [spd]
    exact (maps _ _ _).trans (by have := start.ready.stack i hi; rwa [spb] at this)
  · exact (field _ _ (by omega) (by omega)).trans start.ready.device.receiver
  · exact (const _ _ (by omega) (by omega)).trans start.ready.device.method
  · exact (const _ _ (by omega) (by omega)).trans start.slot
  · exact start.config.keep regions field dev const
  · exact (field _ _ (by omega) (by omega)).trans start.unhooked

/-- Two successive observations. Start at an availability call with an
empty line, no outstanding retry and a stored counter below the first
reading (zero after boot). Both lines may use either prefix, any suffix and
any admitted partition into reports. After the linked code stores the first
count, take any continuation satisfying Resumes. Reception and dispatch of
a positive, nonincreasing count then request the version refresh on the
resulting board, and any service of that request enters the UART method
with v and then LF. The second counter value is not an input. -/
theorem consecutive {b : C3.Board} {top pending old : Nat} (env : Environment) (s : Stack top)
    (start : Poll b top pending) (quiet : C3.load b (obj+25) 1 = some 0)
    (previous : C3.load b (obj+28) 4 = some old)
    (j : Bool) (prior : List Nat) (batches : List (List Nat)) (last : List Nat)
    (word : ∀ xs ∈ batches, xs.length < modulus) (finalWord : last.length+1 < modulus)
    (valid : Eligible (batches.flatten ++ last))
    (text : payload (batches.flatten ++ last) = prefixBytes j ++ prior)
    (more : old < decimal (digits prior)) :
    ∃ d c, Arrival env b batches last j d ∧ Path d c ∧ Stored b c top (decimal (digits prior)) ∧
      ∀ e, Resumes top c e →
      ∀ (k : Bool) (bs : List Nat) (batches' : List (List Nat)) (last' : List Nat)
        (fits : width k + bs.length ≤ 1024),
        (∀ xs ∈ batches', xs.length < modulus) → last'.length+1 < modulus →
        Eligible (batches'.flatten ++ last') →
        payload (batches'.flatten ++ last') = prefixBytes k ++ bs →
        0 < decimal (digits bs) → decimal (digits bs) ≤ decimal (digits prior) →
        ∃ f, Arrival env e batches' last' k f ∧
          Refresh env.calls (layout s k bs fits) f uart (decimal (digits bs)) := by
  obtain ⟨d,c,arrival,path,stored⟩ := first env s start j prior batches last word finalWord
    valid text previous more quiet
  refine ⟨d,c,arrival,path,stored,?_⟩
  intro e resumes k bs batches' last' fits word' finalWord' valid' text' positive nonincreasing
  have next := polls s start stored resumes
  obtain ⟨f,arrival',h⟩ := observe env s next k bs batches' last' word' finalWord' valid' text'
  have counter : C3.load f (obj+28) 4 = some (decimal (digits prior)) :=
    (h.carried.component _ _ (by omega) (by decide)).trans
      ((resumes.fields _ _ (by omega) (by decide)).trans stored.counter)
  exact ⟨f,arrival',restart s env.calls bs fits h.site h.config h.head h.input counter
    (EmonRestartLedger.parsed_counter_fits_u32 prior) positive nonincreasing⟩

#print axioms observeFrom
#print axioms observe
#print axioms first
#print axioms consecutive

/-! Nonvacuity. A concrete board satisfies Poll, an environment satisfies
both call contracts, and every first observation has a continuation. -/
namespace Checked

def back (b : C3.Board) : C3.Board := EmonRestartCPU.reg b 10 0 (read b.cpu 1)

theorem returned {b : C3.Board} (ready : EmonRestartCPU.live b) : Returned b (back b) :=
  ⟨⟨rfl,ready⟩,rfl,rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩

def simple : Environment where
  calls := EmonTimer.simple
  log := back
  json := back
  logged h _ := returned h.ready
  parsed h _ _ _ := returned h.ready

def top := EmonBinary.sp

theorem frame : Stack top := by constructor <;> decide +kernel

/-- Active AUTO mode with a zero counter and no retry, as after setup. -/
def board : C3.Board :=
  {cpu := {pc := 0x42011254, memory := [], regs := fun r =>
      if r = 2 then top else if r = 8 then obj else 0}
   regions := [⟨⟨top-96,160,true⟩,""⟩,⟨⟨line,1025,true⟩,""⟩,⟨⟨count,2,true⟩,""⟩,
     ⟨⟨obj+8,4,true⟩,"d852c93f"⟩,⟨⟨obj+16,4,true⟩,""⟩,⟨⟨obj+20,4,true⟩,"00000201"⟩,
     ⟨⟨obj+24,8,true⟩,""⟩,⟨⟨uart,4,true⟩,"10340c3c"⟩,
     ⟨⟨uartDispatch,16,false⟩,"44800142" ++ "00000000" ++ "ba810142" ++ "8c800142"⟩,
     EmonWindows.jsonPrefix,EmonWindows.textPrefix,EmonWindows.versionString]}

private theorem cell {b : C3.Board} {p n i k : Nat}
    (region : (⟨⟨p,n,true⟩,""⟩ : DataSegment) ∈ b.regions) (align : (p+i)%k = 0)
    (bound : p+n ≤ modulus) (hi : i+k ≤ n) : C3.mapped b (p+i) k true = true := by
  simp only [C3.mapped,Bool.and_eq_true,List.any_eq_true]
  refine ⟨by simpa using align,_,region,?_⟩
  simp [bound,show p+i+k ≤ p+n by omega]

theorem polls : Poll board top 0 := by
  have scratch (n k : Nat) (hn : n+k ≤ 160) (align : (top-96+n)%k = 0) :
      C3.mapped board (top-96+n) k true = true :=
    cell (p:=top-96) (n:=160) (by simp [board]) align (by decide) hn
  have t : top-96 = 0x3fca4fa0 := by decide +kernel
  have t' : top = 0x3fca5000 := by decide +kernel
  refine ⟨⟨rfl,rfl,rfl,?_,by simp,?_,⟨by decide +kernel,by decide +kernel,by decide +kernel⟩,
    ⟨⟨by decide +kernel,?_⟩,by decide +kernel,by intro i hi; simp at hi⟩⟩,rfl,by decide +kernel,
    by decide +kernel,⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    by decide +kernel,by decide +kernel⟩
  · change StackLayout top; exact EmonStream.fixtureStack.2.2
  · intro i hi
    change C3.mapped board (top+i) 1 true = true
    rw [show top+i = top-96+(96+i) by omega]
    exact scratch _ 1 (by omega) (Nat.mod_one _)
  · intro i hi
    exact cell (p:=line) (n:=1025) (by simp [board]) (Nat.mod_one _) (by decide) (by omega)
  all_goals first
    | decide +kernel
    | (intro n hn four; exact scratch n 4 (by omega) (by rw [t]; omega))

/-- A continuation from any stored state, with the loop's registers restored
and an arbitrary value in a caller-save register. -/
def continue' (c : C3.Board) (x : Nat) : C3.Board :=
  {c with cpu := {pc := 0x42011254, memory := [], regs := fun r =>
    if r = 2 then top else if r = 8 then obj else if r = 10 then x else 0}}

theorem resumes (c : C3.Board) (x : Nat) : Resumes top c (continue' c x) :=
  ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,fun _ _ _ _ => rfl,rfl,rfl,fun _ _ _ _ => rfl⟩

/-- For every pair of supported records received in one report each, all the
premises hold together and the serviced command is reached. -/
theorem serviced (j k : Bool) (prior bs : List Nat) (x : Nat)
    (firstFits : width j + prior.length ≤ 1024) (nextFits : width k + bs.length ≤ 1024)
    (a : ∀ y ∈ prior, y < 256 ∧ y ≠ 10 ∧ y ≠ 13) (z : ∀ y ∈ bs, y < 256 ∧ y ≠ 10 ∧ y ≠ 13)
    (positive : 0 < decimal (digits bs)) (nonincreasing : decimal (digits bs) ≤ decimal (digits prior)) :
    ∃ d c f req timer, Arrival simple board [] (prefixBytes j ++ prior) j d ∧ Path d c ∧
      Stored board c top (decimal (digits prior)) ∧ Resumes top c (continue' c x) ∧
      Arrival simple (continue' c x) [] (prefixBytes k ++ bs) k f ∧
      Path f req ∧ Registered EmonTimer.simple req timer obj uart ∧
      Service timer EmonTimer.Checked.later EmonTimer.Checked.callbackBase obj uart ∧
      Command EmonTimer.simple EmonTimer.Checked.later uart := by
  have plainPrefix (i : Bool) : ∀ y ∈ prefixBytes i, y < 256 ∧ y ≠ 10 ∧ y ≠ 13 := by
    cases i <;> decide
  have clean (i : Bool) (ys : List Nat) (h : ∀ y ∈ ys, y < 256 ∧ y ≠ 10 ∧ y ≠ 13) :
      ∀ y ∈ prefixBytes i ++ ys, y < 256 ∧ y ≠ 10 ∧ y ≠ 13 := fun y hy =>
    (List.mem_append.mp hy).elim (plainPrefix i y) (h y)
  have same (i : Bool) (ys : List Nat) (h : ∀ y ∈ ys, y < 256 ∧ y ≠ 10 ∧ y ≠ 13) :
      payload (prefixBytes i ++ ys) = prefixBytes i ++ ys :=
    List.filter_eq_self.mpr fun y hy => by simpa using (clean i ys h y hy).2.2
  have ok (i : Bool) (ys : List Nat) (size : width i + ys.length ≤ 1024)
      (h : ∀ y ∈ ys, y < 256 ∧ y ≠ 10 ∧ y ≠ 13) :
      Eligible (([] : List (List Nat)).flatten ++ (prefixBytes i ++ ys)) := by
    refine ⟨?_,fun y hy => ⟨(clean i ys h y hy).1,(clean i ys h y hy).2.1⟩⟩
    change (payload (prefixBytes i ++ ys)).length ≤ 1024
    rw [same i ys h,List.length_append,prefixWidth]; exact size
  have len (i : Bool) (ys : List Nat) (size : width i + ys.length ≤ 1024) :
      (prefixBytes i ++ ys).length+1 < modulus := by
    rw [List.length_append,prefixWidth]; change _ < 4294967296; omega
  obtain ⟨d,c,arrival,path,stored,go⟩ := consecutive simple frame polls (by decide +kernel)
    (old:=0) (by decide +kernel) j prior [] (prefixBytes j ++ prior) (by simp) (len j prior firstFits)
    (ok j prior firstFits a) (same j prior a) (Nat.lt_of_lt_of_le positive nonincreasing)
  obtain ⟨f,arrival',req,timer,p,_,reg,run⟩ := go _ (resumes c x) k bs [] (prefixBytes k ++ bs)
    nextFits (by simp) (len k bs nextFits) (ok k bs nextFits z) (same k bs z) positive nonincreasing
  have sched : EmonTimer.Scheduled timer obj := by obtain ⟨_,_,_,_,h⟩ := reg; exact h
  have service := EmonTimer.Checked.serviced sched
  exact ⟨d,c,f,req,timer,arrival,path,stored,resumes c x,arrival',p,reg,service,run _ _ service⟩

#print axioms serviced
end Checked
end EmonContinuity
