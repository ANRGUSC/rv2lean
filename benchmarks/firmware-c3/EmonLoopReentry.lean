import EmonVersionTail
import EmonContinuity

/-!
Two MSG observations across calls of loop(). Every availability report is
one call. The call enters at 0x420111ba, saves its caller's registers, tests
the pause flag, polls and reads the UART, and returns to its caller. After
the first count is stored, the same call runs through the version parser and
the epilogue. No loop or stack state is assumed at a later poll.

One condition remains between a return and the next call, Between. The
component's fields, the UART's vtable pointer and the mapped constants are
unchanged. The next call is a call of loop() on the same object, with any
stack that has room for its frame.
-/
namespace EmonLoopReentry
open RV2Lean Machine.RiscV EmonStream EmonStreamWindows EmonDispatch EmonReceive
open EmonRestartCPU EmonRestartCall EmonContinuity
open EmonLoopFrame EmonVersionTail
open EmonRestartScan (Bytes)
open EmonRestartLedger (digits decimal)
open EmonRestartPrefix (width)
open EmonTimer (Refresh)
open EmonBinary (obj uart line)
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option Elab.async false

/-! ## The object, the caller and the interval between calls -/

/-- The component between two calls of loop(), with the bytes prev of an
unfinished line. The version handling is active and nothing is paused. The
loads from write onwards are constants of the linked image. -/
structure Component (b : C3.Board) (prev : List Nat) : Prop where
  unpaused : C3.load b (obj+20) 1 = some 0
  resumed : C3.load b (obj+21) 1 = some 0
  mode : C3.load b (obj+22) 1 = some 2
  unhooked : C3.load b (obj+16) 4 = some 0
  receiver : C3.load b (obj+8) 4 = some uart
  lock : C3.mapped b (obj+23) 1 true = true
  retry : C3.mapped b (obj+25) 1 true = true
  counter : C3.mapped b (obj+28) 4 true = true
  word : C3.mapped b line 4 false = true
  buffer : Buffer b prev
  short : prev.length ≤ 1024
  table : C3.load b uart 4 = some 0x3c0c3410
  write : C3.load b 0x3c0c3410 4 = some 0x42018044
  read : C3.load b 0x3c0c3418 4 = some 0x420181ba
  available : C3.load b 0x3c0c341c 4 = some 0x4201808c
  command : C3.load b 0x3c0b4e8c 1 = some 118 ∧ C3.load b 0x3c0b4e8d 1 = some 0
  text : C3.load b 0x3c0c3018 4 = some 0x3a47534d
  json : C3.load b 0x3c0c3020 4 = some 0x534d227b
  tail : C3.load b 0x3c0c3024 1 = some 71 ∧ C3.load b 0x3c0c3025 1 = some 34 ∧
    C3.load b 0x3c0c3026 1 = some 58
  version : Prefix b

/-- A call of loop() on the component. top is the stack pointer inside the
call. The 96 bytes below it are used by the loop's callees, the 112 bytes
above it are the loop's own frame. -/
structure Called (b : C3.Board) (top : Nat) : Prop where
  site : Point b 0x420111ba
  stack : read b.cpu 2 = top+112
  receiver : read b.cpu 10 = obj
  low : read b.cpu 1 < 2147483648
  even : read b.cpu 1 % 2 = 0
  space : Stack top
  high : top+112 < 0x60000000
  room : ∀ k, k ≤ 204 → k%4 = 0 → C3.mapped b (top-96+k) 4 true = true

/-- The condition on everything that runs between a return of loop() and its
next call. The component from offset 8 through the first n bytes of its line
buffer, the line cursor, the UART's vtable pointer and the constants read by
the loop are unchanged. Registers, stacks and all other memory are free. For
n = 0 the old line may also change. -/
structure Between (n : Nat) (r e : C3.Board) : Prop where
  regions : e.regions = r.regions
  component : ∀ p k, obj+8 ≤ p → p+k ≤ line+n → C3.load e p k = C3.load r p k
  cursor : C3.load e count 2 = C3.load r count 2
  device : C3.load e uart 4 = C3.load r uart 4
  constants : ∀ p k, 0x3c0b4e8c ≤ p → p+k ≤ 0x3c0c3420 → C3.load e p k = C3.load r p k

/-- loop() has returned to its caller with the stack pointer and all twelve
callee-saved registers of the calling convention restored. Every address
that was mapped before the call still is. -/
structure Exit (b r : C3.Board) : Prop where
  site : Point r (read b.cpu 1)
  regions : r.regions = b.regions
  kept : ∀ i, Callee i → read r.cpu i = read b.cpu i

/-- A caller that uses the same stack pointer again needs no new assumption
about its stack. -/
theorem Called.again {b r e : C3.Board} {top n : Nat} (call : Called b top) (out : Exit b r)
    (gap : Between n r e) (site : Point e 0x420111ba) (stack : read e.cpu 2 = top+112)
    (receiver : read e.cpu 10 = obj) (low : read e.cpu 1 < 2147483648)
    (even : read e.cpu 1 % 2 = 0) : Called e top :=
  ⟨site,stack,receiver,low,even,call.space,call.high,fun k hk four =>
    (mappedSame (gap.regions.trans out.regions) _ _ _).trans (call.room k hk four)⟩

/-- The two calls out of loop() that the environment models also preserve
the callee-saved registers and the caller's saved words. Both are part of
the calling convention. The weaker frame in Environment names only the
registers dispatch needs. -/
structure Keeps (b c : C3.Board) : Prop where
  regs : ∀ i ∈ ([18,20,21,27] : List Reg), read c.cpu i = read b.cpu i
  frame : ∀ p n, read b.cpu 2+64 ≤ p → p+n ≤ read b.cpu 2+112 → C3.load c p n = C3.load b p n

structure Nested (env : Environment) : Prop where
  logged : ∀ {b}, Point b 0x4200f380 → read b.cpu 1 = 0x42011306 → Keeps b (env.log b)
  parsed : ∀ {b}, Point b 0x42010ef0 → read b.cpu 1 = 0x42011320 → read b.cpu 10 = obj →
    read b.cpu 11 = line → Keeps b (env.json b)

private theorem sameByte {b c : C3.Board} {p : Nat} {x : Byte}
    (map : C3.mapped b p 1 false = true) (here : C3.byteAt b p = some x)
    (same : C3.load c p 1 = C3.load b p 1) : C3.byteAt c p = some x := by
  have old : C3.load b p 1 = some x.val :=
    FirmwareBytes.single map x.isLt (here.trans (congrArg some (Fin.ext (Nat.mod_eq_of_lt x.isLt)).symm))
  rw [old] at same
  simp only [C3.load,Option.bind_eq_bind,guard,show List.range 1 = [0] from rfl,List.mapM_cons,
    List.mapM_nil,Nat.add_zero] at same
  split at same
  · cases e : C3.byteAt c p with
    | none => simp [e] at same
    | some y =>
      simp [e] at same
      exact congrArg some (Fin.ext same)
  · simp [failure] at same

private theorem readable {b : C3.Board} {p n : Nat} (h : C3.mapped b p n true = true) :
    C3.mapped b p n false = true := by
  simp [C3.mapped,List.any_eq_true] at h ⊢
  obtain ⟨a,d,hd,hs,_⟩ := h
  exact ⟨a,d,hd,hs⟩

theorem moveBuffer {b c : C3.Board} {prev : List Nat} (h : Buffer b prev)
    (short : prev.length ≤ 1024) (regions : c.regions = b.regions)
    (cursor : C3.load c count 2 = C3.load b count 2)
    (data : ∀ i, i < prev.length → C3.load c (line+i) 1 = C3.load b (line+i) 1) :
    Buffer c prev := by
  refine ⟨⟨(mappedSame regions _ _ _).trans h.room.1,
    fun i hi => (mappedSame regions _ _ _).trans (h.room.2 i hi)⟩,cursor.trans h.len,?_⟩
  intro i hi
  exact sameByte (readable (h.room.2 i (by omega))) (h.data i hi) (data i hi)

theorem Component.move {b c : C3.Board} {old new : List Nat} (h : Component b old)
    (regions : c.regions = b.regions)
    (fields : ∀ p n, obj+8 ≤ p → p+n ≤ obj+28 → C3.load c p n = C3.load b p n)
    (device : C3.load c uart 4 = C3.load b uart 4)
    (constants : ∀ p n, 0x3c0b4e8c ≤ p → p+n ≤ 0x3c0c3420 → C3.load c p n = C3.load b p n)
    (buffer : Buffer c new) (short : new.length ≤ 1024) : Component c new := by
  have maps := mappedSame regions
  refine ⟨?_,?_,?_,?_,?_,(maps _ _ _).trans h.lock,(maps _ _ _).trans h.retry,
    (maps _ _ _).trans h.counter,(maps _ _ _).trans h.word,buffer,short,device.trans h.table,
    ?_,?_,?_,⟨?_,?_⟩,?_,?_,⟨?_,?_,?_⟩,?_⟩
  · exact (fields _ _ (by omega) (by omega)).trans h.unpaused
  · exact (fields _ _ (by omega) (by omega)).trans h.resumed
  · exact (fields _ _ (by omega) (by omega)).trans h.mode
  · exact (fields _ _ (by omega) (by omega)).trans h.unhooked
  · exact (fields _ _ (by omega) (by omega)).trans h.receiver
  · exact (constants _ _ (by decide) (by decide)).trans h.write
  · exact (constants _ _ (by decide) (by decide)).trans h.read
  · exact (constants _ _ (by decide) (by decide)).trans h.available
  · exact (constants _ _ (by decide) (by decide)).trans h.command.1
  · exact (constants _ _ (by decide) (by decide)).trans h.command.2
  · exact (constants _ _ (by decide) (by decide)).trans h.text
  · exact (constants _ _ (by decide) (by decide)).trans h.json
  · exact (constants _ _ (by decide) (by decide)).trans h.tail.1
  · exact (constants _ _ (by decide) (by decide)).trans h.tail.2.1
  · exact (constants _ _ (by decide) (by decide)).trans h.tail.2.2
  · exact (constants _ _ (by decide) (by decide)).trans h.version

/-- The condition between calls carries the component to the next call. -/
theorem Component.across {r e : C3.Board} {prev : List Nat} (h : Component r prev)
    (gap : Between prev.length r e) : Component e prev := by
  have ln : line = obj+32 := rfl
  exact h.move gap.regions (fun p n a z => gap.component p n a (by omega)) gap.device gap.constants
    (moveBuffer h.buffer h.short gap.regions gap.cursor
      (fun i hi => gap.component _ _ (by omega) (by omega))) h.short

private theorem configured {b : C3.Board} {prev : List Nat} {top : Nat} (h : Component b prev)
    (room : ∀ k, k ≤ 204 → k%4 = 0 → C3.mapped b (top-96+k) 4 true = true)
    (byte : C3.mapped b (top-96+15) 1 true = true) : Config b top :=
  ⟨⟨h.unpaused,h.receiver,h.table,h.write,h.command.1,h.command.2,
      fun k hk four => room k (by omega) four,byte,h.lock,h.retry,h.counter⟩,
    fun k hk four => room k (by omega) four,h.mode,h.text,h.json,firstByte h.json,
    h.tail.1,h.tail.2.1,h.tail.2.2⟩

/-- A byte of a mapped word. -/
private theorem byteCell {b : C3.Board} {p i : Nat} (h : C3.mapped b p 4 true = true) (hi : i < 4) :
    C3.mapped b (p+i) 1 true = true := by
  simp only [C3.mapped,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at h ⊢
  obtain ⟨_,d,hd,⟨⟨lo,up⟩,wrap⟩,w⟩ := h
  exact ⟨by simp [Nat.mod_one],d,hd,⟨⟨by omega,by omega⟩,wrap⟩,w⟩

private theorem Called.byte {b : C3.Board} {top : Nat} (h : Called b top) (i : Nat) (hi : i < 208) :
    C3.mapped b (top-96+i) 1 true = true := by
  have := byteCell (h.room (i/4*4) (by omega) (by omega)) (Nat.mod_lt i (by decide : 4 > 0))
  rwa [show top-96+i/4*4+i%4 = top-96+i by omega] at this

/-! ## Entry of loop() -/

/-- The compiled order of the saves. -/
private def saved : Slots := [(8,104),(1,108),(9,100),(18,96),(19,92),(20,88),(21,84),(22,80),
  (23,76),(24,72),(25,68),(26,64)]

/-- What the entry of loop() does besides reaching the poll. -/
structure Entered (b c : C3.Board) (top : Nat) : Prop where
  regions : c.regions = b.regions
  outside : ∀ q n, q+n ≤ top+64 ∨ top+112 ≤ q → C3.load c q n = C3.load b q n
  held : Held c top (fun r => read b.cpu r)
  last : read c.cpu 27 = read b.cpu 27

/-- Any call of loop() on the component reaches the availability call with
the partial line intact and its caller's registers saved in its frame. This
runs the prologue, is_paused() and both pause tests. -/
theorem reenters {b : C3.Board} {top : Nat} {prev : List Nat} (call : Called b top)
    (h : Component b prev) :
    ∃ c, Trace b c ∧ PollAt c prev top (EmonStream.reg c 20) ∧ Entered b c top := by
  have hi := call.space.below
  have lo := call.space.above
  have high := call.high
  have ok := call.site.ready
  have clean := call.site.clean
  have o : obj = 0x3fc94e98 := rfl
  have u : uart = 0x3fc952d8 := rfl
  have ln : line = 0x3fc94eb8 := rfl
  have cn : count = 0x3fc952ba := rfl
  have ud : uartDispatch = 0x3c0c3410 := rfl
  let a := EmonRestartCPU.reg b 2 top 0x420111bc
  have p1 : Trace b a := go call.site .enter 2 (.addi 2 2 (-112)) (by decide +kernel)
    (by decide +kernel) (inc clean (EmonTimer.shiftAddr call.stack (by omega) (by omega) (by omega))
      (by rw [call.site.site]; rfl))
  have a2 : read a.cpu 2 = top := regRead (by decide) (by change top < 4294967296; omega)
  obtain ⟨c,p2,ptc,sp⟩ := spill .enter (p:=top) saved (b:=a) (pc:=0x420111bc) (by decide +kernel)
    ⟨rfl,ok⟩ a2 (fun x hx => by
      have : x.2 ≤ 108 := by revert hx; revert x; decide
      omega) (by decide)
    (fun x hx => by
      have : x.2 ≤ 108 ∧ (96+x.2)%4 = 0 := by revert hx; revert x; decide
      have m := call.room (96+x.2) (by omega) this.2
      rwa [show top-96+(96+x.2) = top+x.2 by omega] at m)
  have ptc : Point c 0x420111d4 := ptc
  have okc := ptc.ready
  have cl := ptc.clean
  have c10 : read c.cpu 10 = obj := (sp.regs 10).trans ((regKeep (by decide)).trans call.receiver)
  have out (q n : Nat) (h : q+n ≤ top+64 ∨ top+112 ≤ q) : C3.load c q n = C3.load b q n :=
    sp.outside q n (fun x hx => by
      have : 64 ≤ x.2 ∧ x.2 ≤ 108 := by revert hx; revert x; decide
      omega)
  have pause : C3.load c (obj+20) 1 = some 0 := (out _ _ (.inl (by omega))).trans h.unpaused
  have flag : C3.load c (obj+21) 1 = some 0 := (out _ _ (.inl (by omega))).trans h.resumed
  let d := EmonRestartCPU.reg c 8 obj 0x420111d6
  let e := EmonRestartCPU.reg d 1 0x420111da 0x42010ede
  let f := EmonRestartCPU.reg e 15 (obj+20) 0x42010ee2
  let g := EmonRestartCPU.get f 10 0 (obj+20) 1 0x42010ee6
  let k := EmonRestartCPU.reg g 10 0 0x42010eea
  let l := EmonRestartCPU.reg k 10 0 0x42010eee
  let m := atPC l 0x420111da
  let n := atPC m 0x420111fe
  let v := EmonRestartCPU.get n 15 0 (obj+21) 1 0x42011202
  let w := atPC v 0x42011254
  have q1 : Trace c d := go ptc .enter 2 (.add 8 0 10) (by decide +kernel) (by decide +kernel)
    (mv cl c10 (by rw [ptc.site]; rfl))
  have q2 : Trace d e := go (b:=d) (pc:=0x420111d6) ⟨rfl,okc⟩ .enter 4 (.jal 1 (-760))
    (by decide +kernel) (by decide +kernel) (by
      simp only [C3.execute,C.execute,C.jumpTo,show d.cpu.pc = 0x420111d6 from rfl,
        show unsigned (Int.ofNat 0x420111d6 + (-760)) = 0x42010ede by decide +kernel,
        show (0x42010ede:Nat) % 2 = 0 by decide,ite_true,Option.map_some]
      rfl)
  have q3 : Trace e f := go (b:=e) (pc:=0x42010ede) ⟨rfl,okc⟩ (.handler .pause) 4 (.addi 15 10 20)
    (by decide +kernel) (by decide +kernel) (EmonTimer.plus
      (EmonTimer.shiftAddr (b:=e) (v:=obj) c10 (by decide) (by decide) (by decide)) rfl)
  have q4 : Trace f g := go (b:=f) (pc:=0x42010ee2) ⟨rfl,okc⟩ (.handler .pause) 4 (.lb 10 15 0)
    (by decide +kernel) (by decide +kernel) (EmonTimer.lbZero
      (EmonTimer.shiftAddr (b:=f) (v:=obj+20) rfl (by decide) (by decide) (by decide)) pause rfl)
  have q5 : Trace g k := go (b:=g) (pc:=0x42010ee6) ⟨rfl,okc⟩ (.handler .pause) 4 (.andi 10 10 255)
    (by decide +kernel) (by decide +kernel) (by
      simp only [C3.execute,C.execute,C.data,Machine.RiscV.exec,show read g.cpu 10 = 0 from rfl,
        ite_true,Option.map_some]
      rfl)
  have q6 : Trace k l := go (b:=k) (pc:=0x42010eea) ⟨rfl,okc⟩ (.handler .pause) 4 (.sltu 10 0 10)
    (by decide +kernel) (by decide +kernel) rfl
  have q7 : Trace l m := go (b:=l) (pc:=0x42010eee) ⟨rfl,okc⟩ (.handler .pause) 2 (.jalr 0 1 0)
    (by decide +kernel) (by decide +kernel) (jumpBack rfl (by decide) (by decide))
  have q8 : Trace m n := go (b:=m) (pc:=0x420111da) ⟨rfl,okc⟩ .enter 2 (.beq 10 0 36)
    (by decide +kernel) (by decide +kernel) rfl
  have q9 : Trace n v := go (b:=n) (pc:=0x420111fe) ⟨rfl,okc⟩ .body 4 (.lbu 15 8 21)
    (by decide +kernel) (by decide +kernel) (loadOne
      (EmonTimer.shiftAddr (b:=n) (v:=obj) rfl (by decide) (by decide) (by decide)) flag rfl)
  have qa : Trace v w := go (b:=v) (pc:=0x42011202) ⟨rfl,okc⟩ .body 2 (.beq 15 0 82)
    (by decide +kernel) (by decide +kernel) rfl
  have loads (q k : Nat) : C3.load w q k = C3.load c q k := rfl
  have away' (q k : Nat) (h : q+k ≤ top+64 ∨ top+112 ≤ q) : C3.load w q k = C3.load b q k := out q k h
  have regions : w.regions = b.regions := sp.regions
  have room (k : Nat) (hk : k ≤ 204) (four : k%4 = 0) : C3.mapped w (top-96+k) 4 true = true :=
    (mappedSame regions _ _ _).trans (call.room k hk four)
  have byte (i : Nat) (hi : i < 208) : C3.mapped w (top-96+i) 1 true = true :=
    (mappedSame regions _ _ _).trans (call.byte i hi)
  have short := h.short
  have here : Component w prev := h.move regions (fun p n _ z => away' p n (by omega))
    (away' _ _ (by omega)) (fun p n _ z => away' p n (by omega))
    (moveBuffer h.buffer h.short regions (away' _ _ (by omega)) (fun i hi => away' _ _ (by omega)))
    h.short
  have w2 : read w.cpu 2 = top := (sp.regs 2).trans a2
  refine ⟨w,.seq p1 (.seq p2 (.seq q1 (.seq q2 (.seq q3 (.seq q4 (.seq q5 (.seq q6 (.seq q7
    (.seq q8 (.seq q9 qa)))))))))),
    ⟨⟨okc,rfl,rfl,?_,h.short,?_,⟨here.receiver,here.table,here.read⟩,here.buffer⟩,rfl,
      here.available,w2,configured here room (byte 15 (by decide)),here.unhooked,here.word⟩,
    ⟨regions,away',?_,?_⟩⟩
  · change StackLayout (read w.cpu 2)
    rw [w2]
    constructor <;> omega
  · intro i hi
    change C3.mapped w (read w.cpu 2+i) 1 true = true
    rw [w2,show top+i = top-96+(96+i) by omega]
    exact byte _ (by omega)
  · intro x hx
    have mem : ∀ x ∈ loopSlots, x ∈ saved ∧ (2:Reg) ≠ x.1 := by decide
    refine ⟨small b _,?_⟩
    exact (sp.kept x (mem x hx).1).trans (congrArg some (regKeep (mem x hx).2))
  · change read c.cpu 27 = _
    exact (sp.regs 27).trans (regKeep (by decide))

/-! ## Registers through reception -/

private theorem s11 {code : C.Image} (all : every (leaves 27) code = true) (n : Nat)
    {b v : C3.Board} (h : C3.run code b (List.replicate n .run) = some v) :
    read v.cpu 27 = read b.cpu 27 := run_leaves all n h

private theorem recv27 : every (leaves 27) receive = true := by decide +kernel
private theorem ingest27 : every (leaves 27) ingest = true := by decide +kernel
private theorem append27 : every (leaves 27) accumulate = true := by decide +kernel
private theorem next27 : every (leaves 27) advance = true := by decide +kernel

private theorem resumeKeep {t x : Nat} {b v : C3.Board} {r : Reg} (ne : (10:Reg) ≠ r)
    (h : EmonBinary.resume t x b = some v) : read v.cpu r = read b.cpu r := by
  obtain ⟨_,_,h⟩ := bound h
  obtain rfl := Option.some.inj h
  exact other ne

private theorem poll27 {b v : C3.Board} {n : Nat} (h : poll b n = some v) :
    read v.cpu 27 = read b.cpu 27 := by
  obtain ⟨c,e,h⟩ := bound h
  obtain ⟨_,_,h⟩ := bound h
  obtain ⟨d,r,h⟩ := bound h
  exact (s11 recv27 5 h).trans ((resumeKeep (by decide) r).trans (s11 recv27 5 e))

private theorem request27 {b v : C3.Board} {xs : List Nat} (h : requestArray b xs = some v) :
    read v.cpu 27 = read b.cpu 27 := by
  obtain ⟨call,ask,h⟩ := bound h
  obtain ⟨m,e,ask⟩ := bound ask
  obtain ⟨back,rd,h⟩ := bound h
  obtain ⟨_,_,rd⟩ := bound rd
  obtain ⟨ret,r,rd⟩ := bound rd
  obtain ⟨w,x,h⟩ := bound h
  have same : read back.cpu 27 = read ret.cpu 27 := by obtain rfl := Option.some.inj rd; rfl
  exact (s11 recv27 3 h).trans ((s11 recv27 2 x).trans (same.trans ((resumeKeep (by decide) r).trans
    ((s11 recv27 6 ask).trans (s11 recv27 _ e)))))

private theorem consume27 {b v : C3.Board} {x : Nat} (h : consume b x = some v) :
    read v.cpu 27 = read b.cpu 27 := by
  obtain ⟨m,e,h⟩ := bound h
  have first := s11 ingest27 _ e
  by_cases cr : x = 13
  · simp only [cr,ite_true] at h
    obtain rfl := Option.some.inj h
    exact first
  · simp only [cr,ite_false] at h
    exact (s11 append27 6 h).trans first

private theorem tail27 {b v : C3.Board} (h : loopTail b = some v) :
    read v.cpu 27 = read b.cpu 27 := by
  obtain ⟨m,e,h⟩ := bound h
  obtain ⟨c,x,e⟩ := bound e
  obtain ⟨n,y,h⟩ := bound h
  exact (step_leaves recv27 h).trans ((s11 next27 2 y).trans
    ((s11 ingest27 4 e).trans (s11 append27 3 x)))

private theorem walk27 {b v : C3.Board} {xs : List Nat} (h : walk b xs = some v) :
    read v.cpu 27 = read b.cpu 27 := by
  induction xs generalizing b with
  | nil => obtain rfl := Option.some.inj h; rfl
  | cons x xs ih =>
    obtain ⟨m,e,h⟩ := bound h
    obtain ⟨c,y,z⟩ := bound e
    exact (ih h).trans ((tail27 z).trans (consume27 y))

private theorem shorter {xs : List Nat} (h : xs ≠ []) : (xs.drop 64).length < xs.length := by
  rw [List.length_drop]; have := List.length_pos_iff.mpr h; omega

private theorem drain27 {b v : C3.Board} {xs : List Nat} (h : drain b xs = some v) :
    read v.cpu 27 = read b.cpu 27 := by
  rw [drain] at h
  split at h
  · exact step_leaves recv27 h
  · rename_i ne
    obtain ⟨a,x,h⟩ := bound h
    obtain ⟨c,y,h⟩ := bound h
    have := shorter ne
    exact (drain27 h).trans ((walk27 y).trans (request27 x))
termination_by xs.length

private theorem finishKeep {b v : C3.Board} {r : Reg} (all : every (leaves r) ingest = true)
    (h : finish b = some v) : read v.cpu r = read b.cpu r := by
  obtain ⟨m,e,h⟩ := bound h
  exact (run_leaves all 7 h).trans (run_leaves all 8 e)

private theorem batch27 {b v : C3.Board} {xs : List Nat} (h : receiveBatch b xs = some v) :
    read v.cpu 27 = read b.cpu 27 := by
  rw [receiveBatch] at h
  split at h
  · obtain ⟨a,x,h⟩ := bound h
    obtain ⟨c,y,h⟩ := bound h
    exact (finishKeep ingest27 h).trans ((walk27 y).trans (request27 x))
  · rename_i large
    obtain ⟨a,x,h⟩ := bound h
    obtain ⟨c,y,h⟩ := bound h
    have := shorter (xs:=xs) (by rintro rfl; simp at large)
    exact (batch27 h).trans ((walk27 y).trans (request27 x))
termination_by xs.length

/-- After the LF that ends a report, the read cursor is at the last byte of
the last chunk and no byte is pending. -/
private theorem batchCursor {b v : C3.Board} {prev : List Nat} {xs : List Nat}
    (h : Ready b prev (xs.length+1)) (site : b.cpu.pc = 0x42011272)
    (word : xs.length+1 < modulus) (valid : ∀ x ∈ xs, x < 256 ∧ x ≠ 10)
    (size : (prev ++ payload xs).length ≤ 1024) (run : receiveBatch b xs = some v) :
    read v.cpu 18+1 = read v.cpu 21 ∧ read v.cpu 20 = 0 := by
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
    have cur : read w.cpu 18+1 = read w.cpu 21 := lf.cursor
    have left : read w.cpu 20 = xs.length+1-min (xs.length+1) 64 := lf.left
    rw [finishKeep (r:=18) (by decide +kernel) last,finishKeep (r:=21) (by decide +kernel) last,
      finishKeep (r:=20) (by decide +kernel) last]
    exact ⟨cur,left.trans (by rw [Nat.min_eq_left (by omega),Nat.sub_self])⟩
  · rename_i large
    have allowed : ∀ x ∈ xs.take 64, x < 256 ∧ x ≠ 10 :=
      fun x hx => valid x (List.mem_of_mem_take hx)
    rw [show prev ++ payload xs = (prev ++ payload (xs.take 64)) ++ payload (xs.drop 64) by
      rw [List.append_assoc]; unfold payload; rw [← List.filter_append,List.take_append_drop]] at size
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
    have := shorter (xs:=xs) (by rintro rfl; simp at large)
    exact batchCursor more.toReady more.site (by omega)
      (fun y hy => valid y (List.mem_of_mem_drop hy)) size rest
termination_by xs.length

/-- The loop's registers and frame at dispatch. -/
structure Carry (p d : C3.Board) (top : Nat) : Prop where
  cursor : read d.cpu 18+1 = read d.cpu 21
  pending : read d.cpu 20 = 0
  last : read d.cpu 27 = read p.cpu 27
  frame : ∀ q n, top+64 ≤ q → q+n ≤ top+112 → C3.load d q n = C3.load p q n

theorem arrivalCarry {p d : C3.Board} {prev : List Nat} {top pending : Nat} (env : Environment)
    (nested : Nested env) (s : Stack top) (start : PollAt p prev top pending) (json : Bool)
    (last : List Nat) (word : last.length+1 < modulus)
    (regular : ∀ x ∈ last, x < 256 ∧ x ≠ 10) (size : (prev ++ payload last).length ≤ 1024)
    (nonempty : (prev ++ payload last).length ≠ 0)
    (arrival : Arrival env p [] last json d) : Carry p d top := by
  have hi := s.below
  have lo := s.above
  have u : uart = 0x3fc952d8 := rfl
  have cn : count = 0x3fc952ba := rfl
  have ud : uartDispatch = 0x3c0c3410 := rfl
  have spb : EmonStream.reg p 2 = top := start.stack
  have slot : PollSlot p := ⟨by rw [spb]; omega,start.slot⟩
  obtain ⟨full,call,back,run,ask,resumed,out⟩ := arrival
  have kept := reportsKept [] start.ready start.site slot (by simp) word
    (by simpa using regular) (by simpa using size) run
  obtain ⟨full',run',done,raw⟩ := reportsCorrect [] start.ready start.site slot (by simp) word
    (by simpa using regular) (by simpa using size)
  obtain rfl := Option.some.inj (run.symm.trans run')
  obtain ⟨a,polled,batch⟩ := bound run
  obtain ⟨a',polled',ready,_,first,_⟩ := pollCorrect start.ready slot start.site word
  obtain rfl := Option.some.inj (polled.symm.trans polled')
  obtain ⟨cur,pend⟩ := batchCursor ready first word regular size batch
  have x27 := (batch27 batch).trans (poll27 polled)
  obtain ⟨call',ask',site,link,base,_,_,ok,regions,writes⟩ :=
    reachesLog done (by simpa using nonempty)
  obtain rfl := Option.some.inj (ask.symm.trans ask')
  have callSp : read call.cpu 2 = top :=
    ((run_fixed ingestFixed 11 ask).2).trans (kept.stack.trans spb)
  have r := env.logged (b:=call) ⟨site,ok⟩ link
  have n := nested.logged (b:=call) ⟨site,ok⟩ link
  have pcr := r.resume.site
  rw [link] at pcr
  have raw' : C3.load (env.log call) (obj+16) 4 = some 0 :=
    (r.memory _ _ (.inl (by decide))).trans ((EmonRestartReading.equalLoad regions writes _ _).trans
      (raw.trans start.unhooked))
  have base' : read (env.log call).cpu 8 = obj := r.component.trans base
  let a1 := ld (env.log call) 0x42011308 15 (obj+16) 4 0
  let a2 := pc a1 0x4201130a
  have s1 : C3.step ingest (env.log call) .run = some a1 := by
    rw [decoded ingest (env.log call) 0x42011306 2 (.lw 15 8 16) pcr r.resume.ready
      (by decide +kernel) (by decide +kernel)]
    have addrEq : addr (env.log call).cpu 8 16 = obj+16 := by rw [addr,base']; rfl
    simp only [C3.execute,C3.readMem,addrEq,raw']
    change some (ld (env.log call) (mask ((env.log call).cpu.pc+2)) 15 (obj+16) 4 0) = _
    rw [pcr]; rfl
  have s2 : C3.step ingest a1 .run = some a2 := by
    rw [decoded ingest a1 0x42011308 2 (.bne 15 0 124) rfl r.resume.ready
      (by decide +kernel) (by decide +kernel)]
    rfl
  have two : C3.run ingest (env.log call) [.run,.run] = some a2 := by
    simp [C3.run,List.foldlM,s1,s2]
  obtain rfl := Option.some.inj (resumed.symm.trans two)
  have ingestReg {i : Reg} (all : every (leaves i) ingest = true)
      (mem : i ∈ ([18,20,21,27] : List Reg)) : read a2.cpu i = read full.cpu i :=
    (run_leaves all 2 two).trans ((n.regs i mem).trans (run_leaves all 11 ask))
  have b18 := ingestReg (i:=18) (by decide +kernel) (by decide)
  have b20 := ingestReg (i:=20) (by decide +kernel) (by decide)
  have b21 := ingestReg (i:=21) (by decide +kernel) (by decide)
  have b27 := ingestReg (i:=27) (by decide +kernel) (by decide)
  have b2 : read a2.cpu 2 = top :=
    ((run_fixed ingestFixed 2 two).2).trans (r.stack.trans callSp)
  have frame (q k : Nat) (h : top+64 ≤ q) (z : q+k ≤ top+112) : C3.load a2 q k = C3.load p q k :=
    (n.frame q k (by rw [callSp]; exact h) (by rw [callSp]; exact z)).trans
      ((EmonRestartReading.equalLoad regions writes q k).trans
        (kept.load fun i hi => by rw [spb]; unfold Free; omega))
  cases json with
  | false =>
    obtain rfl := out
    exact ⟨by rw [b18,b21]; exact cur,b20.trans pend,b27.trans x27,frame⟩
  | true =>
    obtain ⟨entry,_,pt,handed,rfl⟩ := out
    have m := nested.parsed pt handed.link handed.receiver handed.pointer
    have reg' {i : Reg} (one : i ∈ ([18,20,21,27] : List Reg)) :
        read (env.json entry).cpu i = read a2.cpu i :=
      (m.regs i one).trans (handed.regs i (by revert one; revert i; decide))
    have sp : read entry.cpu 2 = top := (handed.regs 2 (by decide)).trans b2
    refine ⟨by rw [reg' (by decide),reg' (by decide),b18,b21]; exact cur,
      (reg' (by decide)).trans (b20.trans pend),(reg' (by decide)).trans (b27.trans x27),?_⟩
    intro q k h z
    exact (m.frame q k (by rw [sp]; exact h) (by rw [sp]; exact z)).trans
      ((EmonRestartReading.equalLoad handed.regions handed.writes q k).trans (frame q k h z))

/-! ## One call of loop() -/

private theorem exits {b v : C3.Board} {top : Nat} (call : Called b top)
    (at' : Point v 0x420111e2) (sp : read v.cpu 2 = top)
    (held : Held v top (fun r => read b.cpu r)) (last : read v.cpu 27 = read b.cpu 27)
    (same : v.regions = b.regions) :
    ∃ r, Trace v r ∧ Exit b r ∧ r.regions = v.regions ∧ r.writes = v.writes := by
  obtain ⟨r,path,pt,regions,writes,r2,r27,back⟩ :=
    leave (fun r => read b.cpu r) call.high at' sp held call.low call.even
  refine ⟨r,path,⟨pt,regions.trans same,?_⟩,regions,writes⟩
  intro i hi
  have split : ∀ i, Callee i → i = 2 ∨ i = 27 ∨ ∃ x ∈ loopSlots, x.1 = i := by
    unfold Callee; decide
  rcases split i hi with rfl|rfl|⟨x,hx,rfl⟩
  · exact r2.trans call.stack.symm
  · exact r27.trans last
  · exact back x hx

/-- A call that receives xs, which contains no LF. xs may be empty. It
consists of the linked entry, the poll and read loop with the device model
of EmonStream.reports, and the linked exit. -/
def Drained (b : C3.Board) (xs : List Nat) (r : C3.Board) : Prop :=
  ∃ p q v, Trace b p ∧ Point p 0x42011254 ∧ poll p xs.length = some q ∧ drain q xs = some v ∧
    Point v 0x420111e2 ∧ Trace v r

/-- Fields that no call changes before a count is stored. -/
def Same (b r : C3.Board) := ∀ p n, obj+8 ≤ p → p+n ≤ line → C3.load r p n = C3.load b p n

theorem drains {b : C3.Board} {top : Nat} {prev xs : List Nat} (call : Called b top)
    (h : Component b prev) (word : xs.length < modulus) (valid : ∀ x ∈ xs, x < 256 ∧ x ≠ 10)
    (size : (prev ++ payload xs).length ≤ 1024) :
    ∃ r, Drained b xs r ∧ Exit b r ∧ Component r (prev ++ payload xs) ∧ Same b r := by
  have hi := call.space.below
  have lo := call.space.above
  have o : obj = 0x3fc94e98 := rfl
  have u : uart = 0x3fc952d8 := rfl
  have ln : line = 0x3fc94eb8 := rfl
  have cn : count = 0x3fc952ba := rfl
  have ud : uartDispatch = 0x3c0c3410 := rfl
  obtain ⟨p,enter,start,entered⟩ := reenters call h
  have spp : EmonStream.reg p 2 = top := start.stack
  have slot : PollSlot p := ⟨by rw [spp]; omega,start.slot⟩
  obtain ⟨q,polled,ready,table,first,_⟩ := pollCorrect start.ready slot start.site word
  obtain ⟨v,drained,more,_,exit,_⟩ := drainCorrect ready first table word valid size
  have kept := (pollKept polled).trans (drainKept ready first word valid size drained)
  have spv : read v.cpu 2 = top := kept.stack.trans spp
  have inner (a n : Nat) (out : (a+n ≤ line ∨ count+2 ≤ a) ∧ (a+n ≤ top ∨ top+64 ≤ a)) :
      C3.load v a n = C3.load p a n :=
    kept.load fun i hi => by rw [spp]; unfold Free; omega
  obtain ⟨r,leaving,exited,regions,writes⟩ := exits call ⟨exit,more.ok⟩ spv
    (fun x hx => by
      have k : 64 ≤ x.2 ∧ x.2 ≤ 108 := by revert hx; revert x; decide
      exact ⟨(entered.held x hx).1,(inner _ _ (by omega)).trans (entered.held x hx).2⟩)
    ((drain27 drained).trans ((poll27 polled).trans entered.last))
    (kept.regions.trans entered.regions)
  have loads (a n : Nat) : C3.load r a n = C3.load v a n :=
    EmonRestartReading.equalLoad regions writes a n
  have whole (a n : Nat) (out : (a+n ≤ line ∨ count+2 ≤ a) ∧ a+n ≤ top) :
      C3.load r a n = C3.load b a n :=
    (loads a n).trans ((inner a n (by omega)).trans (entered.outside a n (by omega)))
  refine ⟨r,⟨p,q,v,enter,⟨start.site,start.ready.ok⟩,polled,drained,⟨exit,more.ok⟩,leaving⟩,exited,
    h.move (regions.trans (kept.regions.trans entered.regions)) (fun a n _ z => whole a n (by omega))
      (whole _ _ (by omega)) (fun a n _ z => whole a n (by omega))
      (moveBuffer more.buf size regions (loads _ _) (fun _ _ => loads _ _)) size,
    fun a n _ z => whole a n (by omega)⟩

/-- A call whose report ends with the LF of the line, up to dispatch. -/
def Dispatched (env : Environment) (b : C3.Board) (last : List Nat) (json : Bool)
    (d : C3.Board) : Prop :=
  ∃ p, Trace b p ∧ Point p 0x42011254 ∧ Arrival env p [] last json d

/-- The board at dispatch, relative to the call that received the LF. -/
structure Ending (b d : C3.Board) (top : Nat) (json : Bool) (bs : List Nat) : Prop where
  site : Site d top json (width json + bs.length)
  config : Config d top
  head : Head d json
  input : Bytes d (line+width json) bs
  regions : d.regions = b.regions
  fields : ∀ p n, obj+8 ≤ p → p+n ≤ line → C3.load d p n = C3.load b p n
  device : C3.load d uart 4 = C3.load b uart 4
  constants : ∀ p n, 0x3c0b4e8c ≤ p → p+n ≤ 0x3c0c3420 → C3.load d p n = C3.load b p n
  cleared : C3.load d count 2 = some 0
  cursor : read d.cpu 18+1 = read d.cpu 21
  pending : read d.cpu 20 = 0
  last : read d.cpu 27 = read b.cpu 27
  held : Held d top (fun r => read b.cpu r)

theorem dispatches {b : C3.Board} {top : Nat} {prev last : List Nat} (env : Environment)
    (nested : Nested env) (call : Called b top) (h : Component b prev) (json : Bool) (bs : List Nat)
    (word : last.length+1 < modulus) (old : ∀ x ∈ prev, x < 256)
    (valid : ∀ x ∈ last, x < 256 ∧ x ≠ 10) (fits : width json + bs.length ≤ 1024)
    (text : prev ++ payload last = prefixBytes json ++ bs) :
    ∃ d, Dispatched env b last json d ∧ Ending b d top json bs := by
  have hi := call.space.below
  have lo := call.space.above
  have o : obj = 0x3fc94e98 := rfl
  have u : uart = 0x3fc952d8 := rfl
  have ln : line = 0x3fc94eb8 := rfl
  have len : (prev ++ payload last).length = width json + bs.length := by
    rw [text,List.length_append,prefixWidth]
  obtain ⟨p,enter,start,entered⟩ := reenters call h
  obtain ⟨d,arrival,a⟩ := observeFrom env call.space start json bs [] last (by simp) word old
    (by simpa using valid) fits (by simpa using text)
  have k := arrivalCarry env nested call.space start json last word valid (by omega)
    (by rw [len]; cases json <;> simp [width] <;> omega) arrival
  have c := a.carried
  refine ⟨d,⟨p,enter,⟨start.site,start.ready.ok⟩,arrival⟩,a.site,a.config,a.head,a.input,
    c.regions.trans entered.regions,?_,?_,?_,c.cleared,k.cursor,k.pending,k.last.trans entered.last,?_⟩
  · intro q n x z; exact (c.component q n (by omega) z).trans (entered.outside q n (by omega))
  · exact c.device.trans (entered.outside _ _ (by omega))
  · intro q n x z; exact (c.constants q n x z).trans (entered.outside q n (by omega))
  · intro x hx
    have b' : 64 ≤ x.2 ∧ x.2 ≤ 108 := by revert hx; revert x; decide
    exact ⟨(entered.held x hx).1,(k.frame _ _ (by omega) (by omega)).trans (entered.held x hx).2⟩

private theorem headWord {d : C3.Board} {json : Bool} (h : Head d json) :
    C3.load d line 4 = some (word json) := by
  cases json with
  | false => exact h.1
  | true => exact h.1

/-- The rest of the call after dispatch, for an increasing count. The count
is stored, the version parser rejects the line, and loop() returns with an
empty line, the new count and its caller's registers. -/
theorem countsAndReturns {b d : C3.Board} {top old : Nat} {json : Bool} {prev bs : List Nat}
    (call : Called b top) (h : Component b prev) (e : Ending b d top json bs)
    (fits : width json + bs.length ≤ 1024)
    (previous : C3.load b (obj+28) 4 = some old) (more : old < decimal (digits bs))
    (quiet : C3.load b (obj+25) 1 = some 0) :
    ∃ c r, Path d c ∧ Point c 0x4201105e ∧ C3.load c (obj+28) 4 = some (decimal (digits bs)) ∧
      Trace c r ∧ Exit b r ∧ Component r [] ∧ C3.load r (obj+28) 4 = some (decimal (digits bs)) := by
  have hi := call.space.below
  have lo := call.space.above
  have o : obj = 0x3fc94e98 := rfl
  have u : uart = 0x3fc952d8 := rfl
  have ln : line = 0x3fc94eb8 := rfl
  have cn : count = 0x3fc952ba := rfl
  obtain ⟨c,path,site,sp,stored,f,frame⟩ := increasing call.space bs fits e.site e.config e.head
    e.input ((e.fields _ _ (by omega) (by omega)).trans previous) more
    ((e.fields _ _ (by omega) (by omega)).trans quiet)
  obtain ⟨w,tail,ptw,around,spw,w27⟩ := throughTail call.space json frame site sp
    (fun r hr => path_leaves path hr) e.site.component e.site.length e.site.pointer e.cursor e.pending
    ((f.outside _ _ (.inr (.inl (by omega)))).trans (headWord e.head))
    ((f.outside _ _ (.inl (by omega))).trans ((e.constants _ _ (by decide) (by decide)).trans h.version))
    (fun k hk four => by
      have := e.config.scratch (32+k) (by omega) (by omega)
      rw [show top-96+(32+k) = top-64+k by omega] at this
      exact (mappedSame f.regions _ _ _).trans this)
  obtain ⟨r,leaving,exited,regions,writes⟩ := exits call ptw spw
    (fun x hx => by
      have k : 64 ≤ x.2 ∧ x.2 ≤ 108 := by revert hx; revert x; decide
      exact ⟨(e.held x hx).1,(around.outside _ _ (.inr (by omega))).trans
        ((f.outside _ _ (.inr (.inr (by omega)))).trans (e.held x hx).2)⟩)
    (w27.trans e.last) (around.regions.trans (f.regions.trans e.regions))
  have rc (p n : Nat) (out : p+n ≤ top-96) : C3.load r p n = C3.load c p n :=
    (EmonRestartReading.equalLoad regions writes p n).trans (around.outside p n (.inl out))
  have rd (p n : Nat) (out : p+n ≤ obj+28 ∨ (obj+32 ≤ p ∧ p+n ≤ top-96)) :
      C3.load r p n = C3.load d p n :=
    (rc p n (by omega)).trans (f.outside p n (by omega))
  have all : r.regions = b.regions :=
    regions.trans (around.regions.trans (f.regions.trans e.regions))
  have maps := mappedSame all
  refine ⟨c,r,path,site,stored,.seq tail leaving,exited,
    h.move all (fun p n a z => (rd p n (.inl z)).trans (e.fields p n a (by omega)))
      ((rd _ _ (.inr (by omega))).trans e.device)
      (fun p n a z => (rd p n (.inl (by omega))).trans (e.constants p n a z))
      ⟨⟨(maps _ _ _).trans h.buffer.room.1,fun i hi => (maps _ _ _).trans (h.buffer.room.2 i hi)⟩,
        (rd _ _ (.inr (by omega))).trans e.cleared,by intro i hi; simp at hi⟩ (by simp),
    (rc _ _ (by omega)).trans stored⟩

/-! ## A line received over any number of calls -/

/-- The calls that receive one line. Each report in the list is one call
without LF. It returns, and then the statement holds for every next call
that satisfies Between. The last call receives the LF and is followed by
post, which relates the board at that call's entry to the one at dispatch.
n counts the bytes already assembled. -/
def Calls (env : Environment) (json : Bool) (last : List Nat) (post : C3.Board → C3.Board → Prop) :
    List (List Nat) → Nat → C3.Board → Prop
  | [], _, b => ∃ d, Dispatched env b last json d ∧ post b d
  | xs::rest, n, b => ∃ r, Drained b xs r ∧ Exit b r ∧
      ∀ e top, Called e top → Between (n+(payload xs).length) r e →
        Calls env json last post rest (n+(payload xs).length) e

theorem receives {env : Environment} (nested : Nested env) {json : Bool} {last bs : List Nat}
    {post : C3.Board → C3.Board → Prop} {old : Nat} {retry : Option Nat}
    (word' : last.length+1 < modulus) (fits : width json + bs.length ≤ 1024)
    (finally' : ∀ b d top prev, Called b top → Component b prev →
      C3.load b (obj+28) 4 = some old → C3.load b (obj+25) 1 = retry →
      Ending b d top json bs → post b d)
    (batches : List (List Nat)) {b : C3.Board} {top : Nat} {prev : List Nat}
    (call : Called b top) (h : Component b prev) (previous : C3.load b (obj+28) 4 = some old)
    (retries : C3.load b (obj+25) 1 = retry)
    (word : ∀ xs ∈ batches, xs.length < modulus) (small : ∀ x ∈ prev, x < 256)
    (valid : ∀ x ∈ batches.flatten ++ last, x < 256 ∧ x ≠ 10)
    (text : prev ++ payload (batches.flatten ++ last) = prefixBytes json ++ bs) :
    Calls env json last post batches prev.length b := by
  have ln : line = obj+32 := rfl
  induction batches generalizing b top prev with
  | nil =>
    obtain ⟨d,run,e⟩ := dispatches env nested call h json bs word' small
      (by simpa using valid) fits (by simpa using text)
    exact ⟨d,run,finally' b d top prev call h previous retries e⟩
  | cons xs rest ih =>
    have shape : prev ++ payload ((xs::rest).flatten ++ last) =
        (prev ++ payload xs) ++ payload (rest.flatten ++ last) := by
      simp only [List.flatten_cons,List.append_assoc,payload,List.filter_append]
    have good : ∀ x ∈ xs, x < 256 ∧ x ≠ 10 := fun x hx => valid x (by simp [hx])
    rw [shape] at text
    have size : (prev ++ payload xs).length ≤ 1024 := by
      have := congrArg List.length text
      rw [List.length_append,List.length_append (as:=prefixBytes json),prefixWidth] at this
      omega
    obtain ⟨r,run,exited,comp,same⟩ := drains call h (word xs (by simp)) good size
    refine ⟨r,run,exited,?_⟩
    intro e top' next gap
    rw [← List.length_append] at gap ⊢
    have field (p n : Nat) (a : obj+8 ≤ p) (z : p+n ≤ line) : C3.load e p n = C3.load b p n :=
      (gap.component p n a (by omega)).trans (same p n a z)
    exact ih next (comp.across gap) ((field _ _ (by omega) (by omega)).trans previous)
      ((field _ _ (by omega) (by omega)).trans retries) (fun ys hy => word ys (by simp [hy]))
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx|hx
        · exact small x hx
        · exact (good x (List.mem_filter.mp hx).1).1)
      (fun x hx => valid x (by
        simp only [List.flatten_cons,List.append_assoc,List.mem_append] at hx ⊢
        exact .inr hx)) text

/-! ## Two observations -/

/-- The second observation, at the dispatch of the call that receives its
LF. The refresh is requested, and any service of it sends the command. -/
def Requests (env : Environment) (json : Bool) (bs : List Nat)
    (fits : width json + bs.length ≤ 1024) (b f : C3.Board) : Prop :=
  ∃ top, ∃ s : Stack top, read b.cpu 2 = top+112 ∧
    Refresh env.calls (layout s json bs fits) f uart (decimal (digits bs))

/-- Two consecutive MSG observations across calls of loop(). Start at any
call with an empty line, no outstanding retry and a stored count below the
first reading. The first line arrives over any calls. The last of them
stores its count and returns to its caller. After any interval that
satisfies Between, the second line arrives over any calls, again with only
Between from one to the next. A positive count no larger than the first then
requests the version refresh. Every step inside a call is a linked
instruction, a call in the environment or the UART model. -/
theorem acrossCalls {b : C3.Board} {top old : Nat} (env : Environment) (nested : Nested env)
    (call : Called b top) (object : Component b []) (quiet : C3.load b (obj+25) 1 = some 0)
    (previous : C3.load b (obj+28) 4 = some old)
    (j : Bool) (prior : List Nat) (batches : List (List Nat)) (last : List Nat)
    (word : ∀ xs ∈ batches, xs.length < modulus) (finalWord : last.length+1 < modulus)
    (valid : Eligible (batches.flatten ++ last))
    (text : payload (batches.flatten ++ last) = prefixBytes j ++ prior)
    (more : old < decimal (digits prior)) :
    Calls env j last (fun a d => ∃ c r, Path d c ∧ Point c 0x4201105e ∧
      C3.load c (obj+28) 4 = some (decimal (digits prior)) ∧ Trace c r ∧ Exit a r ∧
      C3.load r (obj+28) 4 = some (decimal (digits prior)) ∧
      ∀ e top', Called e top' → Between 0 r e →
      ∀ (k : Bool) (bs : List Nat) (batches' : List (List Nat)) (last' : List Nat)
        (fits : width k + bs.length ≤ 1024),
        (∀ xs ∈ batches', xs.length < modulus) → last'.length+1 < modulus →
        Eligible (batches'.flatten ++ last') →
        payload (batches'.flatten ++ last') = prefixBytes k ++ bs →
        0 < decimal (digits bs) → decimal (digits bs) ≤ decimal (digits prior) →
        Calls env k last' (Requests env k bs fits) batches' 0 e) batches 0 b := by
  have o : obj = 0x3fc94e98 := rfl
  have ln : line = 0x3fc94eb8 := rfl
  have firstFits : width j + prior.length ≤ 1024 := by
    have := valid.bounded
    rwa [text,List.length_append,prefixWidth] at this
  refine receives nested (prev:=[]) finalWord firstFits ?_ batches call object previous quiet word
    (by simp) valid.regular (by rw [List.nil_append]; exact text)
  intro a d top₁ prev called comp counter retry ending
  obtain ⟨c,r,path,site,stored,trace,exited,empty,now⟩ :=
    countsAndReturns called comp ending firstFits counter more retry
  refine ⟨c,r,path,site,stored,trace,exited,now,?_⟩
  intro e top' next gap k bs batches' last' fits word' finalWord' valid' text' positive nonincreasing
  have ready : Component e [] := empty.across gap
  have counter' : C3.load e (obj+28) 4 = some (decimal (digits prior)) :=
    (gap.component _ _ (by omega) (by omega)).trans now
  refine receives nested (prev:=[]) finalWord' fits ?_ batches' next ready counter' rfl word'
    (by simp) valid'.regular (by rw [List.nil_append]; exact text')
  intro a' f top₂ prev' called' comp' counter₂ _ ending'
  exact ⟨top₂,called'.space,called'.stack,restart called'.space env.calls bs fits ending'.site
    ending'.config ending'.head ending'.input ((ending'.fields _ _ (by omega) (by omega)).trans counter₂)
    (EmonRestartLedger.parsed_counter_fits_u32 prior) positive nonincreasing⟩

/-! ## Nonvacuity -/
namespace Checked
open EmonContinuity.Checked (simple back top frame)
open EmonTimer (Registered Service Command)

theorem nested : Nested simple := by
  have keep (b : C3.Board) : Keeps b (back b) := by
    refine ⟨?_,fun _ _ _ _ => rfl⟩
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> rfl
  exact ⟨fun _ _ => keep _,fun _ _ _ _ => keep _⟩

/-- A call of loop() on the active component, with zero counter, no retry
and an empty line. The constants are the segments bound by firmware_emon.py
and the three UART methods it checks. x fills every other register. -/
def entry (regions : List DataSegment) (writes : List (Nat × Byte)) (x : Nat) : C3.Board :=
  {cpu := {pc := 0x420111ba, memory := [], regs := fun r =>
      if r = 1 then 0x4200a000 else if r = 2 then top+112 else if r = 10 then obj else x}
   regions := regions, writes := writes}

def board (x : Nat) : C3.Board := entry
  [⟨⟨top-96,208,true⟩,""⟩,⟨⟨line,1025,true⟩,""⟩,⟨⟨count,2,true⟩,""⟩,
   ⟨⟨obj+8,4,true⟩,"d852c93f"⟩,⟨⟨obj+16,4,true⟩,""⟩,⟨⟨obj+20,4,true⟩,"00000201"⟩,
   ⟨⟨obj+24,8,true⟩,""⟩,⟨⟨uart,4,true⟩,"10340c3c"⟩,
   ⟨⟨uartDispatch,16,false⟩,"44800142" ++ "00000000" ++ "ba810142" ++ "8c800142"⟩,
   EmonWindows.jsonPrefix,EmonWindows.textPrefix,EmonWindows.versionPrefix,
   EmonWindows.versionString] [] x

private theorem cell {b : C3.Board} {p n i k : Nat}
    (region : (⟨⟨p,n,true⟩,""⟩ : DataSegment) ∈ b.regions) (align : (p+i)%k = 0)
    (bound : p+n ≤ modulus) (hi : i+k ≤ n) : C3.mapped b (p+i) k true = true := by
  simp only [C3.mapped,Bool.and_eq_true,List.any_eq_true]
  refine ⟨by simpa using align,_,region,?_⟩
  simp [bound,show p+i+k ≤ p+n by omega]

theorem called (x : Nat) : Called (board x) top := by
  have t : top-96 = 0x3fca4fa0 := by decide +kernel
  refine ⟨⟨rfl,rfl⟩,(by change mask (top+112) = _; decide +kernel),rfl,(by change (0x4200a000:Nat) < _; decide),
    (by change (0x4200a000:Nat) % 2 = 0; decide),frame,by decide +kernel,fun k hk four => ?_⟩
  exact cell (p:=top-96) (n:=208) (by simp [board,entry]) (by rw [t]; omega) (by decide) (by omega)

theorem component (x : Nat) : Component (board x) [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨⟨?_,?_⟩,?_,by intro i hi; simp at hi⟩,by simp,?_,?_,?_,?_,
    ⟨?_,?_⟩,?_,?_,⟨?_,?_,?_⟩,?_⟩
  case refine_11 =>
    intro i hi
    exact cell (p:=line) (n:=1025) (by simp [board,entry]) (Nat.mod_one _) (by decide) (by omega)
  all_goals first
    | rfl
    | (change C3.load (board 0) _ _ = _; decide +kernel)
    | (change C3.mapped (board 0) _ _ _ = _; decide +kernel)

/-- The next call after any return, with arbitrary register contents. -/
def next (r : C3.Board) (x : Nat) : C3.Board := entry r.regions r.writes x

/-- Every return is followed by a call that satisfies the condition, for any
number of assembled bytes. No quantifier over next calls is vacuous. -/
theorem follows {b r : C3.Board} (call : Called b top) (out : Exit b r) (x n : Nat) :
    Between n r (next r x) ∧ Called (next r x) top := by
  have gap : Between n r (next r x) :=
    ⟨rfl,fun _ _ _ _ => rfl,rfl,rfl,fun _ _ _ _ => rfl⟩
  exact ⟨gap,call.again out gap ⟨rfl,rfl⟩ (by change mask (top+112) = _; decide +kernel) rfl
    (by change (0x4200a000:Nat) < _; decide) (by change (0x4200a000:Nat) % 2 = 0; decide)⟩

private theorem plain (i : Bool) (ys : List Nat) (size : width i + ys.length ≤ 1024)
    (h : ∀ y ∈ ys, y < 256 ∧ y ≠ 10 ∧ y ≠ 13) :
    payload (prefixBytes i ++ ys) = prefixBytes i ++ ys ∧ Eligible (prefixBytes i ++ ys) ∧
      (prefixBytes i ++ ys).length+1 < modulus := by
  have clean : ∀ y ∈ prefixBytes i ++ ys, y < 256 ∧ y ≠ 10 ∧ y ≠ 13 := fun y hy =>
    (List.mem_append.mp hy).elim ((show ∀ i, ∀ y ∈ prefixBytes i, y < 256 ∧ y ≠ 10 ∧ y ≠ 13 by
      decide) i y) (h y)
  have same : payload (prefixBytes i ++ ys) = prefixBytes i ++ ys :=
    List.filter_eq_self.mpr fun y hy => by simpa using (clean y hy).2.2
  have len : (prefixBytes i ++ ys).length ≤ 1024 := by
    rw [List.length_append,prefixWidth]; exact size
  exact ⟨same,⟨by rw [same]; exact len,fun y hy => ⟨(clean y hy).1,(clean y hy).2.1⟩⟩,
    by change _ < 4294967296; omega⟩

/-- All premises together, for every supported pair of lines received by one
call each. The first call returns, a second call follows, and the serviced
request sends the command. -/
theorem serviced (j k : Bool) (prior bs : List Nat) (x y : Nat)
    (firstFits : width j + prior.length ≤ 1024) (nextFits : width k + bs.length ≤ 1024)
    (a : ∀ y ∈ prior, y < 256 ∧ y ≠ 10 ∧ y ≠ 13) (z : ∀ y ∈ bs, y < 256 ∧ y ≠ 10 ∧ y ≠ 13)
    (positive : 0 < decimal (digits bs)) (nonincreasing : decimal (digits bs) ≤ decimal (digits prior)) :
    ∃ d c r f req timer, Dispatched simple (board x) (prefixBytes j ++ prior) j d ∧ Path d c ∧
      Trace c r ∧ Exit (board x) r ∧ C3.load r (obj+28) 4 = some (decimal (digits prior)) ∧
      Between 0 r (next r y) ∧ Called (next r y) top ∧
      Dispatched simple (next r y) (prefixBytes k ++ bs) k f ∧
      Path f req ∧ Registered EmonTimer.simple req timer obj uart ∧
      Service timer EmonTimer.Checked.later EmonTimer.Checked.callbackBase obj uart ∧
      Command EmonTimer.simple EmonTimer.Checked.later uart := by
  obtain ⟨same,ok,len⟩ := plain j prior firstFits a
  obtain ⟨same',ok',len'⟩ := plain k bs nextFits z
  obtain ⟨d,run,c,r,path,_,_,trace,out,now,go⟩ := acrossCalls simple nested (called x) (component x)
    (by change C3.load (board 0) _ _ = _; decide +kernel) (old:=0)
    (by change C3.load (board 0) _ _ = _; decide +kernel) j prior [] (prefixBytes j ++ prior)
    (by simp) len ok same (Nat.lt_of_lt_of_le positive nonincreasing)
  obtain ⟨gap,again⟩ := follows (called x) out y 0
  obtain ⟨f,run',_,_,_,req,timer,p,_,reg,serve⟩ := go _ _ again gap k bs [] (prefixBytes k ++ bs)
    nextFits (by simp) len' ok' same' positive nonincreasing
  have sched : EmonTimer.Scheduled timer obj := by obtain ⟨_,_,_,_,h⟩ := reg; exact h
  have service := EmonTimer.Checked.serviced sched
  exact ⟨d,c,r,f,req,timer,run,path,trace,out,now,gap,again,run',p,reg,service,serve _ _ service⟩

#print axioms follows
#print axioms serviced
end Checked

#print axioms reenters
#print axioms arrivalCarry
#print axioms drains
#print axioms countsAndReturns
#print axioms acrossCalls
end EmonLoopReentry
