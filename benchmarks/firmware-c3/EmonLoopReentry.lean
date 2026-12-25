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
last ten loads are constants of the linked image. -/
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
callee-saved registers of the calling convention restored. -/
structure Exit (b r : C3.Board) : Prop where
  site : Point r (read b.cpu 1)
  kept : ∀ i, Callee i → read r.cpu i = read b.cpu i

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

#print axioms reenters
end EmonLoopReentry
