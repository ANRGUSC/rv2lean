import EmonOracle
import EmonHistory
import FirmwareBytes

/-!
EM-D dispatch and MSG handling on an arbitrary board. EmonEntry checks the
same instructions on boards built from a segment list. Here the board is the
one left by preceding execution: its writes, unlisted registers and other
memory are unconstrained. The theorems use the loads stated in Config, the
register values at the dispatch site and the assembled line. They apply to
any loop stack above the linked UART object.
-/
namespace EmonDispatch
open RV2Lean Machine.RiscV EmonWindows EmonRestartCPU EmonRestartDigits
open EmonRestartCall EmonRestartScan EmonRestartLedger EmonRestartReturn
open EmonRestartReading EmonTimer EmonOracle
open EmonRestartPrefix (width)
open EmonBinary (obj uart line)
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- The receive loop's frame starts at top. Its callees use the 96 bytes below. -/
structure Stack (top : Nat) : Prop where
  above : uart+4+96 ≤ top
  below : top+64 < 0x60000000

/-- Configuration words and constants read by dispatch and by a restart. -/
structure Config (b : C3.Board) (top : Nat) : Prop where
  mem : Memory b (top-96) obj uart
  scratch : ∀ n, n ≤ 92 → n%4 = 0 → C3.mapped b (top-96+n) 4 true = true
  mode : C3.load b (obj+22) 1 = some 2
  textWord : C3.load b 0x3c0c3018 4 = some 0x3a47534d
  jsonWord : C3.load b 0x3c0c3020 4 = some 0x534d227b
  json0 : C3.load b 0x3c0c3020 1 = some 123
  json4 : C3.load b 0x3c0c3024 1 = some 71
  json5 : C3.load b 0x3c0c3025 1 = some 34
  json6 : C3.load b 0x3c0c3026 1 = some 58

/-- Loads agree outside the scratch words of the handler. -/
structure Around (top : Nat) (b c : C3.Board) : Prop where
  regions : c.regions = b.regions
  outside : ∀ p n, p+n ≤ top-96 ∨ top ≤ p → C3.load c p n = C3.load b p n

theorem Around.trans {top b c d} (f : Around top b c) (g : Around top c d) : Around top b d :=
  ⟨g.regions.trans f.regions,fun p n h => (g.outside p n h).trans (f.outside p n h)⟩

theorem Around.same {top b c} (r : c.regions = b.regions) (w : c.writes = b.writes) :
    Around top b c := ⟨r,fun p n _ => equalLoad r w p n⟩

theorem mappedSame {b c : C3.Board} (r : c.regions = b.regions) (p n : Nat) (s : Bool) :
    C3.mapped c p n s = C3.mapped b p n s := by simp only [C3.mapped,r]

theorem Config.keep {top b c} (h : Config b top) (r : c.regions = b.regions)
    (component : ∀ p n, obj+8 ≤ p → p+n ≤ obj+28 → C3.load c p n = C3.load b p n)
    (device : C3.load c uart 4 = C3.load b uart 4)
    (constants : ∀ p n, 0x3c0b4e8c ≤ p → p+n ≤ 0x3c0c3420 → C3.load c p n = C3.load b p n) :
    Config c top := by
  have m := h.mem
  have same := mappedSame r
  refine ⟨⟨?_,?_,?_,?_,?_,?_,fun i hi k => (same _ _ _).trans (m.word i hi k),
    (same _ _ _).trans m.byte,(same _ _ _).trans m.lock,(same _ _ _).trans m.retry,
    (same _ _ _).trans m.previous⟩,fun i hi k => (same _ _ _).trans (h.scratch i hi k),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · exact (component _ _ (by omega) (by omega)).trans m.unpaused
  · exact (component _ _ (by omega) (by omega)).trans m.device
  · exact device.trans m.vptr
  · exact (constants _ _ (by decide) (by decide)).trans m.method
  · exact (constants _ _ (by decide) (by decide)).trans m.version
  · exact (constants _ _ (by decide) (by decide)).trans m.nul
  · exact (component _ _ (by omega) (by omega)).trans h.mode
  · exact (constants _ _ (by decide) (by decide)).trans h.textWord
  · exact (constants _ _ (by decide) (by decide)).trans h.jsonWord
  · exact (constants _ _ (by decide) (by decide)).trans h.json0
  · exact (constants _ _ (by decide) (by decide)).trans h.json4
  · exact (constants _ _ (by decide) (by decide)).trans h.json5
  · exact (constants _ _ (by decide) (by decide)).trans h.json6

theorem Config.around {top b c} (s : Stack top) (h : Config b top) (f : Around top b c) :
    Config c top := by
  have a := s.above
  unfold uart at a
  exact h.keep f.regions
    (fun p n _ hi => f.outside p n (.inl (by unfold obj at hi; omega)))
    (f.outside _ _ (.inl (by unfold uart; omega)))
    (fun p n _ hi => f.outside p n (.inl (by omega)))

def site (json : Bool) := if json then 0x42011320 else 0x4201130a

/-- Registers at the dispatch site. For JSON this is the join point after
the JSON handler has returned. -/
structure Site (b : C3.Board) (top : Nat) (json : Bool) (n : Nat) : Prop where
  point : Point b (site json)
  stack : read b.cpu 2 = top
  component : read b.cpu 8 = obj
  length : read b.cpu 9 = n
  pointer : read b.cpu 19 = line

/-- The matched prefix as seen by the byte test and by strncmp. -/
def Head (b : C3.Board) : Bool → Prop
  | false => C3.load b line 4 = some 0x3a47534d ∧ C3.load b line 1 = some 77
  | true => C3.load b line 4 = some 0x534d227b ∧ C3.load b (line+4) 1 = some 71 ∧
      C3.load b (line+5) 1 = some 34 ∧ C3.load b (line+6) 1 = some 58

local elab "kernel_refl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_,_,rhs) := (← g.getType).eq? | throwError "expected an equality"
  g.assign (← Lean.Meta.mkEqRefl rhs)
  Lean.Elab.Tactic.replaceMainGoal []

private def call (r : Reg → Nat) (e : List Event) (mem : List (Fin 256))
    (json : Bool) (top n : Nat) : State :=
  {pc := site json, memory := mem, events := e, regs := fun i =>
    if i = 2 then top else if i = 8 then obj else if i = 9 then n else
    if i = 19 then line else r i}

/-- The brace test precedes the JSON join point, so only the mode is loaded there. -/
private def callFacts : Bool → Facts
  | false => [(line,1,77),(obj+22,1,2)]
  | true => [(obj+22,1,2)]

private def callView (s : State) :=
  (s.pc,s.halted,s.trap,read s 1,read s 2,read s 10,read s 11,read s 12,read s 8,read s 9,read s 18)

private theorem callRun (r e mem json top n) :
    (steps [chooseParser] (callFacts json) (if json then 7 else 10) (call r e mem json top n)).map callView =
      some (0x42010ff6,false,(none:Option Nat),0x42011334,mask top,obj,line,mask (mask (0+mask n)),
        obj,mask n,mask (r 18)) := by
  cases json <;> kernel_refl

private def body (r : Reg → Nat) (e : List Event) (mem : List (Fin 256))
    (long : Bool) (low n : Nat) : State :=
  {pc := if long then 0x4201100c else 0x42011024, memory := mem, events := e, regs := fun i =>
    if i = 2 then low else if i = 8 then obj else if i = 9 then line else
    if i = 18 then n else if i = 12 then 7 else r i}

private def constants : Facts :=
  [(0x3c0c3018,4,0x3a47534d),(0x3c0c3020,4,0x534d227b),(0x3c0c3020,1,123),
   (0x3c0c3024,1,71),(0x3c0c3025,1,34),(0x3c0c3026,1,58)]

private def headFacts : Bool → Facts
  | false => [(line,4,0x3a47534d),(line,1,77)]
  | true => [(line,4,0x534d227b),(line+4,1,71),(line+5,1,34),(line+6,1,58)]

private def bodyView (s : State) :=
  (s.pc,s.halted,s.trap,read s 2,read s 8,read s 9,read s 15,read s 18)

private def matched (low n : Nat) (json : Bool) :=
  (0x4201103e,false,(none:Option Nat),mask low,obj,line,line+width json,mask n)

private theorem shortRun (r e mem low n) :
    (steps EmonRestartPrefix.code (constants ++ headFacts false) 26 (body r e mem false low n)).map bodyView =
      some (matched low n false) := by kernel_refl

private theorem longRun (r e mem low n) :
    (steps EmonRestartPrefix.code (constants ++ headFacts false) 55 (body r e mem true low n)).map bodyView =
      some (matched low n false) := by kernel_refl

private theorem jsonRun (r e mem low n) :
    (steps EmonRestartPrefix.code (constants ++ headFacts true) 50 (body r e mem true low n)).map bodyView =
      some (matched low n true) := by kernel_refl

private theorem opened {α : Type} {x : Option State} {f : State → α} {v : α}
    (h : x.map f = some v) : ∃ s, x = some s ∧ f s = v := by
  cases x with
  | none => simp at h
  | some s => exact ⟨s,rfl,Option.some.inj h⟩

private theorem topWord {top} (s : Stack top) : mask top = top := by
  have := s.below
  exact Nat.mod_eq_of_lt (by change top < 4294967296; omega)

/-- The caller's tests and moves up to the handler entry, on any board. -/
theorem enter {b top json n} (s : Stack top) (h : Site b top json n) (cfg : Config b top)
    (head : Head b json) (fits : n < modulus) :
    ∃ c, Path b c ∧ c.regions = b.regions ∧ c.writes = b.writes ∧ Point c 0x42010ff6 ∧
      read c.cpu 1 = 0x42011334 ∧ read c.cpu 2 = top ∧ read c.cpu 10 = obj ∧
      read c.cpu 11 = line ∧ read c.cpu 12 = n ∧ read c.cpu 8 = read b.cpu 8 ∧
      read c.cpu 9 = read b.cpu 9 ∧ read c.cpu 18 = read b.cpu 18 := by
  let st := call (fun i => read b.cpu i) b.cpu.events b.cpu.memory json top n
  have ready := h.point.ready
  have live : b.cpu.halted = false ∧ b.cpu.trap = none := by
    simpa [EmonRestartCPU.live] using ready
  have twiceRead (r : Reg) : mask (read b.cpu r) = read b.cpu r := by
    unfold Machine.RiscV.read; split
    · rfl
    · exact Nat.mod_mod _ _
  have start : Agree b.cpu st := by
    refine ⟨h.point.site,live.1,live.2,fun r => ?_⟩
    change _ = if r = 0 then 0 else mask (if r = 2 then top else if r = 8 then obj else
      if r = 9 then n else if r = 19 then line else read b.cpu r)
    by_cases r0 : r = 0
    · subst r0; rfl
    rw [ite_eq_right r0]
    by_cases r2 : r = 2
    · subst r2; exact h.stack.trans (topWord s).symm
    rw [ite_eq_right r2]
    by_cases r8 : r = 8
    · subst r8; exact h.component
    rw [ite_eq_right r8]
    by_cases r9 : r = 9
    · subst r9; exact h.length.trans (Nat.mod_eq_of_lt fits).symm
    rw [ite_eq_right r9]
    by_cases r19 : r = 19
    · subst r19; exact h.pointer
    rw [ite_eq_right r19]
    exact (twiceRead r).symm
  obtain ⟨t,run,view⟩ := opened (callRun (fun i => read b.cpu i) b.cpu.events b.cpu.memory json top n)
  have facts : Holds b (callFacts json) := by
    intro p k v mem
    cases json <;>
      simp only [callFacts,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
    · rcases mem with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · exact head.2
      · exact cfg.mode
    · obtain ⟨rfl,rfl,rfl⟩ := mem
      exact cfg.mode
  simp only [callView,Prod.mk.injEq] at view
  obtain ⟨pc,halt,trap,ra,sp,a0,a1,a2,s0,s1,s2⟩ := view
  obtain ⟨c,path,x⟩ := steps_sound (fun im hi => by
    simp only [List.mem_singleton] at hi; subst hi; exact .parser) start facts run
  have g := x.agree
  refine ⟨c,path,x.regions,x.writes,⟨g.pc.trans pc,?_⟩,(g.regs 1).trans ra,
    (g.regs 2).trans (sp.trans (topWord s)),(g.regs 10).trans a0,(g.regs 11).trans a1,(g.regs 12).trans ?_,
    (g.regs 8).trans (s0.trans h.component.symm),
    (g.regs 9).trans (s1.trans ((Nat.mod_eq_of_lt fits).trans h.length.symm)),
    (g.regs 18).trans (s2.trans (twiceRead 18))⟩
  · simp [EmonRestartCPU.live,g.halted,g.trap,halt,trap]
  · rw [a2]; simp only [Nat.zero_add,mask,Nat.mod_eq_of_lt fits]

/-- The handler's prologue, with its frame in the actual caller's stack. -/
structure Inside (b : C3.Board) (top n : Nat) : Prop where
  point : Point b 0x42011008
  stack : read b.cpu 2 = top-32
  component : read b.cpu 8 = obj
  pointer : read b.cpu 9 = line
  length : read b.cpu 18 = n
  width : read b.cpu 12 = 7

/-- The four callee-saved words at the handler's length test. -/
structure Spilled (b c : C3.Board) (top : Nat) : Prop where
  link : C3.load c (top-32+28) 4 = some (read b.cpu 1)
  component : C3.load c (top-32+24) 4 = some (read b.cpu 8)
  length : C3.load c (top-32+20) 4 = some (read b.cpu 9)
  cursor : C3.load c (top-32+16) 4 = some (read b.cpu 18)

theorem prologue {b top n} (s : Stack top) (cfg : Config b top) (fits : n < modulus)
    (at' : Point b 0x42010ff6) (sp : read b.cpu 2 = top) (a0 : read b.cpu 10 = obj)
    (a1 : read b.cpu 11 = line) (a2 : read b.cpu 12 = n) :
    ∃ c, Path b c ∧ Around top b c ∧ Inside c top n ∧ Spilled b c top := by
  have hi := s.below
  have lo := s.above
  have clean := at'.clean
  have ok := at'.ready
  have room (k : Nat) (hk : k ≤ 28) (four : k%4 = 0) : C3.mapped b (top-32+k) 4 true = true := by
    have := cfg.scratch (64+k) (by omega) (by omega)
    rwa [show top-96+(64+k) = top-32+k by omega] at this
  have ad {c : C3.Board} (h : read c.cpu 2 = top-32) (k : Nat) (hk : k ≤ 32) :
      addr c.cpu 2 k = top-32+k := stackAddr h (by omega) hk
  let x1 := reg b 2 (top-32) 0x42010ff8
  let x2 := put x1 (top-32+24) 4 (read b.cpu 8) 0x42010ffa
  let x3 := put x2 (top-32+20) 4 (read b.cpu 9) 0x42010ffc
  let x4 := put x3 (top-32+16) 4 (read b.cpu 18) 0x42010ffe
  let x5 := put x4 (top-32+28) 4 (read b.cpu 1) 0x42011000
  let x6 := reg x5 18 n 0x42011002
  let x7 := reg x6 12 7 0x42011004
  let x8 := reg x7 8 obj 0x42011006
  let x9 := reg x8 9 line 0x42011008
  have r2 : read x1.cpu 2 = top-32 := regRead (by decide) (by change top-32 < 4294967296; omega)
  have p1 : Path b x1 := go at' .prefix 2 (.addi 2 2 (-32)) (by decide +kernel) (by decide +kernel)
    (inc clean (shiftAddr sp (by omega) (by omega) (by omega)) (by rw [at'.site]; decide))
  have p2 : Path x1 x2 := go (b:=x1) (pc:=0x42010ff8) ⟨rfl,ok⟩ .prefix 2 (.sw 2 8 24)
    (by decide +kernel) (by decide +kernel)
    (storeFour (ad r2 24 (by decide)) rfl (by omega) (room 24 (by decide) rfl) rfl)
  have p3 : Path x2 x3 := go (b:=x2) (pc:=0x42010ffa) ⟨rfl,ok⟩ .prefix 2 (.sw 2 9 20)
    (by decide +kernel) (by decide +kernel)
    (storeFour (ad (c:=x2) r2 20 (by decide)) rfl (by omega) (room 20 (by decide) rfl) rfl)
  have p4 : Path x3 x4 := go (b:=x3) (pc:=0x42010ffc) ⟨rfl,ok⟩ .prefix 2 (.sw 2 18 16)
    (by decide +kernel) (by decide +kernel)
    (storeFour (ad (c:=x3) r2 16 (by decide)) rfl (by omega) (room 16 (by decide) rfl) rfl)
  have p5 : Path x4 x5 := go (b:=x4) (pc:=0x42010ffe) ⟨rfl,ok⟩ .prefix 2 (.sw 2 1 28)
    (by decide +kernel) (by decide +kernel)
    (storeFour (ad (c:=x4) r2 28 (by decide)) rfl (by omega) (room 28 (by decide) rfl) rfl)
  have p6 : Path x5 x6 := go (b:=x5) (pc:=0x42011000) ⟨rfl,ok⟩ .prefix 2 (.add 18 0 12)
    (by decide +kernel) (by decide +kernel) (mv (b:=x5) clean a2 rfl)
  have p7 : Path x6 x7 := go (b:=x6) (pc:=0x42011002) ⟨rfl,ok⟩ .prefix 2 (.addi 12 0 7)
    (by decide +kernel) (by decide +kernel) (li (b:=x6) clean rfl (by decide))
  have p8 : Path x7 x8 := go (b:=x7) (pc:=0x42011004) ⟨rfl,ok⟩ .prefix 2 (.add 8 0 10)
    (by decide +kernel) (by decide +kernel) (mv (b:=x7) clean a0 rfl)
  have p9 : Path x8 x9 := go (b:=x8) (pc:=0x42011006) ⟨rfl,ok⟩ .prefix 2 (.add 9 0 11)
    (by decide +kernel) (by decide +kernel) (mv (b:=x8) clean a1 rfl)
  refine ⟨x9,.seq p1 (.seq p2 (.seq p3 (.seq p4 (.seq p5 (.seq p6 (.seq p7 (.seq p8 p9))))))),
    ⟨rfl,fun p k out => ?_⟩,⟨⟨rfl,ok⟩,r2,rfl,rfl,twice fits,rfl⟩,?_⟩
  · change C3.load x5 p k = _
    exact (away (b:=x4) (by omega)).trans ((away (b:=x3) (by omega)).trans
      ((away (b:=x2) (by omega)).trans (away (b:=x1) (by omega))))
  · have small (r : Reg) : read b.cpu r < modulus := by
      unfold Machine.RiscV.read; split
      · decide
      · exact Nat.mod_lt _ (by decide)
    have a3 (q : Nat) (h : q+4 ≤ top-32+28 ∨ top-32+28+4 ≤ q) : C3.load x5 q 4 = C3.load x4 q 4 :=
      away (b:=x4) h
    have a2 (q : Nat) (h : q+4 ≤ top-32+16 ∨ top-32+16+4 ≤ q) : C3.load x4 q 4 = C3.load x3 q 4 :=
      away (b:=x3) h
    have a1 (q : Nat) (h : q+4 ≤ top-32+20 ∨ top-32+20+4 ≤ q) : C3.load x3 q 4 = C3.load x2 q 4 :=
      away (b:=x2) h
    refine ⟨word (b:=x4) (pc:=0x42011000) (room 28 (by decide) rfl) (small 1),?_,?_,?_⟩
    · exact (a3 _ (by omega)).trans ((a2 _ (by omega)).trans ((a1 _ (by omega)).trans
        (word (b:=x1) (pc:=0x42010ffa) (room 24 (by decide) rfl) (small 8))))
    · exact (a3 _ (by omega)).trans ((a2 _ (by omega)).trans
        (word (b:=x2) (pc:=0x42010ffc) (room 20 (by decide) rfl) (small 9)))
    · exact (a3 _ (by omega)).trans
        (word (b:=x3) (pc:=0x42010ffe) (room 16 (by decide) rfl) (small 18))

theorem compared {b top json n} (s : Stack top) (h : Inside b top n) (cfg : Config b top)
    (head : Head b json) (enough : width json < n) (fits : n < modulus) :
    ∃ c, Path b c ∧ c.regions = b.regions ∧ c.writes = b.writes ∧ Point c 0x4201103e ∧
      read c.cpu 2 = top-32 ∧ read c.cpu 8 = obj ∧ read c.cpu 9 = line ∧
      read c.cpu 15 = line+width json ∧ read c.cpu 18 = n := by
  have ready := h.point.ready
  have hi := s.below
  have low : mask (top-32) = top-32 := Nat.mod_eq_of_lt (by change top-32 < 4294967296; omega)
  have all : Holds b (constants ++ headFacts json) := by
    intro p k v mem
    cases json <;>
      simp only [constants,headFacts,List.cons_append,List.nil_append,List.mem_cons,Prod.mk.injEq,
        List.not_mem_nil,or_false] at mem
    · rcases mem with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
        ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · exact cfg.textWord
      · exact cfg.jsonWord
      · exact cfg.json0
      · exact cfg.json4
      · exact cfg.json5
      · exact cfg.json6
      · exact head.1
      · exact head.2
    · rcases mem with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
        ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · exact cfg.textWord
      · exact cfg.jsonWord
      · exact cfg.json0
      · exact cfg.json4
      · exact cfg.json5
      · exact cfg.json6
      · exact head.1
      · exact head.2.1
      · exact head.2.2.1
      · exact head.2.2.2
  have finish {x : C3.Board} {long : Bool} {ticks : Nat}
      (p : Path b x) (rx : x.regions = b.regions) (wx : x.writes = b.writes)
      (ptx : Point x (if long then 0x4201100c else 0x42011024))
      (regs : read x.cpu 2 = top-32 ∧ read x.cpu 8 = obj ∧ read x.cpu 9 = line ∧
        read x.cpu 18 = n ∧ read x.cpu 12 = 7)
      (run : (steps EmonRestartPrefix.code (constants ++ headFacts json) ticks
        (body (fun i => read x.cpu i) x.cpu.events x.cpu.memory long (top-32) n)).map bodyView =
          some (matched (top-32) n json)) :
      ∃ c, Path b c ∧ c.regions = b.regions ∧ c.writes = b.writes ∧ Point c 0x4201103e ∧
        read c.cpu 2 = top-32 ∧ read c.cpu 8 = obj ∧ read c.cpu 9 = line ∧
        read c.cpu 15 = line+width json ∧ read c.cpu 18 = n := by
    obtain ⟨r2,r8,r9,r18,r12⟩ := regs
    have live : x.cpu.halted = false ∧ x.cpu.trap = none := by
      simpa [EmonRestartCPU.live] using ptx.ready
    have start : Agree x.cpu
        (body (fun i => read x.cpu i) x.cpu.events x.cpu.memory long (top-32) n) := by
      refine ⟨ptx.site,live.1,live.2,fun r => ?_⟩
      change _ = if r = 0 then 0 else mask (if r = 2 then top-32 else if r = 8 then obj else
        if r = 9 then line else if r = 18 then n else if r = 12 then 7 else read x.cpu r)
      by_cases e0 : r = 0
      · subst e0; rfl
      rw [ite_eq_right e0]
      by_cases e2 : r = 2
      · subst e2; exact r2.trans low.symm
      rw [ite_eq_right e2]
      by_cases e8 : r = 8
      · subst e8; exact r8
      rw [ite_eq_right e8]
      by_cases e9 : r = 9
      · subst e9; exact r9
      rw [ite_eq_right e9]
      by_cases e18 : r = 18
      · subst e18; exact r18.trans (Nat.mod_eq_of_lt fits).symm
      rw [ite_eq_right e18]
      by_cases e12 : r = 12
      · subst e12; exact r12
      rw [ite_eq_right e12]
      unfold Machine.RiscV.read
      rw [ite_eq_right e0]
      exact (Nat.mod_mod _ _).symm
    obtain ⟨t,done,view⟩ := opened run
    obtain ⟨c,q,y⟩ := steps_sound (fun im hi => by
      simp only [EmonRestartPrefix.code,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl
      · exact .prefix
      · exact .short
      · exact .cmp) start (all.same rx wx) done
    simp only [bodyView,matched,Prod.mk.injEq] at view
    obtain ⟨pc,halt,trap,v2,v8,v9,v15,v18⟩ := view
    have g := y.agree
    exact ⟨c,.seq p q,y.regions.trans rx,y.writes.trans wx,
      ⟨g.pc.trans pc,by simp [EmonRestartCPU.live,g.halted,g.trap,halt,trap]⟩,
      (g.regs 2).trans (v2.trans low),(g.regs 8).trans v8,(g.regs 9).trans v9,
      (g.regs 15).trans v15,(g.regs 18).trans (v18.trans (Nat.mod_eq_of_lt fits))⟩
  have jump : Path b (atPC b (if 7 ≥ n then 0x42011060 else 0x4201100c)) := by
    apply go h.point .prefix 4 (.bgeu 12 18 88) (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.choose,h.width,h.length,branch,C.fall,atPC,h.point.site]
    split <;> rfl
  by_cases length : 7 ≥ n
  · rw [ite_eq_left length] at jump
    have text : json = false := by cases json <;> simp [width] at enough ⊢; omega
    subst text
    have hn : 4 < n := by simpa [width] using enough
    let x := atPC b 0x42011060
    let y := reg x 15 4 0x42011062
    let z := atPC y 0x42011024
    have p : Path x y := go (b:=x) (pc:=0x42011060) ⟨rfl,ready⟩ .short 2 (.addi 15 0 4)
      (by decide +kernel) (by decide +kernel) (li (b:=x) h.point.clean rfl (by decide))
    have q : Path y z := by
      apply go (b:=y) (pc:=0x42011062) ⟨rfl,ready⟩ .short 4 (.bltu 15 18 (-62))
        (by decide +kernel) (by decide +kernel)
      have ry : read y.cpu 18 = n := h.length
      simp only [C3.execute,C.execute,C.choose,show read y.cpu 15 = 4 from rfl,ry,ite_eq_left hn,
        branch,Option.map_some,show y.cpu.pc = 0x42011062 from rfl,
        show unsigned (Int.ofNat 0x42011062 + (-62)) = 0x42011024 by decide +kernel]
      rfl
    exact finish (x:=z) (long:=false) (.seq jump (.seq p q)) rfl rfl ⟨rfl,ready⟩
      ⟨h.stack,h.component,h.pointer,h.length,h.width⟩ (shortRun _ _ _ _ _)
  · rw [ite_eq_right length] at jump
    have regs : read (atPC b 0x4201100c).cpu 2 = top-32 ∧ read (atPC b 0x4201100c).cpu 8 = obj ∧
        read (atPC b 0x4201100c).cpu 9 = line ∧ read (atPC b 0x4201100c).cpu 18 = n ∧
        read (atPC b 0x4201100c).cpu 12 = 7 := ⟨h.stack,h.component,h.pointer,h.length,h.width⟩
    cases json with
    | false => exact finish (long:=true) jump rfl rfl ⟨rfl,ready⟩ regs (longRun _ _ _ _ _)
    | true => exact finish (long:=true) jump rfl rfl ⟨rfl,ready⟩ regs (jsonRun _ _ _ _ _)

/-- The handler's parser layout for an assembled line and an actual stack. -/
def layout {top : Nat} (s : Stack top) (json : Bool) (bs : List Nat)
    (fits : width json + bs.length ≤ 1024) : Layout :=
  have := s.above
  have := s.below
  ⟨top-32,obj,line+width json,line+width json+bs.length,by omega,
    by have : line + 1024 < 2147483648 := by decide +kernel
       omega,
    by decide +kernel,
    by have : line + 1024 ≤ uart+4 := by decide +kernel
       exact .inl (by omega),
    by have : obj + 32 ≤ uart+4 := by decide +kernel
       exact .inl (by omega)⟩

/-- The caller's live state saved in the handler's frame. It stays in place
until the epilogue, which is outside the bound windows. -/
structure Saved (b c : C3.Board) (top : Nat) : Prop where
  link : C3.load c (top-32+28) 4 = some 0x42011334
  component : C3.load c (top-32+24) 4 = some (read b.cpu 8)
  length : C3.load c (top-32+20) 4 = some (read b.cpu 9)
  cursor : C3.load c (top-32+16) 4 = some (read b.cpu 18)

private theorem inputKeep {top b c p} {bs : List Nat} (f : Around top b c)
    (sep : p+bs.length ≤ top-96) (h : Bytes b p bs) : Bytes c p bs := by
  induction bs generalizing p with
  | nil => exact trivial
  | cons x xs ih =>
    rw [List.length_cons] at sep
    exact ⟨h.1,(f.outside _ _ (.inl (by omega))).trans h.2.1,ih (by omega) h.2.2⟩

/-- Everything before the digit loop, starting from the actual dispatch board. -/
theorem parserEntry {b top json} (s : Stack top) (bs : List Nat)
    (fits : width json + bs.length ≤ 1024)
    (h : Site b top json (width json + bs.length)) (cfg : Config b top) (head : Head b json)
    (input : Bytes b (line+width json) bs) (nonempty : 0 < bs.length) :
    ∃ c, Path b c ∧ Around top b c ∧ Entry (layout s json bs fits) c ∧
      Bytes c (line+width json) bs ∧ Config c top ∧ Saved b c top := by
  have hi := s.below
  have lo := s.above
  have small : width json + bs.length < modulus := by change _ < 4294967296; omega
  obtain ⟨x,p,rx,wx,pt,ra,sp,a0,a1,a2,keep8,keep9,keep18⟩ := enter s h cfg head small
  have fx : Around top b x := .same rx wx
  obtain ⟨y,q,fy,inside,saved⟩ := prologue s (cfg.around s fx) small pt sp a0 a1 a2
  have fxy := fx.trans fy
  have cy := cfg.around s fxy
  have span : line+1024 ≤ top-96 := by
    have : line + 1024 ≤ uart+4 := by decide +kernel
    omega
  have below (k : Nat) (hk : k ≤ 7) : line+k+4 ≤ top-96 := by omega
  have head' : Head y json := by
    cases json with
    | false => exact ⟨(fxy.outside _ _ (.inl (by omega))).trans head.1,
        (fxy.outside _ _ (.inl (by omega))).trans head.2⟩
    | true => exact ⟨(fxy.outside _ _ (.inl (by omega))).trans head.1,
        (fxy.outside _ _ (.inl (by omega))).trans head.2.1,
        (fxy.outside _ _ (.inl (by omega))).trans head.2.2.1,
        (fxy.outside _ _ (.inl (by omega))).trans head.2.2.2⟩
  obtain ⟨z,r,rz,wz,ptz,z2,z8,z9,z15,z18⟩ := compared s inside cy head' (by omega) small
  have fz : Around top y z := .same rz wz
  have f := fxy.trans fz
  have room (k : Nat) (hk : k ≤ 28) (four : k%4 = 0) : C3.mapped z (top-32+k) 4 true = true := by
    have := (cfg.around s f).scratch (64+k) (by omega) (by omega)
    rwa [show top-96+(64+k) = top-32+k by omega] at this
  refine ⟨z,.seq p (.seq q r),f,⟨ptz,z2,z8,z15,?_,room 8 (by decide) rfl,room 12 (by decide) rfl⟩,
    inputKeep f (by omega) input,cfg.around s f,?_⟩
  · rw [z9,z18]; change line+(width json+bs.length) = line+width json+bs.length; omega
  · have same (a : Nat) : C3.load z a 4 = C3.load y a 4 := equalLoad rz wz _ _
    exact ⟨(same _).trans (saved.link.trans (congrArg some ra)),
      (same _).trans (saved.component.trans (congrArg some keep8)),
      (same _).trans (saved.length.trans (congrArg some keep9)),
      (same _).trans (saved.cursor.trans (congrArg some keep18))⟩

private theorem positiveLength {bs : List Nat} (h : 0 < decimal (digits bs)) : 0 < bs.length := by
  cases bs with
  | nil => simp [digits,decimal] at h
  | cons x xs => simp

/-- A supported nonincreasing positive count on the actual dispatch board
requests the refresh, and any service of it reaches both UART writes. -/
theorem restart {b top json old} (s : Stack top) (env : ABI) (bs : List Nat)
    (fits : width json + bs.length ≤ 1024)
    (h : Site b top json (width json + bs.length)) (cfg : Config b top) (head : Head b json)
    (input : Bytes b (line+width json) bs)
    (previous : C3.load b (obj+28) 4 = some old) (bound : old < modulus)
    (positive : 0 < decimal (digits bs)) (nonincreasing : decimal (digits bs) ≤ old) :
    Refresh env (layout s json bs fits) b uart (decimal (digits bs)) := by
  have hi := s.below
  have lo := s.above
  obtain ⟨c,p,f,entry,seen,cfg',_⟩ := parserEntry s bs fits h cfg head input (positiveLength positive)
  have low : obj+28+4 ≤ top-96 := by
    have : obj + 32 ≤ uart+4 := by decide +kernel
    omega
  have reached := compiledRestart bs entry seen rfl ((f.outside _ _ (.inl low)).trans previous)
    bound positive nonincreasing
  have space : Space (top-96) obj uart := by
    have o : obj = 0x3fc94e98 := rfl
    have u : uart = 0x3fc952d8 := rfl
    constructor <;> omega
  obtain ⟨req,t,a,out⟩ := continueRequest (m:=layout s json bs fits) env space
    (show top-32 = top-96+64 by omega) cfg'.mem reached
  exact ⟨req,t,.seq p a,out⟩

/-- Loads agree outside the handler scratch and the MSG counter. -/
structure Counted (top : Nat) (b c : C3.Board) : Prop where
  regions : c.regions = b.regions
  outside : ∀ p n, p+n ≤ obj+28 ∨ (obj+32 ≤ p ∧ p+n ≤ top-96) ∨ top ≤ p →
    C3.load c p n = C3.load b p n

/-- An increasing count with no outstanding retry is stored. All other
memory outside the scratch frame is unchanged, and the caller's saved
registers and return address are still in the frame at the store's successor. -/
theorem increasing {b top json old} (s : Stack top) (bs : List Nat)
    (fits : width json + bs.length ≤ 1024)
    (h : Site b top json (width json + bs.length)) (cfg : Config b top) (head : Head b json)
    (input : Bytes b (line+width json) bs)
    (previous : C3.load b (obj+28) 4 = some old)
    (more : old < decimal (digits bs)) (quiet : C3.load b (obj+25) 1 = some 0) :
    ∃ c, Path b c ∧ Point c 0x4201105e ∧ read c.cpu 2 = top-32 ∧
      C3.load c (obj+28) 4 = some (decimal (digits bs)) ∧ Counted top b c ∧ Saved b c top := by
  have hi := s.below
  have lo := s.above
  have positive : 0 < decimal (digits bs) := by omega
  have static : obj + 32 ≤ uart+4 := by decide +kernel
  have high : 32 ≤ obj := by decide +kernel
  obtain ⟨e,p,f,entry,seen,cfg',saved⟩ := parserEntry s bs fits h cfg head input (positiveLength positive)
  let m := layout s json bs fits
  have msp : m.sp = top-32 := rfl
  have mobj : m.obj = obj := rfl
  have limit : decimal (digits bs) < modulus := parsed_counter_fits_u32 bs
  have space : m.src ≤ m.limit := by change line+width json ≤ line+width json+bs.length; omega
  obtain ⟨t,p1,f1,ht⟩ := setup entry space
  obtain ⟨x,p2,f2,hx⟩ := beginLoop ht space
  obtain ⟨y,p3,f3,pc,hy⟩ := scan bs hx (sameBytes (f1.trans f2) (Nat.le_refl _) (Nat.le_refl _) seen)
    rfl (by decide) (by decide)
  have g := (f1.trans f2).trans f3
  have nonempty : 0 < 0+(takeDigits (9-0) bs).length := by
    change 0 < 0+(digits bs).length
    cases hds : digits bs with
    | nil => simp [decimal,hds] at positive
    | cons x xs => simp
  have old' : C3.load y (m.obj+28) 4 = some old :=
    (g.outside _ _ (.inl (by rw [msp,mobj]; omega))).trans
      ((f.outside _ _ (.inl (by rw [mobj]; omega))).trans previous)
  obtain ⟨z,p4,f4,hz⟩ := reloadCount hy pc nonempty old' (Nat.lt_trans more limit) limit
  have k := g.trans f4
  have quiet' : C3.load z (obj+25) 1 = some 0 :=
    (k.outside _ _ (.inl (by rw [msp]; omega))).trans
      ((f.outside _ _ (.inl (by omega))).trans quiet)
  have mapped : C3.mapped z (obj+28) 4 true = true :=
    (mappedSame k.regions _ _ _).trans cfg'.mem.previous
  have dec := EmonBinary.restartDecision z old (decimal (digits bs)) hz.point.site hz.point.ready hz.previous hz.counter
  rw [ite_eq_right (Nat.not_le.mpr more)] at dec
  let a1 := atPC z 0x42011072
  let a2 := EmonRestartCPU.get a1 15 0 (obj+25) 1 0x42011076
  let a3 := atPC a2 0x4201105c
  let c := put a3 (obj+28) 4 (decimal (digits bs)) 0x4201105e
  have ready := hz.point.ready
  have ob : read z.cpu 8 = obj := hz.obj
  have q1 : Path z a1 := .one .check dec
  have q2 : Path a1 a2 := go (b:=a1) (pc:=0x42011072) ⟨rfl,ready⟩ .retry 4 (.lbu 15 8 25)
    (by decide +kernel) (by decide +kernel)
    (loadOne (shiftAddr (b:=a1) ob (by decide) (by decide) (by decide)) quiet' rfl)
  have q3 : Path a2 a3 := go (b:=a2) (pc:=0x42011076) ⟨rfl,ready⟩ .retry 2 (.beq 15 0 (-26))
    (by decide +kernel) (by decide +kernel) rfl
  have q4 : Path a3 c := go (b:=a3) (pc:=0x4201105c) ⟨rfl,ready⟩ .check 2 (.sw 8 9 28)
    (by decide +kernel) (by decide +kernel)
    (storeFour (shiftAddr (b:=a3) ob (by decide) (by decide) (by decide)) hz.counter (by decide) mapped rfl)
  have inner (q n : Nat) (out : q+n ≤ obj+28 ∨ obj+32 ≤ q) (frame : q+n ≤ top-24 ∨ top-16 ≤ q) :
      C3.load c q n = C3.load e q n :=
    (away (b:=a3) (by omega)).trans (k.outside q n (by rw [msp]; omega))
  refine ⟨c,.seq p (.seq p1 (.seq p2 (.seq p3 (.seq p4 (.seq q1 (.seq q2 (.seq q3 q4))))))),
    ⟨rfl,ready⟩,hz.sp,word (b:=a3) mapped limit,⟨k.regions.trans f.regions,?_⟩,?_⟩
  · intro q n out
    exact (inner q n (by omega) (by omega)).trans (f.outside q n (by omega))
  · exact ⟨(inner _ _ (by omega) (by omega)).trans saved.link,
      (inner _ _ (by omega) (by omega)).trans saved.component,
      (inner _ _ (by omega) (by omega)).trans saved.length,
      (inner _ _ (by omega) (by omega)).trans saved.cursor⟩

#print axioms restart
#print axioms increasing
end EmonDispatch
