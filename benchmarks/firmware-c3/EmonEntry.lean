import EmonRefresh

/-!
EM-D dispatch to the MSG handler. Text observations start at the opening
brace test. JSON observations start at its join point after the separate
JSON handler has returned. Both execute the AUTO check, the linked call and
all four stack saves. The component is the linked object and the stack has
the same address as the EM-D harness. The input suffix, old counter, length,
other registers and remaining data segments vary independently.
-/
namespace EmonEntry
open RV2Lean Machine.RiscV EmonWindows EmonRestartCPU EmonRestartDigits
open EmonRestartCall EmonRestartScan EmonRestartLedger EmonRestartReturn
open EmonRestartPrefix EmonRestartReading EmonTimer
open EmonBinary (obj sp uart)
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option Elab.async false

def caller (json : Bool) (n : Nat) (ram : List DataSegment) (other : State) : C3.Board :=
  {cpu := {other with
      pc := if json then 0x42011320 else 0x4201130a,
      halted := false, trap := none, regs := fun i =>
        if i = 2 then sp+32 else if i = 8 then obj else if i = 9 then n else
        if i = 19 then line else other.regs i}
   regions := ⟨⟨obj+22,1,true⟩,"02"⟩ :: ⟨⟨sp,32,true⟩,String.ofList (List.replicate 64 '0')⟩ ::
     jsonPrefix :: textPrefix :: header json :: ram}

def saves (b : C3.Board) (n : Nat) (other : State) :=
  let x := put b (sp+24) 4 obj 0x42010ffa
  let y := put x (sp+20) 4 (mask n) 0x42010ffc
  let z := put y (sp+16) 4 (read other 18) 0x42010ffe
  put z (sp+28) 4 0x42011334 0x42011000

def transfer (n : Nat) := 0 + mask (mask (0 + mask n))

def dispatch := [chooseParser,matchPrefix]

private theorem trace {b c : C3.Board} {n}
    (execution : C3Segments.run dispatch b (List.replicate n .run) = some c) : Path b c := by
  induction n generalizing b with
  | zero =>
    change some b = some c at execution
    cases Option.some.inj execution
    exact .stop
  | succ n ih =>
    rw [List.replicate_succ,C3Segments.run] at execution
    cases he : C3Segments.step dispatch b .run with
    | none => simp [he] at execution
    | some t =>
      refine .seq ?_ (ih (b:=t) (by simpa [he] using execution))
      cases hs : C3Segments.atPC dispatch b.cpu.pc with
      | none => rw [C3Segments.reject_unknown_pc _ _ hs] at he; contradiction
      | some im =>
        rw [C3Segments.route_run _ _ _ hs] at he
        apply Path.one _ he
        unfold C3Segments.atPC at hs
        split at hs
        · rename_i a h
          obtain rfl := Option.some.inj hs
          have inside : a ∈ dispatch.filter (fun im => C3Segments.startsAt im b.cpu.pc) := by
            rw [h]; simp
          have mem : a ∈ dispatch := (List.mem_filter.mp inside).1
          simp only [dispatch,List.mem_cons,List.not_mem_nil,or_false] at mem
          rcases mem with rfl|rfl
          · exact .parser
          · exact .prefix
        · contradiction

/-- Let the kernel compare the symbolic traces by reflexivity. -/
local elab "entry_refl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_,_,rhs) := (← g.getType).eq? | throwError "expected an equality"
  g.assign (← Lean.Meta.mkEqRefl rhs)
  Lean.Elab.Tactic.replaceMainGoal []

def runs (json : Bool) (n ram other) :=
  C3Segments.run dispatch (caller json n ram other) (List.replicate (if json then 16 else 19) .run)

def prologue (json n ram other) :=
  (runs json n ram other).getD (caller json n ram other)

private theorem success (json n ram other) : (runs json n ram other).isSome = true := by
  cases json <;> entry_refl

theorem enter (json n ram other) :
    Path (caller json n ram other) (prologue json n ram other) := by
  apply trace (n:=if json then 16 else 19)
  change runs json n ram other = some _
  unfold prologue
  have ok := success json n ram other
  cases h : runs json n ram other with
  | none => rw [h] at ok; contradiction
  | some c => rfl

private theorem entryState (json n ram other) :
    let b := prologue json n ram other
    (b.cpu.pc,b.cpu.halted,b.cpu.trap,read b.cpu 12,read b.cpu 18) =
      (0x42011008,false,(none:Option Nat),7,mask (mask (transfer n))) := by
  cases json <;> dsimp only <;> entry_refl

def saved (json n ram other) :=
  let b := caller json n ram other
  (0x4201103e, false, (none:Option Nat), sp, obj, line, line+width json,
    mask (mask (transfer n)), b.regions, (saves b n other).writes)

private theorem shortRun (n ram other) :
    (steps (short (prologue false n ram other)) 26).map EmonRestartPrefix.observe =
      some (saved false n ram other) := by entry_refl

private theorem longRun (n ram other) :
    (steps (long (prologue false n ram other)) 55).map EmonRestartPrefix.observe =
      some (saved false n ram other) := by entry_refl

private theorem jsonRun (n ram other) :
    (steps (long (prologue true n ram other)) 50).map EmonRestartPrefix.observe =
      some (saved true n ram other) := by entry_refl

private theorem lengthWord {n} (fits : n < modulus) : mask (mask (transfer n)) = n := by
  simp [transfer,mask,Nat.mod_eq_of_lt fits]

private theorem consume {json n ram other b ticks}
    (p : Path (prologue json n ram other) b)
    (body : (steps b ticks).map EmonRestartPrefix.observe = some (saved json n ram other)) :
    ∃ c, Path (prologue json n ram other) c ∧ EmonRestartPrefix.observe c = saved json n ram other := by
  cases hr : steps b ticks with
  | none => rw [hr] at body; contradiction
  | some c => exact ⟨c,.seq p (path hr), by simpa [hr] using body⟩

theorem matching (json : Bool) (n : Nat) (ram other)
    (enough : width json < n) (fits : n < modulus) :
    ∃ c, Path (prologue json n ram other) c ∧ EmonRestartPrefix.observe c = saved json n ram other := by
  let b := prologue json n ram other
  have st := entryState json n ram other
  simp only [Prod.mk.injEq] at st
  obtain ⟨site,halt,clean,rk,longLength⟩ := st
  have ready : live b := by simp [live,b,halt,clean]
  have rn : read b.cpu 18 = n := longLength.trans (lengthWord fits)
  have pc : b.cpu.pc = 0x42011008 := site
  change read b.cpu 12 = 7 at rk
  have jump : Path b (atPC b (if 7 ≥ n then 0x42011060 else 0x4201100c)) := by
    apply go (b:=b) (pc:=0x42011008) ⟨pc,ready⟩ .prefix 4 (.bgeu 12 18 88)
      (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.choose,rk,rn,branch,C.fall,atPC,pc]
    split <;> rfl
  by_cases length : 7 ≥ n
  · rw [ite_eq_left length] at jump
    have text : json = false := by cases json <;> simp [width] at enough ⊢; omega
    let x := atPC b 0x42011060
    let y := reg x 15 4 0x42011062
    have p : Path x y := go (b:=x) (pc:=0x42011060) ⟨rfl,ready⟩ .short 2 (.addi 15 0 4)
      (by decide +kernel) (by decide +kernel) (li (b:=x) clean rfl (by decide))
    have ry : read y.cpu 18 = n := rn
    have r4 : read y.cpu 15 = 4 := rfl
    have hn : 4 < n := by simpa [text,width] using enough
    have q : Path y (short b) := by
      apply go (b:=y) (pc:=0x42011062) ⟨rfl,ready⟩ .short 4 (.bltu 15 18 (-62))
        (by decide +kernel) (by decide +kernel)
      simp only [C3.execute,C.execute,C.choose,r4,ry,ite_eq_left hn,branch,Option.map_some,
        show y.cpu.pc = 0x42011062 from rfl,show unsigned (Int.ofNat 0x42011062 + (-62)) =
        0x42011024 by decide +kernel]
      rfl
    apply consume (.seq jump (.seq p q)) (ticks:=26)
    unfold b
    rw [text]
    exact shortRun _ _ _
  · rw [ite_eq_right length] at jump
    cases json with
    | false => exact consume jump (longRun _ _ _)
    | true => exact consume jump (jsonRun _ _ _)

/-- Outside the four saved words, loads retain the values visible before dispatch. -/
theorem preserved {b c : C3.Board} {n other}
    (r : c.regions = b.regions) (w : c.writes = (saves b n other).writes)
    (a size : Nat) (dis : a+size ≤ sp+16 ∨ sp+32 ≤ a) :
    C3.load c a size = C3.load b a size := by
  rw [equalLoad (b:=saves b n other) r w]
  unfold saves
  rw [away (by omega),away (by omega),away (by omega),away (by omega)]

private theorem preservedBytes {b c : C3.Board} {n other a bs}
    (r : c.regions = b.regions) (w : c.writes = (saves b n other).writes)
    (sep : a + bs.length ≤ sp+16 ∨ sp+32 ≤ a) (h : Bytes b a bs) : Bytes c a bs := by
  induction bs generalizing a with
  | nil => exact trivial
  | cons x xs ih =>
    rw [List.length_cons] at sep
    exact ⟨h.1,(preserved r w _ _ (by omega)).trans h.2.1,ih (by omega) h.2.2⟩

private theorem preservedMemory {b c : C3.Board} {n other}
    (r : c.regions = b.regions) (w : c.writes = (saves b n other).writes)
    (mem : Memory b Checked.bottom obj uart) : Memory c Checked.bottom obj uart := by
  have same (a size : Nat) : C3.mapped c a size true = C3.mapped b a size true := by
    simp only [C3.mapped,r]
  refine ⟨?_,?_,?_,?_,?_,?_,fun i h k => (same _ _).trans (mem.word i h k),
    (same _ _).trans mem.byte,(same _ _).trans mem.lock,(same _ _).trans mem.retry,
    (same _ _).trans mem.previous⟩
  · exact (preserved r w _ _ (by decide +kernel)).trans mem.unpaused
  · exact (preserved r w _ _ (by decide +kernel)).trans mem.device
  · exact (preserved r w _ _ (by decide +kernel)).trans mem.vptr
  · exact (preserved r w _ _ (by decide +kernel)).trans mem.method
  · exact (preserved r w _ _ (by decide +kernel)).trans mem.version
  · exact (preserved r w _ _ (by decide +kernel)).trans mem.nul

theorem prepared {m : Layout} {json : Bool} {n old : Nat} {ram other}
    (bs : List Nat)
    (stack : m.sp = sp) (device : m.obj = obj)
    (source : line + width json = m.src)
    (size : n = width json + bs.length) (extent : m.src+bs.length = m.limit)
    (input : Bytes (caller json n ram other) m.src bs)
    (previous : C3.load (caller json n ram other) (obj+28) 4 = some old)
    (positive : 0 < decimal (digits bs))
    (mem : Memory (caller json n ram other) Checked.bottom obj uart) :
    ∃ b, Path (caller json n ram other) b ∧ Entry m b ∧ Bytes b m.src bs ∧
      C3.load b (m.obj+28) 4 = some old ∧ Memory b Checked.bottom obj uart ∧
      C3.load b (obj+25) 1 = C3.load (caller json n ram other) (obj+25) 1 := by
  have buf := m.buffer
  have length : width json < n := by
    cases bs with
    | nil => simp [decimal,digits] at positive
    | cons x xs => rw [List.length_cons] at size; omega
  have fits : n < modulus := by change n < 4294967296; omega
  obtain ⟨b,p,h⟩ := matching json n ram other length fits
  simp only [EmonRestartPrefix.observe,saved,Prod.mk.injEq] at h
  obtain ⟨pc,halt,trap,s,ob,beginLine,ptr,len,r,w⟩ := h
  have m' := preservedMemory r w mem
  have entry : Entry m b := by
    refine ⟨⟨pc,by simp [live,halt,trap]⟩,s.trans stack.symm,ob.trans device.symm,ptr.trans source,
      ?_,?_,?_⟩
    · rw [beginLine,len,lengthWord fits,size,← Nat.add_assoc,source,extent]
    · rw [stack]
      change C3.mapped b (sp+8) 4 true = true
      simp only [C3.mapped,r]
      rfl
    · rw [stack]
      simp only [C3.mapped,r]
      rfl
  have prev : C3.load b (m.obj+28) 4 = some old := by
    rw [device]
    exact (preserved r w _ _ (by decide +kernel)).trans previous
  have low : m.src + bs.length ≤ sp+16 := by
    have apart := m.unmixed
    rw [stack] at apart
    have start : line + width json < sp+16 := by cases json <;> decide +kernel
    omega
  exact ⟨b,.seq (enter json n ram other) p,entry,preservedBytes r w (.inl low) input,prev,m',
    preserved r w _ _ (by decide +kernel)⟩

theorem compiledFromCaller {m : Layout} {json : Bool} {n old : Nat} {ram other}
    (env : ABI) (bs : List Nat)
    (stack : m.sp = sp) (device : m.obj = obj)
    (source : line + width json = m.src)
    (size : n = width json + bs.length) (extent : m.src+bs.length = m.limit)
    (input : Bytes (caller json n ram other) m.src bs)
    (previous : C3.load (caller json n ram other) (obj+28) 4 = some old)
    (bound : old < modulus) (positive : 0 < decimal (digits bs))
    (restart : decimal (digits bs) ≤ old)
    (mem : Memory (caller json n ram other) Checked.bottom obj uart) :
    Refresh env m (caller json n ram other) uart (decimal (digits bs)) := by
  obtain ⟨b,p,entry,seen,prev,m',_⟩ :=
    prepared bs stack device source size extent input previous positive mem
  have reached := compiledRestart bs entry seen extent prev bound positive restart
  have layout : Space Checked.bottom m.obj uart := device.symm ▸ Checked.space
  have memory : Memory b Checked.bottom m.obj uart := device.symm ▸ m'
  obtain ⟨req,t,a,out⟩ := continueRequest env layout stack memory reached
  exact ⟨req,t,.seq p a,out⟩

/-- Every complete, supported observation fits in the linked line buffer
with space for the NUL byte. Its parser scratch is in the stack above BSS. -/
def lineLayout (json : Bool) (bs : List Nat) (fits : width json + bs.length ≤ 1024) : Layout :=
  ⟨sp,obj,line + width json,line + width json + bs.length,by decide +kernel,
    by have : line + 1024 < 2147483648 := by decide +kernel
       omega,
    by decide +kernel,
    by have : line + 1024 ≤ sp+8 := by decide +kernel
       exact .inl (by omega),
    by decide +kernel⟩

/-- Given the stored value of the previous reading and a supported new
line, the address and unsigned-counter bounds follow automatically. -/
theorem supportedObservation {json : Bool} {ram other} (env : ABI) (prior bs : List Nat)
    (fits : width json + bs.length ≤ 1024)
    (input : Bytes (caller json (width json + bs.length) ram other) (line + width json) bs)
    (previous : C3.load (caller json (width json + bs.length) ram other) (obj+28) 4 =
      some (decimal (digits prior)))
    (positive : 0 < decimal (digits bs)) (restart : decimal (digits bs) ≤ decimal (digits prior))
    (mem : Memory (caller json (width json + bs.length) ram other) Checked.bottom obj uart) :
    Refresh env (lineLayout json bs fits) (caller json (width json + bs.length) ram other)
      uart (decimal (digits bs)) :=
  compiledFromCaller (m:=lineLayout json bs fits) (json:=json) (n:=width json + bs.length)
    (old:=decimal (digits prior)) (ram:=ram) (other:=other) env bs rfl rfl rfl rfl rfl
    input previous (parsed_counter_fits_u32 prior) positive restart mem

#print axioms compiledFromCaller
#print axioms supportedObservation

namespace Examples
open EmonRestartReading.Examples

def memory : List DataSegment :=
  [⟨⟨line+4,1021,true⟩,"343200"⟩, ⟨⟨obj+0x422,2,true⟩,"0000"⟩,
   ⟨⟨obj+28,4,true⟩,"2b000000"⟩,
   ⟨⟨obj+20,1,false⟩,"00"⟩, ⟨⟨obj+23,3,true⟩,"010000"⟩,
   ⟨⟨obj+8,4,false⟩,"d852c93f"⟩, ⟨⟨uart,4,false⟩,"10340c3c"⟩,
   uartVtable,versionString,⟨⟨Checked.bottom,64,true⟩,String.ofList (List.replicate 128 '0')⟩]

def observation := caller false 6 memory initial

theorem available : Memory observation Checked.bottom obj uart := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> try decide +kernel

theorem serviced (env : ABI) :
    ∃ req timer, Path observation req ∧ Registered env req timer obj uart ∧
      Service timer Checked.later Checked.callbackBase obj uart ∧ Command env Checked.later uart := by
  have result : Refresh env shortLayout observation uart 42 :=
    supportedObservation (json:=false) (ram:=memory) (other:=initial) env [52,51] [52,50]
      (by decide +kernel) ⟨by decide,by decide +kernel,by decide,by decide +kernel,trivial⟩
      (by decide +kernel) (by decide +kernel) (by decide +kernel) available
  obtain ⟨req,t,a,_,s,r⟩ := result
  have sched : Scheduled t obj := by obtain ⟨_,_,_,_,h⟩ := s; exact h
  exact ⟨req,t,a,s,Checked.serviced sched,r _ _ (Checked.serviced sched)⟩

#print axioms serviced
end Examples
end EmonEntry
