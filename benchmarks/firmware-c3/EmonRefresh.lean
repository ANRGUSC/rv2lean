import EmonTimerCallback
import EmonRestartBridge

/-!
EM-D restart from a complete MSG observation. The two time intervals have
separate RAM, stack and CPU states. The scheduler copies the callback pair
at registration. Nothing is read from the registering stack after it returns.
The logger, ROM strlen and UART calls may clobber caller-save registers and
unrelated memory. No return is required from the last UART call.
-/
namespace EmonTimer
open RV2Lean Machine.RiscV EmonRestartCPU EmonRestartDigits EmonRestartPrefix
open EmonRestartReading EmonRestartReturn EmonRestartLedger EmonRestartScan
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- The live subset of the calling convention, including the caller's saved
words and the component's device pointer. Only ROM strlen has a live return
value, and only the fixed DROM input 'v', NUL is used. -/
structure Preserves (b c : C3.Board) (p o u : Nat) : Prop where
  resume : Point c (read b.cpu 1)
  mem : Memory c p o u
  stack : read c.cpu 2 = read b.cpu 2
  s0 : read c.cpu 8 = read b.cpu 8
  s1 : read c.cpu 9 = read b.cpu 9
  s2 : read c.cpu 18 = read b.cpu 18
  localWord : ∀ i, i ∈ [16,20,24,28] → C3.load c (p+i) 4 = C3.load b (p+i) 4

structure ABI where
  uart : C3.Board → C3.Board
  logger : C3.Board → C3.Board
  strlen : C3.Board → C3.Board
  writeReturns : ∀ {b p o u v}, Memory b p o u → live b → UART b u v →
    Preserves b (uart b) p o u
  logReturns : ∀ {b p o u}, Memory b p o u → Point b 0x4200f380 →
    read b.cpu 14 = 0x3c0b4e8c → Preserves b (logger b) p o u
  lengthReturns : ∀ {b p o u}, Memory b p o u → Point b 0x40000374 →
    read b.cpu 10 = 0x3c0b4e8c → Preserves b (strlen b) p o u ∧ read (strlen b).cpu 10 = 1

private theorem returned {b p o u} (v) (m : Memory b p o u) (ok : live b) :
    Preserves b (reg b 10 v (read b.cpu 1)) p o u :=
  ⟨⟨rfl,ok⟩,m.same rfl rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩

/-- A concrete conforming environment for the nonvacuity checks. -/
def simple : ABI where
  uart b := reg b 10 0 (read b.cpu 1)
  logger b := reg b 10 0 (read b.cpu 1)
  strlen b := reg b 10 1 (read b.cpu 1)
  writeReturns m h _ := returned 0 m h
  logReturns m pt _ := returned 0 m pt.ready
  lengthReturns m pt _ := ⟨returned 1 m pt.ready,rfl⟩

def Registered (env : ABI) (b timer : C3.Board) (o u : Nat) :=
  ∃ lf, Path b lf ∧ UART lf u 10 ∧ Path (env.uart lf) timer ∧ Scheduled timer o

theorem register {b m count p u} (env : ABI) (pt : AtRequest m b count)
    (layout : Space p m.obj u) (sp : m.sp = p+64) (ram : Memory b p m.obj u) :
    ∃ timer, Registered env b timer m.obj u := by
  obtain ⟨w,a,entry,r,s,x,d,l,link,_,_⟩ :=
    sendRequest layout ram pt.point (pt.sp.trans sp) pt.obj pt.arg pt.link
  obtain ⟨lf,g,e,m',s',ra,device,buf,n,x',byte,saved⟩ :=
    writeLF layout r entry s d l link x (by decide)
  have serial : UART lf u 10 := ⟨e.site,device,n,by rw [buf]; exact byte⟩
  have h := env.writeReturns m' e.ready serial
  obtain ⟨t,path,site,_,obj,id,delay,slot,fn,cap⟩ := registerTimer layout h.mem
    (ra ▸ h.resume) (h.stack.trans s') (h.s0.trans x')
    ((h.localWord 28 (by decide)).trans saved)
  exact ⟨t,lf,.seq a g,serial,path,site.site,obj,id,delay,
    by rw [slot]; exact fn,by rw [slot]; exact cap⟩

/-- The scheduler calls the registered function with a copy of its capture.
Service time, argument address, scratch stack and other state may all vary.
The component remains active and the UART still belongs to it. -/
structure Service (timer cb : C3.Board) (p o u : Nat) : Prop where
  runnable : live cb
  pc : C3.load timer (read timer.cpu 13) 4 = some cb.cpu.pc
  arg : C3.load cb (read cb.cpu 10 + 4) 4 = C3.load timer (read timer.cpu 13 + 4) 4
  inRAM : read cb.cpu 10 + 4 < 2147483648
  stack : read cb.cpu 2 = p+32
  layout : Space p o u
  mem : Memory cb p o u

def Command (env : ABI) (cb : C3.Board) (u : Nat) :=
  ∃ log len v lf, Path cb log ∧ log.cpu.pc = 0x4200f380 ∧
    Path (env.logger log) len ∧ len.cpu.pc = 0x40000374 ∧
    read len.cpu 10 = 0x3c0b4e8c ∧ C3.load len 0x3c0b4e8c 1 = some 118 ∧
    C3.load len 0x3c0b4e8d 1 = some 0 ∧ Path (env.strlen len) v ∧
    UART v u 118 ∧ Path (env.uart v) lf ∧ UART lf u 10

private theorem bounded (b : C3.Board) (i : Reg) : read b.cpu i < 4294967296 := by
  unfold Machine.RiscV.read
  split
  · decide
  · exact Nat.mod_lt _ (by decide)

theorem emit {t cb p o u} (env : ABI) (sched : Scheduled t o) (run : Service t cb p o u) :
    Command env cb u := by
  obtain ⟨_,_,_,_,fn,cap⟩ := sched
  have pc := Option.some.inj (run.pc.symm.trans fn)
  have layout := run.layout
  obtain ⟨log,a,pt,m,sp,ra,s0,s2,fmt,x,y,z,k⟩ :=
    enterCommand layout run.mem ⟨pc,run.runnable⟩ rfl run.stack rfl rfl rfl rfl
      run.inRAM (run.arg.trans cap) (bounded cb 8) (bounded cb 18) (bounded cb 1) (bounded cb 9)
  have h := env.logReturns m pt fmt
  obtain ⟨len,g,e,m',stack,link,x8,x18,x9,src,r,w⟩ :=
    commandLength layout h.mem (ra ▸ h.resume) (h.s0.trans s0) (h.s2.trans s2) (h.stack.trans sp)
  obtain ⟨j,n⟩ := env.lengthReturns m' e src
  obtain ⟨v,path,first,mv,sv,rv,xv,d,buf,size,rr,ww⟩ :=
    writeVersion layout j.mem (link ▸ j.resume) (j.s0.trans x8) (j.s2.trans x18)
      (j.stack.trans stack) (j.s1.trans x9) n
  have serial : UART v u 118 := ⟨first.site,d,size,by rw [buf]; exact mv.version⟩
  have q := env.writeReturns mv first.ready serial
  have frame (i) (hi : i ∈ [16,20,24,28]) :
      C3.load (env.uart v) (p+i) 4 = C3.load log (p+i) 4 := by
    rw [q.localWord i hi,equalLoad rr ww,j.localWord i hi,equalLoad r w,h.localWord i hi]
  obtain ⟨last,f,pl,ml,sl,rl,xl,dl,bl⟩ := trailingLF layout q.mem (rv ▸ q.resume)
    (q.s0.trans xv) (q.stack.trans sv) (bounded cb 8) (bounded cb 18) (bounded cb 1)
    (bounded cb 9) ((frame 24 (by decide)).trans x) ((frame 28 (by decide)).trans z)
    ((frame 20 (by decide)).trans k) ((frame 16 (by decide)).trans y)
  obtain ⟨lf,l,ptlf,_,_,_,dev,addr,lenLF,_,byte,_⟩ :=
    writeLF layout ml pl sl dl bl rl xl (bounded cb 1)
  exact ⟨log,len,v,lf,a,pt.site,g,e.site,src,m'.version,m'.nul,path,serial,.seq f l,
    ptlf.site,dev,lenLF,by rw [addr]; exact byte⟩

/-- Registration is unconditional in the active case. Emission requires
service of this capture. A cancelled timeout makes no emission promise. -/
def Refresh (env : ABI) (m : Layout) (b : C3.Board) (u count : Nat) :=
  ∃ req timer, Path b req ∧ AtRequest m req count ∧ Registered env req timer m.obj u ∧
    ∀ cb p, Service timer cb p m.obj u → Command env cb u

theorem continueRequest {m : Layout} {p u count b} (env : ABI)
    (layout : Space p m.obj u) (stack : m.sp = p+64) (ram : Memory b p m.obj u)
    (reach : ∃ req, Path b req ∧ Frame m b req ∧ AtRequest m req count) :
    Refresh env m b u count := by
  obtain ⟨req,a,f,h⟩ := reach
  obtain ⟨t,s⟩ := register env h layout stack (ram.afterParse layout stack f)
  refine ⟨req,t,a,h,s,?_⟩
  obtain ⟨_,_,_,_,sched⟩ := s
  exact fun _ _ run => emit env sched run

theorem compiledRefresh {m : Layout} {json : Bool} {n old p u : Nat} {ram other}
    (env : ABI) (bs : List Nat)
    (source : line + width json = m.src)
    (size : n = width json + bs.length) (extent : m.src+bs.length = m.limit)
    (input : Bytes (before m json n ram other) m.src bs)
    (previous : C3.load (before m json n ram other) (m.obj+28) 4 = some old)
    (wp : C3.mapped (before m json n ram other) (m.sp+8) 4 true = true)
    (wr : C3.mapped (before m json n ram other) (m.sp+12) 4 true = true)
    (bound : old < modulus) (positive : 0 < decimal (digits bs))
    (restart : decimal (digits bs) ≤ old)
    (layout : Space p m.obj u) (stack : m.sp = p+64)
    (mem : Memory (before m json n ram other) p m.obj u) :
    Refresh env m (before m json n ram other) u (decimal (digits bs)) :=
  continueRequest env layout stack mem
    (compiledReading bs source size extent input previous wp wr bound positive restart)

namespace Checked
open EmonRestartReading.Examples

theorem restarts (env : ABI) :
    Refresh env shortLayout shortInput EmonBinary.uart 42 ∧
    Refresh env jsonLayout jsonInput EmonBinary.uart 42 ∧
    Refresh env fallbackLayout fallbackInput EmonBinary.uart 999999999 :=
  ⟨continueRequest env space rfl shortMemory shortRequest,
   continueRequest env space rfl jsonMemory jsonRequest,
   continueRequest env space rfl fallbackMemory cutoffRequest⟩

/-- A distinct callback stack and capture location. The registering
frame may be completely gone by the time of invocation. -/
def callbackBase := bottom + 0x200
def capture := 0x3fca6000

/-- The two scratch frames and the copied capture are modeled allocations
above the linked BSS end. The component, line (including its terminator),
line length and UART all fit in their linked storage slots. -/
theorem allocations :
    0x3fc92110 ≤ EmonBinary.obj ∧ EmonBinary.obj+28+4 = EmonBinary.line ∧
    EmonBinary.line+1025 ≤ EmonBinary.obj+0x422 ∧
    EmonBinary.obj+0x422+2 ≤ EmonBinary.obj+1088 ∧
    EmonBinary.obj+1088 = EmonBinary.uart ∧ EmonBinary.uart+72 ≤ 0x3fc9a180 ∧
    0x3fc9a180 ≤ 0x3fca0000 ∧ 0x3fca0000 ≤ bottom ∧ bottom%16 = 0 ∧ bottom+96 ≤ callbackBase ∧
    callbackBase%16 = 0 ∧ callbackBase+96 ≤ capture ∧
    capture%4 = 0 ∧ capture+8 ≤ 0x3fcc0000 := by decide +kernel

def later : C3.Board :=
  {shortInput with
    cpu := {initial with pc := 0x42011522, regs := fun i =>
      if i = 2 then callbackBase+32 else if i = 10 then capture else 0}
    regions := ⟨⟨callbackBase,96,true⟩,""⟩ :: ⟨⟨capture,8,false⟩,"22150142984ec93f"⟩ :: shortInput.regions}

theorem serviced {t} (scheduled : Scheduled t EmonBinary.obj) :
    Service t later callbackBase EmonBinary.obj EmonBinary.uart := by
  obtain ⟨_,_,_,_,fn,cap⟩ := scheduled
  refine ⟨rfl,fn,?_,by decide +kernel,rfl,by constructor <;> decide +kernel,?_⟩
  · rw [cap]; decide +kernel
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> try decide +kernel

theorem nonvacuous (env : ABI) :
    ∃ req timer, Path shortInput req ∧ Registered env req timer EmonBinary.obj EmonBinary.uart ∧
      Service timer later callbackBase EmonBinary.obj EmonBinary.uart ∧ Command env later EmonBinary.uart := by
  obtain ⟨req,t,a,_,s,r⟩ := (restarts env).1
  have sched : Scheduled t EmonBinary.obj := by obtain ⟨_,_,_,_,h⟩ := s; exact h
  exact ⟨req,t,a,s,serviced sched,r _ _ (serviced sched)⟩

end Checked
#print axioms compiledRefresh
#print axioms Checked.nonvacuous
end EmonTimer
