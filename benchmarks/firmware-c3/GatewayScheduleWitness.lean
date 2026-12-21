import GatewayAdmissionWitness
import GatewayAdmissionSchedule

/-! From the producer's pre-lock gates through a drain and parser failure
on the same memory. The earlier guarded service witness also supplies
the mutex, reader and commit runs. Here the actual call prefixes supply
the producer permit and the consumer measurement required by Schedule. -/
namespace GatewayScheduleWitness
open RV2Lean Machine.RiscV GatewayQueueLocal GatewayGuard GatewayDeque
open GatewayService GatewayGuardService GatewayLedger GatewayAdmissionWitness
open GatewayAdmissionSchedule
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

local instance (b : C3.Board) : Decidable (GatewayFIFO.ready b) := by
  unfold GatewayFIFO.ready
  infer_instance

def prepareAt (b0 : C3.Board) : Option Permit := do
  let count ← runN producerGuard b0 22
  let slot ← runN producerCount count 2
  let next ← runN GatewayPublishImage.nextSlot slot 4
  let back ← runN producerCount next 1
  let start ← runN producerGuard back 1
  match branch : C3.step producerGuard start .run with
  | none => none
  | some check =>
    match run : runN producerCount check 3 with
    | none => none
    | some result =>
      if h : start.cpu.pc = 0x42055460 ∧ GatewayFIFO.ready start ∧
          check.cpu.pc = 0x420554a2 ∧ read check.cpu 3 = 0x3fc95000 ∧
          C3.load check cached 4 = some 0 ∧ result.cpu.pc = 0x420554d4 then
        return ⟨start,check,result,0,h.1,h.2.1,branch,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
          by decide,run,h.2.2.2.2.2⟩
      else none

def prepare := prepareAt init

/-- Producer continuation after the actual cursor store. Run the give
caller, validate the handle and all arguments, return via the link, then
run the temporary inline-string destructor and canary check. -/
def giveProducer : C.Image := ⟨0x42055562,0x42055562,
  [.full (0x03,0xa5,0x44,0xc6),.half 0x81 0x46,.half 0x01 0x46,.half 0x81 0x45,
   .full (0x97,0x60,0x33,0xfe),.full (0xe7,0x80,0x00,0xf1),.half 0x05 0x44,.half 0xd9 0xb7]⟩

def unlock (pushed : C3.Board) : Option C3.Board := do
  let give ← runN giveProducer pushed 6
  guard (read give.cpu 10 == handle && read give.cpu 11 == 0 && read give.cpu 12 == 0 &&
    read give.cpu 13 == 0 && read give.cpu 1 == 0x42055574)
  let returned ← abi give 0x4038b47c 1
  let drop ← runN giveProducer returned 2
  let call ← runN producerTake drop 2
  guard (call.cpu.pc == dispose.entry && read call.cpu 10 == stack-80+20)
  let disposed ← runN dispose call 5
  let done ← runN producerTake disposed 1
  let canary ← runN producerLog done 5
  let out ← runN producerExit canary 8
  guard (out.cpu.pc == caller && read out.cpu 2 == stack && read out.cpu 10 == 1)
  return out

def measure (pushed : C3.Board) : Option { out : C3.Board //
    ∃ b, Handoff blocks pushed b ∧ GatewayAdmissionSchedule.Observation blocks b out 1 ∧
      out.cpu.pc = 0x4205406c } := do
  let lo ← position pushed (q+8) first
  let hi ← position pushed (q+24) second
  let returned ← unlock pushed
  let start := GatewayQueueScenario.setRegs returned consumerGuard.entry fun r =>
    if r = 1 then caller else if r = 2 then stack else if r = 3 then 0x3fc95000 else 0
  let b ← runN consumerGuard start 16
  let l ← position b (q+8) first
  let r ← position b (q+24) second
  match d : runN GatewayEdge.distance b 23 with
  | none => none
  | some measured =>
    match t : runN consumerGuard measured 6 with
    | none => none
    | some out =>
      if h : b.cpu.pc = 0x420523b0 ∧ GatewayFIFO.ready b ∧
          read b.cpu 11 = q+8 ∧ read b.cpu 10 = q+24 ∧
          read b.cpu 1 = 0x42054054 ∧ read b.cpu 3 = 0x3fc95000 ∧
          C3.load b highWater 4 = some 0 ∧ C3.mapped b cached 4 true = true ∧
          C3.mapped b highWater 4 true = true ∧ out.cpu.pc = 0x4205406c ∧
          GatewayPayload.payload b front = GatewayPayload.payload pushed front ∧
          GatewayPayload.payload out front = GatewayPayload.payload b front then
        return ⟨out,by
          obtain ⟨pc,live,f,e,ra,gp,prev,w,v,exit,before,after⟩ := h
          exact ⟨b,⟨same lo.down l.down,same hi.down r.down,hold lo.down hi.down before⟩,
            ⟨⟨first,second,[first],0,measured,l.down,r.down,.cons (.nil _),rfl,pc,live,
              f,e,ra,gp,by decide,by decide,by decide,by decide,by decide,prev,by decide,w,v,d,t⟩,
              hold l.down r.down after⟩,exit⟩⟩
      else none

def beats : List Beat :=
  [none,some (.push entry),none,some (.pop entry),some (.outcome entry .parseFailed)]

def finalState (b : C3.Board) : GatewayAdmissionSchedule.State :=
  { blocks, board := b, counters := finished, waiting := (({} : Waiting).set 0 none) }

def itinerary (item : Record) (result : GatewayLedger.Outcome) : List Beat :=
  [none,some (.push item),none,some (.pop item),some (.outcome item result)]

/-- Both consumer outcomes use precisely the same checks on the permit,
measurement, memory handoffs, cache, and physical push and pop paths.
The continuation functions receive the corresponding gate's output. -/
def scheduleWith (b0 : C3.Board) (lo : At blocks b0 (q+8) first) (hi : At blocks b0 (q+24) first)
    (bytes : List Nat) (positive : bytes ≠ []) (result : GatewayLedger.Outcome)
    (producerLock copy : C3.Board → Option C3.Board)
    (consumerLock : C3.Board → C3.Board → Option C3.Board)
    (parse : C3.Board → Option C3.Board)
    (complete : (b : C3.Board) → Option { out : C3.Board //
      Checked blocks b ⟨1,1,some ⟨0,front,bytes⟩⟩
        (.outcome ⟨0,front,bytes⟩ result) blocks out finished }) :
    Option { out : C3.Board // Schedule (initial blocks b0)
      (itinerary ⟨0,front,bytes⟩ result) (finalState out) } := do
  let p ← prepareAt b0
  let sLo ← position p.start (q+8) first
  let sHi ← position p.start (q+24) first
  let eLo ← position p.finish (q+8) first
  let eHi ← position p.finish (q+24) first
  let a ← pushWith b0 lo hi bytes positive (producerLock p.finish) copy
  let pLo ← position a.val.1 (q+8) first
  let pHi ← position a.val.1 (q+24) first
  let m ← measure a.val.2
  let mLo ← position m.val (q+8) first
  let mHi ← position m.val (q+24) second
  let r ← removeWith bytes a.val.2 (consumerLock a.val.2 m.val) parse
  let rLo ← position r.val.1 (q+8) first
  let rHi ← position r.val.1 (q+24) second
  let c ← complete r.val.2
  if h : C3.load p.start cached 4 = C3.load b0 cached 4 ∧
      C3.load a.val.1 cached 4 = C3.load p.finish cached 4 ∧
      C3.load a.val.2 cached 4 = C3.load p.finish cached 4 ∧
      C3.load r.val.1 cached 4 = C3.load m.val cached 4 ∧
      C3.load r.val.2 cached 4 = C3.load m.val cached 4 ∧
      C3.load c.val cached 4 = C3.load r.val.2 cached 4 ∧
      GatewayPayload.payload r.val.1 front = GatewayPayload.payload m.val front then
    return ⟨c.val,by
      obtain ⟨start,before,after,take,post,done,payload⟩ := h
      obtain ⟨b,gap,obs,exit⟩ := m.property
      let w := ({} : Waiting).set 0 (some p)
      let cleared := w.set 0 none
      let addedState : GatewayAdmissionSchedule.State := ⟨blocks,a.val.2,added,cleared⟩
      let removedState : GatewayAdmissionSchedule.State := ⟨blocks,r.val.2,⟨1,1,some ⟨0,front,bytes⟩⟩,cleared⟩
      have firstGap : Handoff blocks b0 p.start :=
        ⟨same lo sLo.down,same hi sHi.down,emptyKeep lo hi⟩
      have pushGap : Handoff blocks p.finish a.val.1 :=
        ⟨same eLo.down pLo.down,same eHi.down pHi.down,emptyKeep eLo.down eHi.down⟩
      have popGap : Handoff blocks m.val r.val.1 :=
        ⟨same mLo.down rLo.down,same mHi.down rHi.down,hold mLo.down mHi.down payload⟩
      have self : Handoff blocks r.val.2 r.val.2 :=
        ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
      have eq : cleared = ({} : Waiting).set 0 none := by
        unfold cleared w Waiting.set
        simp
        funext k; by_cases hk : k = 0 <;> simp [hk]
      unfold itinerary
      refine .more (.prepare 0 p rfl firstGap start) ?_
      refine .more (b := addedState) (.visible (.put (id := 0) (p := p) rfl)
        pushGap a.property.2 before after) ?_
      refine .more (.measure rfl rfl gap obs exit) ?_
      refine .more (b := removedState) (.visible (.take (n := 1) rfl)
        popGap r.property.2 take post) ?_
      have endEq : finalState c.val = ⟨blocks,c.val,finished,cleared⟩ := by rw [eq]; rfl
      rw [endEq]
      exact .more (.visible (z := ⟨blocks,c.val,finished,cleared⟩) .classify self c.property rfl done) .stop⟩
  else none

def schedule : Option { out : C3.Board // Schedule (initial blocks init) beats (finalState out) } :=
  scheduleWith init initLo initHi GatewayJSON.json.payload (by decide) .parseFailed
    (fun _ => producerLocked) copied (fun pushed _ => consumerLocked pushed) enterPop classify

theorem nonempty : schedule.isSome = true := by rfl

theorem compiledSchedule :
    ∃ out, Schedule (initial blocks init) beats (finalState out) ∧
      ∀ k, ∃ a t, Certified (initial blocks init) {} (beats.take k) a t ∧
        Schedule a (beats.drop k) (finalState out) ∧ Valid a t ∧
        t.removed ++ t.pending = t.pushed ∧
        t.classified.map Prod.fst ++ a.counters.active.toList = t.removed := by
  have path := (schedule.get nonempty).property
  refine ⟨_,path,fun k => ?_⟩
  obtain ⟨a,t,cert,tail,_,valid,_,order,account,_⟩ :=
    everyPrefix initLo initHi rfl path k
  exact ⟨a,t,cert,tail,valid,order,account⟩

#print axioms compiledSchedule
end GatewayScheduleWitness
