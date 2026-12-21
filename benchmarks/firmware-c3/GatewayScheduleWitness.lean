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

def prepare : Option Permit := do
  let count ← runN producerGuard init 22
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

def measure (pushed : C3.Board) : Option { out : C3.Board //
    ∃ b, Handoff blocks pushed b ∧ GatewayAdmissionSchedule.Observation blocks b out 1 ∧
      out.cpu.pc = 0x4205406c } := do
  let lo ← position pushed (q+8) first
  let hi ← position pushed (q+24) second
  let start := GatewayQueueScenario.setRegs pushed consumerGuard.entry fun r =>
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

def schedule : Option { out : C3.Board // Schedule (initial blocks init) beats (finalState out) } := do
  let p ← prepare
  let sLo ← position p.start (q+8) first
  let sHi ← position p.start (q+24) first
  let eLo ← position p.finish (q+8) first
  let eHi ← position p.finish (q+24) first
  let a ← push
  let pLo ← position a.val.1 (q+8) first
  let pHi ← position a.val.1 (q+24) first
  let m ← measure a.val.2
  let mLo ← position m.val (q+8) first
  let mHi ← position m.val (q+24) second
  let r ← remove a.val.2
  let rLo ← position r.val.1 (q+8) first
  let rHi ← position r.val.1 (q+24) second
  let c ← classify r.val.2
  if h : C3.load p.start cached 4 = C3.load init cached 4 ∧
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
      let removedState : GatewayAdmissionSchedule.State := ⟨blocks,r.val.2,drained,cleared⟩
      have firstGap : Handoff blocks init p.start :=
        ⟨same initLo sLo.down,same initHi sHi.down,emptyKeep initLo initHi⟩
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
      unfold beats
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
