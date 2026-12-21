import GatewayAdmissionSchedule
import GatewayAdmissionWitness

/-!
A scheduled suffix with fixture register handoffs. Start at eighteen
resident strings, a producer observing seventeen, and no active removal.
After the drainer refreshes the word and removes a record, a different
call is rejected at the full branch with only seventeen records resident.
The first producer can still resume. Task starts and the path that filled
the initial queue are outside this example.
-/
namespace GatewayAdmissionRace
open RV2Lean Machine.RiscV GatewayQueueLocal GatewayQueueScenario GatewayGuard GatewayDeque
open GatewayService GatewayGuardService GatewayLedger GatewayJSON GatewayAdmissionWitness
open GatewayAdmissionSchedule GatewayAdmission
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

def pos (n : Nat) : Pos := ⟨0x3fc85008,n⟩
def positions := (List.range 18).map pos
def recs : List Record :=
  (List.range 18).map fun i => ⟨i,(pos i).slot blocks,json.payload⟩
def ledger : Ledger Record := {pushed := recs, pending := recs}
def history : Counters := {issued := 18}
def busy : Counters := {issued := 18,retired := 1,active := some entry}

-- Inline pointers in little-endian order, one per distinct 24-byte string.
def pointers : List String :=
  ["0830c83f","2030c83f","3830c83f","5030c83f","6830c83f","8030c83f",
   "9830c83f","b030c83f","c830c83f","e030c83f","f830c83f","1031c83f",
   "2831c83f","4031c83f","5831c83f","7031c83f","8831c83f","a031c83f"]

def fixture : C3.Board :=
  let b := board true true "11000000" "b031c83f"
  let cells := pointers.zipIdx.map fun (hex,i) =>
    (⟨⟨front+24*i,24,true⟩,hex ++ "070000007b2276223a317d"⟩ : DataSegment)
  let memory := {b with regions := [⟨⟨stack-512,288,true⟩,""⟩] ++ b.regions ++ cells}
  st memory highWater 17 0x42055460

def start : GatewayAdmissionSchedule.State := ⟨blocks,fixture,history,{}⟩

private theorem span : Segment first positions (pos 18) := by
  change Segment first [pos 0,pos 1,pos 2,pos 3,pos 4,pos 5,pos 6,pos 7,pos 8,
    pos 9,pos 10,pos 11,pos 12,pos 13,pos 14,pos 15,pos 16,pos 17] (pos 18)
  iterate 18 apply Segment.cons
  exact .nil _

private theorem uniqueSeg {a xs ys z} (l : Segment a xs z) (r : Segment a ys z) : xs = ys := by
  obtain ⟨_,off,len⟩ := segmentLength l
  obtain ⟨_,off',len'⟩ := segmentLength r
  have size : xs.length = ys.length := by omega
  clear off len off' len'
  induction l generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp size.symm).symm
  | cons _ ih =>
    cases r with
    | nil => simp at size
    | cons tail =>
      exact congrArg (List.cons _) (ih tail (by simpa using size))

private theorem slots {b xs} (l : At blocks b (q+8) first)
    (u : At blocks b (q+24) (pos 18)) (r : GatewayRelocation.Resident blocks b xs) :
    xs = recs.map Record.slot := by
  obtain ⟨a,z,ps,lo,hi,seg,rfl⟩ := r
  obtain rfl := lo.unique l
  obtain rfl := hi.unique u
  rw [uniqueSeg seg span]
  rfl

def contents (b : C3.Board) := recs.all fun x => GatewayPayload.payload b x.slot == some x.bytes

private theorem stored {b} (ok : contents b = true) :
    ∀ x ∈ recs, GatewayPayload.payload b x.slot = some x.bytes := by
  intro x hx
  exact eq_of_beq (List.all_eq_true.mp ok x hx)

private theorem keep {b out k} (l : At blocks b (q+8) first)
    (u : At blocks b (q+24) (pos 18)) (left : contents b = true) (right : contents out = true) :
    Keep blocks b out k := by
  intro ps res p member
  rw [slots l u res] at member
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop member)
  exact (stored right x hx).trans (stored left x hx).symm

private theorem unchanged {b out : C3.Board} (rg : out.regions = b.regions)
    (wr : out.writes = b.writes) : Handoff blocks b out := by
  have loads := sameLoads rg wr
  refine ⟨fun a _ _ _ => loads a 4, fun a _ _ _ => loads a 4, ?_⟩
  intro _ _ p _
  simp only [GatewayPayload.payload,GatewayPayload.readBytes,loads]

private theorem initialLo : At blocks fixture (q+8) first := ⟨by decide,rfl,rfl,rfl,rfl⟩
private theorem initialHi : At blocks fixture (q+24) (pos 18) := ⟨by decide,rfl,rfl,rfl,rfl⟩
private theorem initialData : contents fixture = true := by rfl

theorem initialized : Valid start ledger :=
  ⟨⟨⟨_,_,_,initialLo,initialHi,span,rfl⟩,stored initialData,rfl,rfl,rfl,rfl,rfl⟩,
    17,rfl,by decide,fun _ h => by contradiction⟩

def atSlot := setRegs fixture 0x42055460
  (fun r => if r = 3 then 0x3fc95000 else if r = 18 then 1 else 0)

def count := jump atSlot 0x420554a2

private theorem route : C3.step producerGuard atSlot .run = some count := by
  rw [slotGate atSlot rfl rfl]
  rfl

private theorem passed : ∃ p : Permit, p.value = 17 ∧ p.start = atSlot ∧
    p.finish.regions = fixture.regions ∧ p.finish.writes = fixture.writes := by
  obtain ⟨d,run,site,_,wr,rg,_⟩ := producerCapacity (b := count) (n := 17)
    rfl rfl rfl rfl (by decide)
  have exit : d.cpu.pc = 0x420554d4 := site
  exact ⟨⟨atSlot,count,d,17,rfl,rfl,route,rfl,rfl,rfl,by decide,run,exit⟩,rfl,rfl,rg,wr⟩

noncomputable def permit := Classical.choose passed
noncomputable def pending := Waiting.set {} 0 (some permit)
noncomputable def paused : GatewayAdmissionSchedule.State := ⟨blocks,permit.finish,history,pending⟩

theorem prepare : Tick start none paused := by
  have eq : permit.start = atSlot := (Classical.choose_spec passed).2.1
  refine .prepare 0 permit rfl ?_ ?_
  · rw [eq]; exact unchanged rfl rfl
  · rw [eq]; rfl

def sampleStart := setRegs fixture 0x420523b0 fun r =>
  if r = 3 then 0x3fc95000 else if r = 11 then q+8 else if r = 10 then q+24
  else if r = 1 then 0x42054054 else 0

private theorem sampleLo : At blocks sampleStart (q+8) first :=
  initialLo.keep (fun _ _ _ _ => rfl)
private theorem sampleHi : At blocks sampleStart (q+24) (pos 18) :=
  initialHi.keep (fun _ _ _ _ => rfl)
private theorem sampleData : contents sampleStart = true := initialData

def measuring : Option { out : C3.Board // GatewayAdmissionSchedule.Observation
    blocks sampleStart out 18 ∧ out.cpu.pc = 0x4205406c ∧ contents out = true } := do
  match h : runN GatewayEdge.distance sampleStart 23 with
  | none => none
  | some mid =>
    match k : runN consumerGuard mid 6 with
    | none => none
    | some out =>
      if finish : out.cpu.pc = 0x4205406c ∧ contents out = true then
        return ⟨out,⟨⟨_,_,positions,17,mid,sampleLo,sampleHi,span,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
          by decide,by decide,by decide,by decide,by decide,rfl,by decide,rfl,rfl,h,k⟩,
          keep sampleLo sampleHi sampleData finish.2⟩,finish⟩
      else none
local instance (b : C3.Board) : Decidable (GatewayFIFO.ready b) := by
  unfold GatewayFIFO.ready
  infer_instance

def locked (b : C3.Board) := setRegs b 0x4205409c fun r =>
  if r = 10 then 1 else if r = 2 then sp else if r = 18 then sp+40
  else if r = 19 then 0x3fca2000 else 0

def removeFirst (m : C3.Board) (data : contents m = true) :
    Option { out : C3.Board // Tick ⟨blocks,m,history,{pending with drainer := some 18}⟩
      (some (.pop entry)) ⟨blocks,out,busy,pending⟩ ∧ C3.load out cached 4 = some 18 } := do
  let held := locked m
  match branch : C3.step consumerTake held .run with
  | none => none
  | some b =>
    let lo ← position b (q+8) first
    let hi ← position b (q+24) (pos 18)
    let evidence ← readerEvidence b
    -- Also run the reader with the real caller register file. Use that
    -- path for the pop and compare its range with the normalized proof.
    let actual ← C3Segments.run [parserCaller] b (List.replicate 24 .run)
    guard (C3.load actual (sp+104) 4 == some (front+8) &&
      C3.load actual (sp+108) 4 == some (front+8+7))
    let start ← enterPop actual
    let startLo ← position start (q+8) first
    let startHi ← position start (q+24) (pos 18)
    match test : runN GatewayEdge.popFull start 5 with
    | none => none
    | some selected =>
      let post ← disposed selected
      let postLo ← position post (q+8) first
      let postHi ← position post (q+24) (pos 18)
      match commit : C3.run GatewayQueueLocal.pop post [.run,.run,.run,.run] with
      | none => none
      | some out =>
        if h : held.cpu.pc = 0x4205409c ∧ GatewayFIFO.ready held ∧ b.cpu.pc = 0x420540d6 ∧
            contents out = true ∧ C3.load out cached 4 = some 18 ∧
            C3.load m cached 4 = some 18 ∧
            start.cpu.pc = 0x42051e5c ∧ GatewayFIFO.ready start ∧ read start.cpu 8 = q ∧
            read start.cpu 10 = q ∧ addr start.cpu 2 12 ≠ 0x60000000 ∧
            C3.mapped start (addr start.cpu 2 12) 4 true = true ∧
            selected.cpu.pc = 0x42051e68 ∧ GatewayFIFO.ready post ∧ post.cpu.pc = 0x42051e6c ∧
            addr post.cpu 8 8 = q+8 ∧ C3.mapped post (q+8) 4 true = true ∧
            C3.load post (addr post.cpu 2 12) 4 = some 0x4205413a then
          return ⟨out,by
            obtain ⟨pc,ready,success,afterData,now,before,site,live,base,queue,ram,write,arm,resume,after,r,w,ra⟩ := h
            have ret : GatewayExecution.PopReturn blocks first post out selected.cpu.pc := by
              rw [arm]
              exact .ordinary after r w ra commit
            have path : GatewayExecution.Prefix blocks b [.pop first] out :=
              .gap (same lo.down startLo.down) (same hi.down startHi.down)
                (.take startLo.down startHi.down (by decide) site live base queue (by decide) ram write
                  test (same startLo.down postLo.down) (same startHi.down postHi.down) resume ret .stop)
            have frame : Handoff blocks m b := by
              rw [consumerMutex held pc ready] at branch
              obtain rfl := Option.some.inj branch
              exact unchanged rfl rfl
            have memory : b.writes = m.writes ∧ b.regions = m.regions := by
              rw [consumerMutex held pc ready] at branch
              obtain rfl := Option.some.inj branch
              exact ⟨rfl,rfl⟩
            have visible : contents b = true := by
              have loads := sameLoads memory.2 memory.1
              simpa only [contents,GatewayPayload.payload,GatewayPayload.readBytes,loads] using data
            exact ⟨.visible (.take (n := 18) rfl) frame
              (.pop pc ready branch success (.take (c := history) rfl path evidence.property.1
                evidence.property.2 (keep lo.down hi.down visible afterData)))
              (sameLoads memory.2 memory.1 _ _) (now.trans before.symm),now⟩⟩
        else none


def runSuffix : Option { out : C3.Board //
    Schedule paused [none,some (.pop entry)] ⟨blocks,out,busy,pending⟩ ∧
    C3.load out cached 4 = some 18 } := do
  let m ← measuring
  let result ← removeFirst m.val m.property.2.2
  return ⟨result.val,by
    obtain ⟨_,_,rg,wr⟩ := Classical.choose_spec passed
    have gap : Handoff blocks paused.board sampleStart := unchanged rg.symm wr.symm
    exact ⟨.more (.measure rfl rfl gap m.property.1 m.property.2.1)
      (.more result.property.1 .stop),result.property.2⟩⟩

private theorem full {b : C3.Board} (word : C3.load b cached 4 = some 18) :
    ∃ out, Tick ⟨blocks,b,busy,pending⟩ (some (.reject .full)) ⟨blocks,out,busy,pending⟩ ∧
      C3.load out cached 4 = some 18 := by
  let gate := setRegs {b with cpu := fixture.cpu} 0x420554a2 (fun r => if r = 3 then 0x3fc95000 else 0)
  have gateWord : C3.load gate cached 4 = some 18 := word
  have live : GatewayFIFO.ready gate := rfl
  obtain ⟨out,run,pc,_,wr,rg,_⟩ := producerCapacity (b := gate) rfl live rfl gateWord (by decide)
  have stale : C3.load out cached 4 = C3.load b cached 4 := sameLoads rg wr _ _
  have exit : out.cpu.pc = 0x420554ac := pc
  exact ⟨out,.visible (start := gate) .full (unchanged rfl rfl)
    (.reject (.full (n := 18) rfl live rfl gateWord (by decide) run exit) (unchanged rg wr).keep)
    rfl stale,stale.trans word⟩

theorem ran : runSuffix.isSome = true := by rfl

def beats : List Beat := [none,none,some (.pop entry),some (.reject .full)]

theorem staleFull :
    ∃ a t, Certified start ledger beats a t ∧ Valid a t ∧
      t.pushed.length = 18 ∧ t.pending.length = 17 ∧ t.removed = [entry] ∧
      t.inflight = [entry] ∧ t.rejections = [.full] ∧ C3.load a.board cached 4 = some 18 ∧
      ∃ p, a.waiting.producer 0 = some p ∧ p.value = 17 := by
  obtain ⟨b,suffix,measured⟩ := runSuffix.get ran
  obtain ⟨out,reject,word⟩ := full measured
  have path : Schedule start beats ⟨blocks,out,busy,pending⟩ := by
    cases suffix with
    | more a tail =>
      cases tail with
      | more c done =>
        cases done
        exact .more prepare (.more a (.more c (.more reject .stop)))
  obtain ⟨t,run,valid,cert⟩ := path.run initialized
  have result : GatewayLedger.run ledger (beats.filterMap id) =
      some {ledger with pending := recs.tail,removed := [entry],inflight := [entry],rejections := [.full]} := by rfl
  obtain rfl := Option.some.inj (run.symm.trans result)
  exact ⟨_,_,cert,valid,rfl,rfl,rfl,rfl,rfl,word,permit,rfl,(Classical.choose_spec passed).1⟩

#print axioms staleFull
end GatewayAdmissionRace
