import GatewayScheduleWitness
import GatewayFixtureLayout

/-! An end-to-end instance of the schedule with an actual dispatch return.
The serializer, document allocation, parser and semaphore calls are ABI
models. The two error conversions, release caller, dispatch and its return
branch execute from the same memory that saw the push and removal. -/

namespace GatewayScheduleDispatch
open RV2Lean Machine.RiscV GatewayQueueLocal GatewayQueueScenario GatewayGuard GatewayDeque
open GatewayService GatewayGuardService GatewayLedger GatewayAdmissionWitness
open GatewayAdmissionSchedule
open GatewayPublishJoined (pool slot afterParser errorConversion)
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def startBoard : C3.Board := {init with regions := init.regions ++ [
    ⟨⟨pool,1024,true⟩,""⟩, GatewayPublishImage.originKey, GatewayPublishImage.topicKey,
    ⟨⟨0x3fc9acc8,4,false⟩,"00000000"⟩]}

def data := GatewayPublishJoined.fixture.payload

def serializeTopic (b : C3.Board) : Option C3.Board := do
  let start ← abi b 0x42054950 11
  let obj := stack - 80 + 20
  guard (C3.load start obj 4 == some (obj+8))
  let a ← C3.store start (obj+8) 4 0x6f74227b
  let b ← C3.store a (obj+12) 4 0x22636970
  let c ← C3.store b (obj+16) 4 0x007d313a
  C3.store c (obj+4) 4 11

def lockPush (size : C3.Board) : Option C3.Board := do
  let serialized ← serializeTopic (← runN producerTake size 10)
  let take ← runN producerTake serialized 7
  guard (read take.cpu 10 == handle && read take.cpu 11 == 25)
  abi take 0x4038ba60 1

def lockPop (branch : C3.Board) : Option C3.Board := do
  let construct ← runN consumerTake branch 4
  guard (read construct.cpu 10 == sp+32 && read construct.cpu 11 == 1024)
  let b ← abi construct 0x4203721a 0
  let b ← C3.store b (sp+40) 4 pool
  let b ← C3.store b (sp+44) 4 pool
  let b ← C3.store b (sp+48) 4 (pool+1024)
  let b ← C3.store b (sp+52) 4 (pool+1024)
  let convert ← runN consumerTake b 3
  guard (read convert.cpu 10 == sp+40)
  let b ← abi convert 0x42045280 (sp+64)
  let converted := {b with cpu := write b.cpu 11 (sp+40)}
  let take ← runN consumerTake converted 8
  guard (read take.cpu 10 == handle && read take.cpu 11 == 3000)
  abi take 0x4038ba60 1

def modelTopic (b : C3.Board) : Option C3.Board := do
  guard (b.cpu.pc == parserEntry && read b.cpu 1 == afterParser.entry &&
    read b.cpu 10 == sp+84 && read b.cpu 11 == sp+64 &&
    C3.load b (sp+104) 4 == some (front+8) && C3.load b (sp+108) 4 == some (front+19) &&
    C3.load b (sp+44) 4 == some pool && C3.load b (sp+48) 4 == some (pool+1024))
  let [123,34,k0,k1,k2,k3,k4,34,58,d,125] ← GatewayPayload.reader b sp | none
  guard ([k0,k1,k2,k3,k4] == [116,111,112,105,99] && d >= 48 && d <= 57)
  let b ← C3.store b pool 4 (k0+256*k1+65536*k2+16777216*k3)
  let b ← C3.store b (pool+4) 4 k4
  let b ← C3.store b slot 4 (d-48)
  let b ← C3.store b (slot+4) 4 0
  let b ← C3.store b (slot+8) 4 0x88
  let b ← C3.store b (slot+12) 4 pool
  let b ← C3.store b (sp+44) 4 (pool+6)
  let b ← C3.store b (sp+48) 4 slot
  let b ← C3.store b (sp+64) 4 slot
  let b ← C3.store b (sp+68) 4 slot
  let b ← C3.store b (sp+72) 1 0x20
  let b ← C3.store b (sp+184) 4 0
  abi b parserEntry 1

def popTopic (parser : C3.Board) : Option C3.Board := do
  let returned ← modelTopic parser
  let setup ← C3Segments.run [afterParser,errorConversion] returned (List.replicate 15 .run)
  guard (setup.cpu.pc == popCaller.entry)
  let call ← runN popCaller setup 2
  runN GatewayEdge.popFull call 3

def copyTopic (selected : C3.Board) : Option C3.Board := do
  let ctor ← runN pushCaller selected 1
  guard (ctor.cpu.pc == copyCtor.entry && read ctor.cpu 10 == front)
  C3Segments.run ([copyCtor,copyOne] ++ GatewayJSON.json.extraCode) ctor (List.replicate 69 .run)

theorem startLo : At blocks startBoard (q+8) first := ⟨by decide,rfl,rfl,rfl,rfl⟩
theorem startHi : At blocks startBoard (q+24) first := ⟨by decide,rfl,rfl,rfl,rfl⟩

def topic : Record := ⟨0,front,data⟩
def pending : Counters := ⟨1,1,some topic⟩

local instance (b : C3.Board) : Decidable (GatewayPublish.ready b) := by
  unfold GatewayPublish.ready
  infer_instance

def dispatch (gate : C3.Board) : Option C3.Board :=
  GatewayPublish.enter gate >>= fun b =>
    C3Segments.run GatewayPublishImage.body b (List.replicate 201 .run)

def failed (last : C3.Board) : Option { out : C3.Board //
    Checked blocks last pending (.outcome topic (.attempted false)) blocks out finished } := do
  let lo ← position last (q+8) second
  let hi ← position last (q+24) second
  let gate ← release last
  match ran : dispatch gate with
  | none => none
  | some ret =>
    let rLo ← position ret (q+8) second
    let rHi ← position ret (q+24) second
    if h : gate.cpu.pc = 0x42054156 ∧ GatewayPublish.ready gate ∧ read gate.cpu 10 = 0 ∧
        ret.cpu.pc = 0x42054188 ∧ GatewayPublish.ready ret ∧ read ret.cpu 10 = 0 then
      return ⟨GatewayParseDispatch.setPC ret 0x420540bc,by
        obtain ⟨pc,live,ok,site,ready,zero⟩ := h
        have returned : GatewayPublish.Returned gate ret GatewayPublishImage.body
            (List.replicate 201 .run) := ⟨ran,site,ready,by rw [List.length_replicate]⟩
        have complete : GatewayOrderedDispatch.Completion last gate ret
            (GatewayParseDispatch.setPC ret 0x420540bc) (List.replicate 201 .run) 0 := by
          refine ⟨pc,live,fun _ => ⟨returned,fun bad => (bad zero).elim⟩,?_,?_,?_⟩
          · simpa only [ite_eq_left ok] using same lo.down rLo.down
          · simpa only [ite_eq_left ok] using same hi.down rHi.down
          · rw [GatewayPublishFIFO.endAt,ite_eq_left ok,GatewayPublish.counterEffect]
            simp only [zero,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false]
            refine ⟨rfl,?_,rfl,rfl⟩
            rw [GatewayDispatchReturn.branch ret site ready,ite_eq_left zero]
            rfl
        have label : GatewayPublish.result gate ret = .attempted false := by
          simp [GatewayPublish.result,ok,zero]
        rw [←label]
        exact .complete (.complete (c := pending) rfl complete (emptyKeep lo.down hi.down))⟩
    else none

def schedule := GatewayScheduleWitness.scheduleWith startBoard startLo startHi data
  (by decide) (.attempted false) lockPush copyTopic (fun _ => lockPop) popTopic failed

def beats := GatewayScheduleWitness.itinerary topic (.attempted false)

/-- Check the return branch, consumed integer and restored state word
on the final schedule board, in the same kernel reduction. -/
def summary (b : C3.Board) :=
  (b.cpu.pc,C3.load b slot 4,C3.load b stateWord 4,C3.load b GatewayDispatchReturn.counterAddr 4)

def expected := (0x420540bc,some 1,some 0,some 0)

theorem executed : schedule.map (fun out => summary out.val) = some expected := by rfl

theorem compiledDispatch :
    GatewayFixtureLayout.check startBoard.regions = true ∧
    ∃ out t, Schedule (initial blocks startBoard) beats (GatewayScheduleWitness.finalState out) ∧
      Certified (initial blocks startBoard) {} beats (GatewayScheduleWitness.finalState out) t ∧
      summary out = expected ∧ t.pushed = [topic] ∧ t.removed = [topic] ∧
      t.classified = [(topic,.attempted false)] ∧ t.pending = [] ∧ t.inflight = [] ∧
      t.rejections = [] := by
  have run := executed
  refine ⟨by decide +kernel,?_⟩
  cases path : schedule with
  | none => rw [path] at run; contradiction
  | some result =>
    rw [path,Option.map_some] at run
    have initValid : Valid (initial blocks startBoard) {} :=
      ⟨⟨⟨_,_,_,startLo,startHi,.nil _,rfl⟩,by simp,rfl,rfl,rfl,rfl,rfl⟩,
        0,rfl,by simp,fun _ h => by contradiction⟩
    obtain ⟨t,ledger,_,cert⟩ := result.property.run initValid
    have expectedLedger : GatewayLedger.run {} (beats.filterMap id) =
        some {pushed := [topic], removed := [topic], classified := [(topic,.attempted false)]} :=
      by decide
    obtain rfl := Option.some.inj (ledger.symm.trans expectedLedger)
    exact ⟨_,_,result.property,cert,Option.some.inj run,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms compiledDispatch
end GatewayScheduleDispatch
