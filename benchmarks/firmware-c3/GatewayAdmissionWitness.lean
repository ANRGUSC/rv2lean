import GatewayGuardService
import GatewayJSON
import GatewayPublishJoined

/-!
A nonempty instance of the guard/service relation. Start at timed enqueue
and ordinary drain entries, carrying the same deque and stack memory.
ABI handoffs model the serializer, JSON constructor, conversion, mutex
and a parser failure. Both error conversions and the resulting
dispatch gate are executed. The scheduler resumes at the second caller with a fresh
register file, retaining all memory after the producer commits.
-/
namespace GatewayAdmissionWitness
open RV2Lean Machine.RiscV GatewayQueueLocal GatewayQueueScenario GatewayGuard GatewayDeque
open GatewayService GatewayGuardService GatewayLedger GatewayJSON
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

def init : C3.Board :=
  let b := board true true "00000000" "0060ca3f"
  {b with regions := [⟨⟨front,504,true⟩,""⟩, ⟨⟨stack-512,288,true⟩,""⟩] ++ b.regions}

def blocks (_ : Nat) := front
def first : Pos := ⟨0x3fca8008,0⟩
def second : Pos := first.succ
def entry : Record := ⟨0,front,json.payload⟩
def sp := stack-224

def producerLocked : Option C3.Board := do
  let count ← runN producerGuard init 22
  let slot ← runN producerCount count 2
  let next ← runN GatewayPublishImage.nextSlot slot 4
  let back ← runN producerCount next 1
  let test ← runN producerGuard back 2
  let size ← runN producerCount test 3
  guard (size.cpu.pc == 0x420554d4)
  let serialized ← serialize (← runN producerTake size 10)
  let take ← runN producerTake serialized 7
  guard (read take.cpu 10 == handle && read take.cpu 11 == 25)
  abi take 0x4038ba60 1

def consumerLocked (pushed : C3.Board) : Option C3.Board := do
  let start := setRegs pushed consumerGuard.entry fun r =>
    if r = 1 then caller else if r = 2 then stack else if r = 3 then 0x3fc95000 else 0
  let sub ← runN consumerGuard start 16
  let measured ← runN GatewayEdge.distance sub 23
  let branch ← runN consumerGuard measured 6
  guard (branch.cpu.pc == 0x4205406c && C3.load branch cached 4 == some 1 &&
    C3.load branch highWater 4 == some 1)
  let construct ← runN consumerTake branch 4
  let prepared ← abi construct 0x4203721a 0
  let convert ← runN consumerTake prepared 3
  let converted ← abi convert 0x42045280 0
  let take ← runN consumerTake converted 8
  guard (read take.cpu 10 == handle && read take.cpu 11 == 3000)
  abi take 0x4038ba60 1

def copied (selected : C3.Board) : Option C3.Board := do
  let ctor ← runN pushCaller selected 1
  guard (ctor.cpu.pc == copyCtor.entry && read ctor.cpu 10 == front)
  C3Segments.run ([copyCtor,copyOne] ++ json.extraCode) ctor (List.replicate 64 .run)

def enterPop (parser : C3.Board) : Option C3.Board := do
  guard (parser.cpu.pc == parserEntry && read parser.cpu 1 == GatewayPublishJoined.afterParser.entry &&
    read parser.cpu 10 == sp+84 && read parser.cpu 11 == sp+64 &&
    GatewayPayload.reader parser sp == some json.payload)
  -- Opaque parser failure. Return through the caller's link and let
  -- the two real error conversions determine the dispatch branch.
  let failed ← C3.store parser (sp+184) 4 4
  let returned ← abi failed parserEntry 0
  let setup ← C3Segments.run [GatewayPublishJoined.afterParser,GatewayPublishJoined.errorConversion]
    returned (List.replicate 13 .run)
  guard (setup.cpu.pc == popCaller.entry)
  let call ← runN popCaller setup 2
  runN GatewayEdge.popFull call 3

def release (out : C3.Board) : Option C3.Board := do
  let done ← runN GatewayQueueLocal.pop out 3
  let give ← runN GatewayPublishJoined.give done 6
  guard (read give.cpu 1 == GatewayPublishJoined.afterGive.entry && read give.cpu 10 == handle &&
    read give.cpu 11 == 0 && read give.cpu 12 == 0 && read give.cpu 13 == 0)
  let unlocked ← abi give 0x4038b47c 1
  C3Segments.run [GatewayPublishJoined.afterGive,GatewayPublishJoined.errorConversion]
    unlocked (List.replicate 11 .run)

def disposed (selected : C3.Board) : Option C3.Board := do
  let call ← runN GatewayEdge.popFull selected 1
  guard (call.cpu.pc == dispose.entry && read call.cpu 10 == front)
  runN dispose call 5

local instance (b : C3.Board) : Decidable (GatewayFIFO.ready b) := by
  unfold GatewayFIFO.ready
  infer_instance

def position (b : C3.Board) (p : Nat) (i : Pos) : Option (PLift (At blocks b p i)) :=
  if h : i.index < 21 ∧ C3.load b p 4 = some (i.slot blocks) ∧
      C3.load b (p+4) 4 = some front ∧ C3.load b (p+8) 4 = some (front+504) ∧
      C3.load b (p+12) 4 = some i.link then
    some ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩⟩
  else none

theorem same {b c p i} (l : At blocks b p i) (r : At blocks c p i) : Frame b c p := by
  intro a lower upper aligned
  have h : a = p ∨ a = p+4 ∨ a = p+8 ∨ a = p+12 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact r.cur.trans l.cur.symm
  · exact r.first.trans l.first.symm
  · exact r.last.trans l.last.symm
  · exact r.node.trans l.node.symm

/-- Only the exact slot obtained from both iterators must be framed.
Prove this for every physical queue interpretation of the sampled board. -/
private theorem contents {b j slots}
    (l : At blocks b (q+8) first) (r : At blocks b (q+24) j)
    (link : j.link = first.link) (res : GatewayRelocation.Resident blocks b slots) :
    slots.length = j.index ∧ (j.index = 1 → slots = [front]) := by
  obtain ⟨a,c,xs,lo,hi,seg,rfl⟩ := res
  have eq := lo.unique l
  have endEq := hi.unique r
  subst a c
  obtain ⟨k,offset,len⟩ := GatewayAdmission.segmentLength seg
  have idx : first.index = 0 := rfl
  have size : xs.length = j.index := by omega
  refine ⟨by rw [List.length_map,size],?_⟩
  intro single
  cases seg with
  | nil => simp [single] at size
  | cons tail =>
    rename_i ys
    have empty : ys = [] := by simpa [single] using size
    subst ys
    rfl

theorem emptyKeep {b out i}
    (l : At blocks b (q+8) i) (r : At blocks b (q+24) i) : Keep blocks b out 0 := by
  intro slots res p member
  obtain ⟨a,c,xs,lo,hi,seg,rfl⟩ := res
  have eq := lo.unique l
  have endEq := hi.unique r
  subst a c
  obtain ⟨_,off,len⟩ := GatewayAdmission.segmentLength seg
  have h : xs.length = 0 := by omega
  simp [List.length_eq_zero_iff.mp h] at member

theorem hold {b out}
    (l : At blocks b (q+8) first) (r : At blocks b (q+24) second)
    (payload : GatewayPayload.payload out front = GatewayPayload.payload b front) :
    Keep blocks b out 0 := by
  intro slots res p member
  have h := (contents l r rfl res).2 rfl
  simp [h] at member
  exact member.symm ▸ payload

private theorem dropped {b out}
    (l : At blocks b (q+8) first) (r : At blocks b (q+24) second) :
    Keep blocks b out 1 := by
  intro slots res p member
  simp [(contents l r rfl res).2 rfl] at member

def fresh : Counters := {}
def added : Counters := {issued := 1}
def drained : Counters := {issued := 1, retired := 1, active := some entry}

theorem initLo : At blocks init (q+8) first := ⟨by decide,rfl,rfl,rfl,rfl⟩
theorem initHi : At blocks init (q+24) first := ⟨by decide,rfl,rfl,rfl,rfl⟩

def pushWith (b0 : C3.Board)
    (atLo : At blocks b0 (q+8) first) (atHi : At blocks b0 (q+24) first)
    (bytes : List Nat) (nonempty : bytes ≠ [])
    (take : Option C3.Board) (copy : C3.Board → Option C3.Board) : Option { result : C3.Board × C3.Board //
    Handoff blocks b0 result.1 ∧ Checked blocks result.1 fresh (.push ⟨0,front,bytes⟩) blocks result.2 added } := do
  let locked ← take
  match branch : C3.step producerTake locked .run with
  | none => none
  | some chosen =>
    match setup : runN pushCaller chosen 2 with
    | none => none
    | some b =>
      let lo ← position b (q+8) first
      let hi ← position b (q+24) first
      match test : runN pushCaller b 5 with
      | none => none
      | some selected =>
        let post ← copy selected
        let postLo ← position post (q+8) first
        let postHi ← position post (q+24) first
        match commit : C3.run pushPostCopy post [.run,.run,.run] with
        | none => none
        | some out =>
          if h : locked.cpu.pc = 0x4205550c ∧ GatewayFIFO.ready locked ∧ chosen.cpu.pc = 0x42055544 ∧
              b.cpu.pc = 0x4205554c ∧ GatewayFIFO.ready b ∧ read b.cpu 8 = q ∧
              selected.cpu.pc = 0x42055558 ∧ GatewayFIFO.ready post ∧ post.cpu.pc = 0x4205555c ∧
              addr post.cpu 8 24 = q+24 ∧ C3.mapped post (q+24) 4 true = true ∧
              GatewayPayload.payload out front = some bytes then
            return ⟨(b,out),by
              obtain ⟨pc,ready,success,site,live,base,arm,resume,after,r,w,bytes⟩ := h
              have ret : GatewayExecution.PushReturn blocks first post out selected.cpu.pc := by
                rw [arm]
                exact .ordinary after r w commit
              have path : GatewayExecution.Prefix blocks b [.push first] out :=
                .put hi.down site live base (by decide) test (same lo.down postLo.down)
                  (same hi.down postHi.down) resume ret .stop
              exact ⟨⟨same atLo lo.down,same atHi hi.down,emptyKeep atLo atHi⟩,
                .push pc ready branch success setup
                  (.put (.regular path) bytes nonempty (emptyKeep lo.down hi.down))⟩⟩
          else none

def push := pushWith init initLo initHi json.payload (by decide) producerLocked copied

def readerEvidenceWith (bytes : List Nat) (b : C3.Board) :
    Option { parsed : C3.Board // GatewayPayload.ReaderAt b parsed front sp (front+8) bytes.length ∧
      GatewayPayload.reader parsed sp = some bytes } :=
  match norm : C3Segments.run [parserCaller]
      (setRegs b 0x420540d6 fun r => if r = 2 then sp else 0)
      (List.replicate 24 .run) with
  | none => none
  | some parser =>
    if h : 0 < bytes.length ∧ parser.cpu.pc = parserEntry ∧ C3.load b front 4 = some (front+8) ∧
        C3.load b (front+4) 4 = some bytes.length ∧ C3.load parser (sp+104) 4 = some (front+8) ∧
        C3.load parser (sp+108) 4 = some (front+8+bytes.length) ∧
        GatewayPayload.readBytes parser (front+8) bytes.length = GatewayPayload.readBytes b (front+8) bytes.length ∧
        GatewayPayload.reader parser sp = some bytes then
      some ⟨parser,by
        obtain ⟨positive,pc,pointer,size,start,limit,bytes,sample⟩ := h
        exact ⟨⟨norm,pc,pointer,size,positive,start,limit,bytes⟩,sample⟩⟩
    else none

def readerEvidence := readerEvidenceWith json.payload

def removeWith (bytes : List Nat) (pushed : C3.Board)
    (lock : Option C3.Board) (parse : C3.Board → Option C3.Board) : Option { result : C3.Board × C3.Board //
    Handoff blocks pushed result.1 ∧ Checked blocks result.1 added (.pop ⟨0,front,bytes⟩) blocks
      result.2 ⟨1,1,some ⟨0,front,bytes⟩⟩ } := do
  let beforeLo ← position pushed (q+8) first
  let beforeHi ← position pushed (q+24) second
  let held ← lock
  match branch : C3.step consumerTake held .run with
  | none => none
  | some b =>
    let lo ← position b (q+8) first
    let hi ← position b (q+24) second
    let evidence ← readerEvidenceWith bytes b
    -- Also run the reader with the real caller register file. Use that
    -- path for the pop and compare its range with the normalized proof.
    let actual ← C3Segments.run [parserCaller] b (List.replicate 24 .run)
    guard (C3.load actual (sp+104) 4 == some (front+8) &&
      C3.load actual (sp+108) 4 == some (front+8+bytes.length))
    let start ← parse actual
    let startLo ← position start (q+8) first
    let startHi ← position start (q+24) second
    match test : runN GatewayEdge.popFull start 5 with
    | none => none
    | some selected =>
      let post ← disposed selected
      let postLo ← position post (q+8) first
      let postHi ← position post (q+24) second
      match commit : C3.run GatewayQueueLocal.pop post [.run,.run,.run,.run] with
      | none => none
      | some out =>
        if h : held.cpu.pc = 0x4205409c ∧ GatewayFIFO.ready held ∧ b.cpu.pc = 0x420540d6 ∧
            GatewayPayload.payload b front = GatewayPayload.payload pushed front ∧
            start.cpu.pc = 0x42051e5c ∧ GatewayFIFO.ready start ∧ read start.cpu 8 = q ∧
            read start.cpu 10 = q ∧ addr start.cpu 2 12 ≠ 0x60000000 ∧
            C3.mapped start (addr start.cpu 2 12) 4 true = true ∧
            selected.cpu.pc = 0x42051e68 ∧ GatewayFIFO.ready post ∧ post.cpu.pc = 0x42051e6c ∧
            addr post.cpu 8 8 = q+8 ∧ C3.mapped post (q+8) 4 true = true ∧
            C3.load post (addr post.cpu 2 12) 4 = some 0x4205413a then
          return ⟨(b,out),by
            obtain ⟨pc,ready,success,framed,site,live,base,queue,ram,write,arm,resume,after,r,w,ra⟩ := h
            have ret : GatewayExecution.PopReturn blocks first post out selected.cpu.pc := by
              rw [arm]
              exact .ordinary after r w ra commit
            have path : GatewayExecution.Prefix blocks b [.pop first] out :=
              .gap (same lo.down startLo.down) (same hi.down startHi.down)
                (.take startLo.down startHi.down (by decide) site live base queue (by decide) ram write
                  test (same startLo.down postLo.down) (same startHi.down postHi.down) resume ret .stop)
            exact ⟨⟨same beforeLo.down lo.down,same beforeHi.down hi.down,
                hold beforeLo.down beforeHi.down framed⟩,
              .pop pc ready branch success (.take (c := added) rfl path evidence.property.1
                evidence.property.2 (dropped lo.down hi.down))⟩⟩
        else none

def remove (pushed : C3.Board) :=
  removeWith json.payload pushed (consumerLocked pushed) enterPop

def finished : Counters := {issued := 1, retired := 1}

def classify (last : C3.Board) : Option { out : C3.Board //
    Checked blocks last drained (.outcome entry .parseFailed) blocks out finished } := do
  let lo ← position last (q+8) second
  let hi ← position last (q+24) second
  let gate ← release last
  let gateLo ← position gate (q+8) second
  let gateHi ← position gate (q+24) second
  if h : gate.cpu.pc = 0x42054156 ∧ GatewayFIFO.ready gate ∧ read gate.cpu 10 ≠ 0 then
    return ⟨GatewayParseDispatch.setPC gate 0x42054158,by
      obtain ⟨pc,ready,failed⟩ := h
      have done : GatewayOrderedDispatch.Completion last gate gate
          (GatewayParseDispatch.setPC gate 0x42054158) [] 0 := by
        refine ⟨pc,ready,fun zero => (failed zero).elim,?_,?_,?_⟩
        · simpa using same lo.down gateLo.down
        · simpa using same hi.down gateHi.down
        · rw [GatewayPublishFIFO.endAt,ite_eq_right failed]
          exact GatewayParseDispatch.parser_error_gates_away_from_dispatch gate pc ready failed
      have label : GatewayPublish.result gate gate = .parseFailed := by
        simp [GatewayPublish.result,failed]
      rw [←label]
      exact .complete (.complete (c := drained) rfl done (emptyKeep lo.down hi.down))⟩
  else none

def events : List (GatewayLedger.Event Record) :=
  [.push entry,.pop entry,.outcome entry .parseFailed]

def witness : Option { out : C3.Board // GuardTrace blocks init fresh events blocks out finished } := do
  let p ← push
  let r ← remove p.val.2
  let c ← classify r.val.2
  have gap : Handoff blocks r.val.2 r.val.2 :=
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  return ⟨c.val,.more p.property.1 p.property.2
    (.more r.property.1 r.property.2 (.more gap c.property .stop))⟩

theorem nonempty : witness.isSome = true := by rfl

def finalBoard := (witness.get nonempty).val

theorem compiledGuardedService :
    GuardTrace blocks init fresh events blocks finalBoard finished ∧
    ∃ t, GatewayLedger.run {} events = some t ∧ Represents blocks finalBoard finished t ∧
      t.pushed = [entry] ∧ t.removed = [entry] ∧ t.pending = [] ∧ t.inflight = [] ∧
      t.classified = [(entry,.parseFailed)] ∧
      ∀ e ∈ events, ∃ gate, justification gate e := by
  have path := (witness.get nonempty).property
  have initial : Represents blocks init fresh {} :=
    ⟨⟨_,_,_,initLo,initHi,.nil _,rfl⟩,by simp,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,ran,rep,justified⟩ := runTrace initial path
  have expected : GatewayLedger.run {} events =
      some {pushed := [entry],removed := [entry],classified := [(entry,.parseFailed)]} := by decide
  obtain rfl := Option.some.inj (ran.symm.trans expected)
  exact ⟨path,_,ran,rep,rfl,rfl,rfl,rfl,rfl,justified⟩

#print axioms compiledGuardedService
end GatewayAdmissionWitness
