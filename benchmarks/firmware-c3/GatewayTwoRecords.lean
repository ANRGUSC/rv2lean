import GatewayScheduleWitness

/-!
Two distinct records through the guarded schedule, starting from an empty
queue. Both producers pass their own gates and commit before the first
drain. The drainer then measures two, removes one, classifies it, measures
one and removes the other. The payloads differ in one byte. The single-record
witnesses exercise the same gates, but their order is trivial.

The serializer, document constructor, conversion, mutex, parser failure and
task switches are the ABI models used by GatewayScheduleWitness. Each task
resumes with a fresh register file on the memory left by the previous one.
-/
namespace GatewayTwoRecords
open RV2Lean Machine.RiscV GatewayQueueLocal GatewayQueueScenario GatewayGuard GatewayDeque
open GatewayService GatewayGuardService GatewayLedger GatewayAdmissionWitness
open GatewayAdmissionSchedule GatewayScheduleWitness
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

/-- Slots of the single 21-entry block. -/
def pos (n : Nat) : Pos := ⟨0x3fca8008,n⟩
def slotAt (n : Nat) := (pos n).slot blocks

def bytesA : List Nat := [123,34,118,34,58,49,125]
def bytesB : List Nat := [123,34,118,34,58,50,125]

/-- The serializer model with a selectable digit, {"v":1} or {"v":2}. -/
def serializeDigit (digit : Nat) (b : C3.Board) : Option C3.Board := do
  let start ← abi b 0x42054950 7
  let obj := stack - 80 + 20
  guard (C3.load start obj 4 == some (obj+8))
  let one ← C3.store start (obj+8) 4 0x2276227b
  let two ← C3.store one (obj+12) 4 (0x007d003a + 256*digit)
  C3.store two (obj+4) 4 7

def producerTask (b : C3.Board) : C3.Board :=
  setRegs b producerGuard.entry fun r =>
    if r = 1 then caller else if r = 2 then stack else if r = 3 then 0x3fc95000
    else if r = 10 then doc else if r = 11 then 25 else 0

def consumerTask (b : C3.Board) : C3.Board :=
  setRegs b consumerGuard.entry fun r =>
    if r = 1 then caller else if r = 2 then stack else if r = 3 then 0x3fc95000 else 0

def lockPush (digit : Nat) (size : C3.Board) : Option C3.Board := do
  let serialized ← serializeDigit digit (← runN producerTake size 10)
  let take ← runN producerTake serialized 7
  guard (read take.cpu 10 == handle && read take.cpu 11 == 25)
  abi take 0x4038ba60 1

def copyTo (slot : Nat) (selected : C3.Board) : Option C3.Board := do
  let ctor ← runN pushCaller selected 1
  guard (ctor.cpu.pc == copyCtor.entry && read ctor.cpu 10 == slot)
  C3Segments.run ([copyCtor,copyOne] ++ GatewayJSON.json.extraCode) ctor (List.replicate 64 .run)

def lockPop (measured : C3.Board) : Option C3.Board := do
  let construct ← runN consumerTake measured 4
  let prepared ← abi construct 0x4203721a 0
  let convert ← runN consumerTake prepared 3
  let converted ← abi convert 0x42045280 0
  let take ← runN consumerTake converted 8
  guard (read take.cpu 10 == handle && read take.cpu 11 == 3000)
  abi take 0x4038ba60 1

/-- The parser sees exactly this record before it fails. -/
def failParse (bytes : List Nat) (parser : C3.Board) : Option C3.Board := do
  guard (parser.cpu.pc == parserEntry && read parser.cpu 1 == GatewayPublishJoined.afterParser.entry &&
    read parser.cpu 10 == sp+84 && read parser.cpu 11 == sp+64 &&
    GatewayPayload.reader parser sp == some bytes)
  let failed ← C3.store parser (sp+184) 4 4
  let returned ← abi failed parserEntry 0
  let setup ← C3Segments.run [GatewayPublishJoined.afterParser,GatewayPublishJoined.errorConversion]
    returned (List.replicate 13 .run)
  guard (setup.cpu.pc == popCaller.entry)
  let call ← runN popCaller setup 2
  runN GatewayEdge.popFull call 3

def disposeAt (slot : Nat) (selected : C3.Board) : Option C3.Board := do
  let call ← runN GatewayEdge.popFull selected 1
  guard (call.cpu.pc == dispose.entry && read call.cpu 10 == slot)
  runN dispose call 5

private theorem room (n : Nat) : blocks (pos n).link + 504 < modulus := by
  change front + 504 < modulus
  decide

theorem step_pos {a : Nat} (h : a < 20) : (pos a).succ = pos (a+1) := by
  simp [pos,Pos.succ,Nat.ne_of_lt h]

/-- The records resident between two cursors are determined by the cursors. -/
private theorem span {i ps j} (s : Segment i ps j) :
    ∀ a, i = pos a → a+ps.length < 21 → ps = (List.range' a ps.length).map pos := by
  induction s with
  | nil => simp
  | cons _ ih =>
    rintro a rfl bound
    rw [List.length_cons] at bound
    have tail := ih (a+1) (step_pos (by omega)) (by omega)
    rw [List.length_cons,List.range'_succ,List.map_cons]
    exact congrArg (List.cons _) tail

theorem segment (a n : Nat) (h : a+n < 21) :
    Segment (pos a) ((List.range' a n).map pos) (pos (a+n)) := by
  induction n generalizing a with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.range'_succ,List.map_cons]
    refine .cons ?_
    rw [step_pos (by omega),show a+(n+1) = a+1+n by omega]
    exact ih (a+1) (by omega)

theorem slots {b a n xs} (l : At blocks b (q+8) (pos a)) (u : At blocks b (q+24) (pos (a+n)))
    (h : a+n < 21) (res : GatewayRelocation.Resident blocks b xs) :
    xs = (List.range' a n).map slotAt := by
  obtain ⟨i,j,ps,lo,hi,seg,rfl⟩ := res
  obtain rfl := lo.unique l
  obtain rfl := hi.unique u
  obtain ⟨k,link,len⟩ := GatewayAdmission.segmentLength seg
  have size : ps.length = n := by simp only [pos] at link len; omega
  have eq := span seg a rfl (by omega)
  rw [size] at eq
  rw [eq,List.map_map]; rfl

/-- The strings in consecutive slots, compared with the expected bytes. -/
def holds (b : C3.Board) (a : Nat) (ds : List (List Nat)) : Bool :=
  (List.range ds.length).all fun i => GatewayPayload.payload b (slotAt (a+i)) == ds[i]?

theorem keep {b out a ds k} (l : At blocks b (q+8) (pos a))
    (u : At blocks b (q+24) (pos (a+ds.length))) (h : a+ds.length < 21)
    (before : holds b a ds = true) (after : holds out a ds = true) : Keep blocks b out k := by
  intro xs res p member
  rw [slots l u h res] at member
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop member)
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hn
  rw [Nat.one_mul]
  have r := List.mem_range.mpr hi
  exact (eq_of_beq (List.all_eq_true.mp after i r)).trans
    (eq_of_beq (List.all_eq_true.mp before i r)).symm

theorem samePos {b c p i} (l : At blocks b p i) (r : At blocks c p i) : Frame b c p :=
  GatewayAdmissionWitness.same l r

/-- A schedule from the empty board, extended at its end. -/
def Reach (os : List Beat) (b : C3.Board) (k : Counters) (w : Waiting) : Prop :=
  Schedule (initial blocks init) os ⟨blocks,b,k,w⟩

theorem snoc {a os b o c} (path : Schedule a os b) (last : Tick b o c) :
    Schedule a (os ++ [o]) c := by
  induction path with
  | stop => exact .more last .stop
  | more tick _ ih => exact .more tick (ih last)

private theorem reset {w : Waiting} {id : Nat} {p : Option Permit} (h : w.producer id = none) :
    (w.set id p).set id none = w := by
  cases w with | mk producer drainer =>
  simp only [Waiting.set,Waiting.mk.injEq,and_true]
  funext k
  by_cases eq : k = id
  · subst eq; simpa using h.symm
  · simp [eq]

local instance (b : C3.Board) : Decidable (GatewayFIFO.ready b) := by
  unfold GatewayFIFO.ready
  infer_instance

local instance (b : C3.Board) : Decidable (GatewayPublish.ready b) := by
  unfold GatewayPublish.ready
  infer_instance

/-- One producer call. The gates run on the resident queue, then the lock,
the copy into the next free slot and the linked cursor commit. `leave` runs
whatever the previous task still had to finish. -/
def admit (leave : C3.Board → Option C3.Board) (id a : Nat) (ds : List (List Nat)) (digit : Nat) (d : List Nat) (b : C3.Board) :
    Option { out : C3.Board // ∀ os k w, Reach os b k w → k.issued = a+ds.length →
      w.producer id = none → Reach
        (os ++ [none] ++ [some (.push ⟨a+ds.length,slotAt (a+ds.length),d⟩)]) out
        {k with issued := a+ds.length+1} w } := do
  let n := a+ds.length
  let bLo ← position b (q+8) (pos a)
  let bHi ← position b (q+24) (pos n)
  let p ← prepareAt (producerTask (← leave b))
  let sLo ← position p.start (q+8) (pos a)
  let sHi ← position p.start (q+24) (pos n)
  let eLo ← position p.finish (q+8) (pos a)
  let eHi ← position p.finish (q+24) (pos n)
  let locked ← lockPush digit p.finish
  match branch : C3.step producerTake locked .run with
  | none => none
  | some chosen =>
    match setup : runN pushCaller chosen 2 with
    | none => none
    | some c =>
      let lo ← position c (q+8) (pos a)
      let hi ← position c (q+24) (pos n)
      match test : runN pushCaller c 5 with
      | none => none
      | some selected =>
        let post ← copyTo (slotAt n) selected
        let postLo ← position post (q+8) (pos a)
        let postHi ← position post (q+24) (pos n)
        match commit : C3.run pushPostCopy post [.run,.run,.run] with
        | none => none
        | some out =>
          if h : (n < 21 ∧ d ≠ [] ∧ holds b a ds = true ∧ holds p.start a ds = true ∧
              holds p.finish a ds = true ∧ holds c a ds = true ∧ holds out a ds = true ∧
              C3.load p.start cached 4 = C3.load b cached 4 ∧
              C3.load c cached 4 = C3.load p.finish cached 4 ∧
              C3.load out cached 4 = C3.load p.finish cached 4) ∧
              locked.cpu.pc = 0x4205550c ∧ GatewayFIFO.ready locked ∧ chosen.cpu.pc = 0x42055544 ∧
              c.cpu.pc = 0x4205554c ∧ GatewayFIFO.ready c ∧ read c.cpu 8 = q ∧
              selected.cpu.pc = 0x42055558 ∧ GatewayFIFO.ready post ∧ post.cpu.pc = 0x4205555c ∧
              addr post.cpu 8 24 = q+24 ∧ C3.mapped post (q+24) 4 true = true ∧
              GatewayPayload.payload out (slotAt n) = some d then
            return ⟨out,by
              intro os k w path issued free
              obtain ⟨⟨size,nonempty,hb,hs,hp,hc,ho,c1,c2,c3⟩,pc,ready,success,site,live,base,arm,
                resume,after,r,wr,bytes⟩ := h
              have gap : Handoff blocks b p.start :=
                ⟨samePos bLo.down sLo.down,samePos bHi.down sHi.down,
                  keep bLo.down bHi.down size hb hs⟩
              have one : Tick ⟨blocks,b,k,w⟩ none ⟨blocks,p.finish,k,w.set id (some p)⟩ :=
                .prepare id p free gap c1
              have ret : GatewayExecution.PushReturn blocks (pos n) post out selected.cpu.pc := by
                rw [arm]
                exact .ordinary after r wr commit
              have commits : GatewayExecution.Prefix blocks c [.push (pos n)] out :=
                .put hi.down site live base (room _) test (samePos lo.down postLo.down)
                  (samePos hi.down postHi.down) resume ret .stop
              have act : Checked blocks c k (.push ⟨k.issued,slotAt n,d⟩) blocks out
                  {k with issued := k.issued+1} :=
                .push pc ready branch success setup
                  (.put (.regular commits) bytes nonempty (keep lo.down hi.down size hc ho))
              rw [issued] at act
              have two : Tick ⟨blocks,p.finish,k,w.set id (some p)⟩
                  (some (.push ⟨n,slotAt n,d⟩))
                  ⟨blocks,out,{k with issued := n+1},(w.set id (some p)).set id none⟩ :=
                .visible (.put (id := id) (p := p) (by simp [Waiting.set]))
                  ⟨samePos eLo.down lo.down,samePos eHi.down hi.down,
                    keep eLo.down eHi.down size hp hc⟩ act c2 c3
              rw [reset free] at two
              exact snoc (snoc path one) two⟩
          else none

/-- The drainer's coherent sample of n resident records. -/
def measure (leave : C3.Board → Option C3.Board) (a h : Nat) (ds : List (List Nat)) (b : C3.Board) :
    Option { out : C3.Board // ∀ os k w, Reach os b k w → w.drainer = none → k.active = none →
      Reach (os ++ [none]) out k {w with drainer := some ds.length} } := do
  let bLo ← position b (q+8) (pos a)
  let bHi ← position b (q+24) (pos (a+ds.length))
  let c ← runN consumerGuard (consumerTask (← leave b)) 16
  let lo ← position c (q+8) (pos a)
  let hi ← position c (q+24) (pos (a+ds.length))
  match d : runN GatewayEdge.distance c 23 with
  | none => none
  | some sampled =>
    match t : runN consumerGuard sampled (if ds.length ≤ h then 5 else 6) with
    | none => none
    | some out =>
      if g : a+ds.length < 21 ∧ h < 21 ∧ holds b a ds = true ∧ holds c a ds = true ∧
          holds out a ds = true ∧ c.cpu.pc = 0x420523b0 ∧ GatewayFIFO.ready c ∧
          read c.cpu 11 = q+8 ∧ read c.cpu 10 = q+24 ∧
          read c.cpu 1 = 0x42054054 ∧ read c.cpu 3 = 0x3fc95000 ∧
          C3.load c highWater 4 = some h ∧ C3.mapped c cached 4 true = true ∧
          C3.mapped c highWater 4 true = true ∧ out.cpu.pc = 0x4205406c then
        return ⟨out,by
          intro os k w path idle quiet
          obtain ⟨size,peak,hb,hc,ho,pc,live,f,e,ra,gp,prev,w1,w2,exit⟩ := g
          have obs : GatewayAdmissionSchedule.Observation blocks c out ds.length :=
            ⟨⟨pos a,pos (a+ds.length),(List.range' a ds.length).map pos,h,sampled,lo.down,hi.down,
              segment a ds.length size,by simp,pc,live,f,e,ra,gp,(by decide : (0x3fca8008:Nat) ≠ 0),
              (by decide : (0x3fca8008:Nat) < modulus),room _,room _,by simp; omega,prev,by omega,w1,w2,d,by simpa using t⟩,
              keep lo.down hi.down size hc ho⟩
          exact snoc path (.measure idle quiet
            ⟨samePos bLo.down lo.down,samePos bHi.down hi.down,keep bLo.down bHi.down size hb hc⟩
            obs exit)⟩
      else none

/-- Read the front string with the caller's normalized register file. -/
def reading (slot : Nat) (bytes : List Nat) (b : C3.Board) :
    Option { parser : C3.Board // GatewayPayload.ReaderAt b parser slot sp (slot+8) bytes.length ∧
      GatewayPayload.reader parser sp = some bytes } :=
  match norm : C3Segments.run [parserCaller]
      (setRegs b 0x420540d6 fun r => if r = 2 then sp else 0) (List.replicate 24 .run) with
  | none => none
  | some parser =>
    if h : 0 < bytes.length ∧ parser.cpu.pc = parserEntry ∧ C3.load b slot 4 = some (slot+8) ∧
        C3.load b (slot+4) 4 = some bytes.length ∧ C3.load parser (sp+104) 4 = some (slot+8) ∧
        C3.load parser (sp+108) 4 = some (slot+8+bytes.length) ∧
        GatewayPayload.readBytes parser (slot+8) bytes.length =
          GatewayPayload.readBytes b (slot+8) bytes.length ∧
        GatewayPayload.reader parser sp = some bytes then
      some ⟨parser,by
        obtain ⟨positive,pc,pointer,size,start,limit,bytes,sample⟩ := h
        exact ⟨⟨norm,pc,pointer,size,positive,start,limit,bytes⟩,sample⟩⟩
    else none

/-- Remove the front record. The remaining strings must stay intact. -/
def remove (a : Nat) (d : List Nat) (ds : List (List Nat)) (b : C3.Board) :
    Option { out : C3.Board // ∀ os k w, Reach os b k {w with drainer := some (ds.length+1)} →
      w.drainer = none → k.active = none → k.retired = a →
      Reach (os ++ [some (.pop ⟨a,slotAt a,d⟩)]) out
        {k with retired := a+1, active := some ⟨a,slotAt a,d⟩} w } := do
  let n := a+(ds.length+1)
  let bLo ← position b (q+8) (pos a)
  let bHi ← position b (q+24) (pos n)
  let locked ← lockPop b
  match branch : C3.step consumerTake locked .run with
  | none => none
  | some c =>
    let lo ← position c (q+8) (pos a)
    let hi ← position c (q+24) (pos n)
    let evidence ← reading (slotAt a) d c
    let parser ← C3Segments.run [parserCaller] c (List.replicate 24 .run)
    let start ← failParse d parser
    let startLo ← position start (q+8) (pos a)
    let startHi ← position start (q+24) (pos n)
    match test : runN GatewayEdge.popFull start 5 with
    | none => none
    | some selected =>
      let post ← disposeAt (slotAt a) selected
      let postLo ← position post (q+8) (pos a)
      let postHi ← position post (q+24) (pos n)
      match commit : C3.run GatewayQueueLocal.pop post [.run,.run,.run,.run] with
      | none => none
      | some out =>
        if h : (n < 21 ∧ holds b a (d::ds) = true ∧ holds c a (d::ds) = true ∧
            holds out a (d::ds) = true ∧ C3.load c cached 4 = C3.load b cached 4 ∧
            C3.load out cached 4 = C3.load b cached 4) ∧
            locked.cpu.pc = 0x4205409c ∧ GatewayFIFO.ready locked ∧ c.cpu.pc = 0x420540d6 ∧
            start.cpu.pc = 0x42051e5c ∧ GatewayFIFO.ready start ∧ read start.cpu 8 = q ∧
            read start.cpu 10 = q ∧ addr start.cpu 2 12 ≠ 0x60000000 ∧
            C3.mapped start (addr start.cpu 2 12) 4 true = true ∧
            selected.cpu.pc = 0x42051e68 ∧ GatewayFIFO.ready post ∧ post.cpu.pc = 0x42051e6c ∧
            addr post.cpu 8 8 = q+8 ∧ C3.mapped post (q+8) 4 true = true ∧
            C3.load post (addr post.cpu 2 12) 4 = some 0x4205413a then
          return ⟨out,by
            intro os k w path idle quiet retired
            obtain ⟨⟨size,hb,hc,ho,c1,c2⟩,pc,ready,success,site,live,base,queue,ram,write,arm,
              resume,after,r,wr,ra⟩ := h
            have ret : GatewayExecution.PopReturn blocks (pos a) post out selected.cpu.pc := by
              rw [arm]
              exact .ordinary after r wr ra commit
            have ne : pos a ≠ pos n := by simp only [pos,ne_eq,Pos.mk.injEq,true_and]; omega
            have commits : GatewayExecution.Prefix blocks c [.pop (pos a)] out :=
              .gap (samePos lo.down startLo.down) (samePos hi.down startHi.down)
                (.take startLo.down startHi.down ne site live base queue (room _) ram write
                  test (samePos startLo.down postLo.down) (samePos startHi.down postHi.down)
                  resume ret .stop)
            have act : Checked blocks c k (.pop ⟨k.retired,slotAt a,d⟩) blocks out
                {k with retired := k.retired+1, active := some ⟨k.retired,slotAt a,d⟩} :=
              .pop pc ready branch success (.take quiet commits evidence.property.1
                evidence.property.2 (keep (ds := d::ds) lo.down hi.down size hc ho))
            rw [retired] at act
            have tick : Tick ⟨blocks,b,k,{w with drainer := some (ds.length+1)}⟩
                (some (.pop ⟨a,slotAt a,d⟩))
                ⟨blocks,out,{k with retired := a+1, active := some ⟨a,slotAt a,d⟩},
                  {w with drainer := none}⟩ :=
              .visible (.take (w := {w with drainer := some (ds.length+1)}) rfl)
                ⟨samePos bLo.down lo.down,samePos bHi.down hi.down,
                  keep (ds := d::ds) bLo.down bHi.down size hb hc⟩ act c1 c2
            rw [← idle] at tick
            exact snoc path tick⟩
        else none

/-- Release the mutex and take the parser-failure arm of the dispatch gate. -/
def classify (a : Nat) (ds : List (List Nat)) (b : C3.Board) :
    Option { out : C3.Board // ∀ os k w r, Reach os b k w → k.active = some r →
      Reach (os ++ [some (.outcome r .parseFailed)]) out {k with active := none} w } := do
  let lo ← position b (q+8) (pos a)
  let hi ← position b (q+24) (pos (a+ds.length))
  let gate ← release b
  let gateLo ← position gate (q+8) (pos a)
  let gateHi ← position gate (q+24) (pos (a+ds.length))
  if h : a+ds.length < 21 ∧ holds b a ds = true ∧ holds gate a ds = true ∧
      gate.cpu.pc = 0x42054156 ∧ GatewayPublish.ready gate ∧ read gate.cpu 10 ≠ 0 ∧
      C3.load gate cached 4 = C3.load b cached 4 then
    return ⟨GatewayParseDispatch.setPC gate 0x42054158,by
      intro os k w r path active
      obtain ⟨size,hb,hg,pc,ready,failed,cache⟩ := h
      have done : GatewayOrderedDispatch.Completion b gate gate
          (GatewayParseDispatch.setPC gate 0x42054158) [] 0 := by
        refine ⟨pc,ready,fun zero => (failed zero).elim,?_,?_,?_⟩
        · simpa using samePos lo.down gateLo.down
        · simpa using samePos hi.down gateHi.down
        · rw [GatewayPublishFIFO.endAt,ite_eq_right failed]
          exact GatewayParseDispatch.parser_error_gates_away_from_dispatch gate pc ready failed
      have label : GatewayPublish.result gate gate = .parseFailed := by
        simp [GatewayPublish.result,failed]
      have act : Checked blocks b k (.outcome r .parseFailed) blocks
          (GatewayParseDispatch.setPC gate 0x42054158) {k with active := none} := by
        rw [← label]
        exact .complete (.complete active done (keep lo.down hi.down size hb hg))
      exact snoc path (.visible .classify
        ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩ act rfl cache)⟩
  else none

def recordA : Record := ⟨0,slotAt 0,bytesA⟩
def recordB : Record := ⟨1,slotAt 1,bytesB⟩

def beats : List Beat :=
  [none,some (.push recordA),none,some (.push recordB),
   none,some (.pop recordA),some (.outcome recordA .parseFailed),
   none,some (.pop recordB),some (.outcome recordB .parseFailed)]

def run : Option { out : C3.Board // Reach beats out ⟨2,2,none⟩ {} } := do
  let one ← admit some 0 0 [] 49 bytesA init
  let two ← admit unlock 1 0 [bytesA] 50 bytesB one.val
  let sampled ← measure unlock 0 0 [bytesA,bytesB] two.val
  let first ← remove 0 bytesA [bytesB] sampled.val
  let failed ← classify 1 [bytesB] first.val
  let again ← measure some 1 2 [bytesB] failed.val
  let second ← remove 1 bytesB [] again.val
  let last ← classify 2 [] second.val
  return ⟨last.val,by
    have s1 := one.property _ _ _ (.stop : Reach [] init {} {}) rfl rfl
    have s2 := two.property _ _ _ s1 rfl rfl
    have s3 := sampled.property _ _ _ s2 rfl rfl
    have s4 := first.property _ _ {} s3 rfl rfl rfl
    have s5 := failed.property _ _ _ _ s4 rfl
    have s6 := again.property _ _ _ s5 rfl rfl
    have s7 := second.property _ _ {} s6 rfl rfl rfl
    exact last.property _ _ _ _ s7 rfl⟩

theorem nonempty : run.isSome = true := by rfl

def last : C3.Board := (run.get nonempty).val

theorem distinct : recordA.bytes ≠ recordB.bytes ∧ recordA.slot ≠ recordB.slot := by decide

/-- After every prefix the general schedule theorem applies to this run. -/
theorem compiledPrefixes (k : Nat) :
    ∃ a t, Certified (initial blocks init) {} (beats.take k) a t ∧
      Schedule a (beats.drop k) ⟨blocks,last,⟨2,2,none⟩,{}⟩ ∧ Valid a t ∧
      GatewayLedger.run {} ((beats.take k).filterMap id) = some t ∧
      t.removed ++ t.pending = t.pushed ∧
      t.classified.map Prod.fst ++ a.counters.active.toList = t.removed := by
  obtain ⟨a,t,cert,tail,ran,valid,_,order,account,_⟩ :=
    everyPrefix initLo initHi rfl (run.get nonempty).property k
  exact ⟨a,t,cert,tail,valid,ran,order,account⟩

/-- Both records are resident before the first removal. The final ledger
removes and classifies them in admission order. -/
theorem compiledOrder :
    Schedule (initial blocks init) beats ⟨blocks,last,⟨2,2,none⟩,{}⟩ ∧
    (∃ a t, Certified (initial blocks init) {} (beats.take 4) a t ∧ Valid a t ∧
      t.pending = [recordA,recordB] ∧ t.removed = []) ∧
    ∃ a t, Certified (initial blocks init) {} beats a t ∧ Valid a t ∧
      t.pushed = [recordA,recordB] ∧ t.removed = [recordA,recordB] ∧
      t.classified = [(recordA,.parseFailed),(recordB,.parseFailed)] ∧
      t.pending = [] ∧ t.inflight = [] ∧ t.rejections = [] := by
  refine ⟨(run.get nonempty).property,?_,?_⟩
  · obtain ⟨a,t,cert,_,valid,ran,_⟩ := compiledPrefixes 4
    have eq : GatewayLedger.run {} ((beats.take 4).filterMap id) =
        some {pushed := [recordA,recordB],pending := [recordA,recordB]} := by decide
    obtain rfl := Option.some.inj (ran.symm.trans eq)
    exact ⟨a,_,cert,valid,rfl,rfl⟩
  · obtain ⟨a,t,cert,_,valid,ran,_⟩ := compiledPrefixes 10
    have eq : GatewayLedger.run {} ((beats.take 10).filterMap id) =
        some {pushed := [recordA,recordB],removed := [recordA,recordB],
              classified := [(recordA,.parseFailed),(recordB,.parseFailed)]} := by decide
    obtain rfl := Option.some.inj (ran.symm.trans eq)
    exact ⟨a,_,cert,valid,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Control. In any valid state whose ledger holds these two records, no
schedule step can remove anything but the first. This quantifies over all
steps of the relation, not only the run above. -/
theorem onlyFront {a z : GatewayAdmissionSchedule.State} {t : Ledger Record} {r : Record}
    (valid : Valid a t) (resident : t.pending = [recordA,recordB])
    (tick : Tick a (some (.pop r)) z) : r = recordA := by
  obtain ⟨u,step,_⟩ := tick.advance valid
  change GatewayLedger.step t (.pop r) = some u at step
  simp only [GatewayLedger.step,resident] at step
  split at step
  · assumption
  · contradiction

/-- The state reached with both records resident satisfies the control's
premises, so the second record cannot be removed there. -/
theorem secondBlocked :
    ∃ (a : GatewayAdmissionSchedule.State) (t : Ledger Record), Valid a t ∧
      t.pending = [recordA,recordB] ∧ ∀ r z, Tick a (some (.pop r)) z → r ≠ recordB := by
  obtain ⟨_,⟨a,t,_,valid,resident,_⟩,_⟩ := compiledOrder
  refine ⟨a,t,valid,resident,fun r z tick same => ?_⟩
  have front := onlyFront valid resident tick
  exact distinct.1 (congrArg Record.bytes (front.symm.trans same))

#print axioms compiledPrefixes
#print axioms compiledOrder
#print axioms onlyFront
#print axioms secondBlocked
end GatewayTwoRecords
