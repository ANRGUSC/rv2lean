import GatewayAdmission
import GatewayAdmissionDistance
import GatewayService

/-!
The serialized gateway service with actual terminal caller decisions.
No rejection can be fabricated from a queue-preserving frame alone.
A push or removal needs the successful mutex branch on its own path.
The model allows a scheduler handoff that preserves the live storage
between visible actions. Omitted code and FreeRTOS remain obligations.
-/
namespace GatewayGuardService
open RV2Lean Machine.RiscV GatewayQueueLocal GatewayDeque GatewayLedger
open GatewayGuard GatewayAdmission GatewayRelocation GatewayService
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Relate the independently read segment to the word stored by the caller.
This is a sampling-time result. It is intentionally silent about a later
queue state after producers have run. -/
theorem sample {m : Blocks} {b : C3.Board} {i j : Pos} {xs : List Pos} {h : Nat}
    (lo : At m b (q+8) i) (hi : At m b (q+24) j) (seg : Segment i xs j)
    (site : b.cpu.pc = 0x420523b0) (live : GatewayFIFO.ready b)
    (front : read b.cpu 11 = q+8) (back : read b.cpu 10 = q+24)
    (link : read b.cpu 1 = 0x42054054) (gp : read b.cpu 3 = 0x3fc95000)
    (allocated : j.link ≠ 0) (bounded : j.link < modulus)
    (loRoom : m i.link + 504 < modulus) (hiRoom : m j.link + 504 < modulus)
    (size : xs.length < 2147483648) (previous : C3.load b highWater 4 = some h)
    (peak : h < 2147483648)
    (wc : C3.mapped b cached 4 true = true) (wh : C3.mapped b highWater 4 true = true) :
    ∃ measured out, runN GatewayEdge.distance b 23 = some measured ∧
      runN consumerGuard measured (if xs.length ≤ h then 5 else 6) = some out ∧
      C3.load out cached 4 = some xs.length ∧ C3.load out highWater 4 = some (max h xs.length) ∧
      At m out (q+8) i ∧ At m out (q+24) j ∧
      (xs = [] → Rejected measured .emptyDrain out) ∧
      (xs ≠ [] → out.cpu.pc = 0x4205406c) := by
  obtain ⟨measured,run,pc,val,gp',ready,rg,wr,_⟩ :=
    distanceExact lo hi seg site live front back link allocated bounded loRoom hiRoom size
  have old := (sameLoads rg wr _ _).trans previous
  have cache : C3.mapped measured cached 4 true = true := by
    simpa only [C3.mapped, rg] using wc
  have top : C3.mapped measured highWater 4 true = true := by
    simpa only [C3.mapped, rg] using wh
  obtain ⟨out,step,exit,stored,maximum,_,stable⟩ :=
    refresh pc ready (gp'.trans gp) val size old peak cache top
  have frame (p : Nat) (h : p = q+8 ∨ p = q+24) : Frame b out p := by
    intro a l u _
    unfold q at h
    exact (stable a 4 (by unfold cached; omega) (by unfold highWater; omega)).trans
      (sameLoads rg wr a 4)
  refine ⟨measured,out,run,step,stored,maximum,lo.keep (frame _ (.inl rfl)),
    hi.keep (frame _ (.inr rfl)),?_,?_⟩
  · intro empty
    exact .emptyDrain pc ready (gp'.trans gp) val size old peak cache top step
      (by simpa only [empty,List.length_nil,ite_true] using exit)
  · intro ne
    simpa [ne] using exit

/-- The successful producer branch enters the linked setup of the queue
base, including the two instructions preceding the compiled block test. -/
theorem enterPush {b : C3.Board} (site : b.cpu.pc = 0x4205550c) (live : GatewayFIFO.ready b)
    (granted : read b.cpu 10 ≠ 0) :
    ∃ selected out, C3.step producerTake b .run = some selected ∧
      runN GatewayQueueScenario.pushCaller selected 2 = some out ∧
      out.cpu.pc = 0x4205554c ∧ read out.cpu 8 = q ∧ GatewayFIFO.ready out ∧
      out.regions = b.regions ∧ out.writes = b.writes := by
  let selected := jump b 0x42055544
  let base := GatewayAdmission.put selected 14 0x3fc9b000 0x42055548
  let out := GatewayAdmission.put base 8 q 0x4205554c
  have first : C3.step GatewayQueueScenario.pushCaller selected .run = some base := by
    rw [resolve GatewayQueueScenario.pushCaller selected 0x42055544 4 (.lui 14 261275) rfl live
      (by decide +kernel) (by decide +kernel)]
    rfl
  have second : C3.step GatewayQueueScenario.pushCaller base .run = some out := by
    rw [resolve GatewayQueueScenario.pushCaller base 0x42055548 4 (.addi 8 14 1592) rfl live
      (by decide +kernel) (by decide +kernel)]
    rfl
  refine ⟨selected,out,?_,?_,rfl,rfl,live,rfl,rfl⟩
  · rw [producerMutex b site live, ite_eq_right granted]
  · change C3.run GatewayQueueScenario.pushCaller selected [.run,.run] = _
    simp [C3.run,List.foldlM,first,second]

/-- The scheduler may run other code between observation points.
Only the physical queue and live strings are framed. -/
structure Handoff (m : Blocks) (b next : C3.Board) : Prop where
  lo : Frame b next (q+8)
  hi : Frame b next (q+24)
  keep : Keep m b next 0

theorem Handoff.transfer {m b next c t} (h : Handoff m b next) (rep : Represents m b c t) :
    Represents m next c t := by
  refine ⟨GatewayMobile.frame rep.physical h.lo h.hi, ?_,rep.issued,rep.retired,
    rep.waiting,rep.count,rep.active⟩
  intro x member
  exact (h.keep _ rep.physical _ (by simpa using List.mem_map_of_mem (f := Record.slot) member)).trans
    (rep.stored x member)

/-- Branch evidence is tied to the actual starting board of the event.
The caller, serializer, lock result and reader handoffs remain explicit.
In particular we do not require the cache to match the current length. -/
inductive Checked : Blocks → C3.Board → Counters → GatewayLedger.Event Record →
    Blocks → C3.Board → Counters → Prop
  | push {m b c x n out d locked selected} :
      locked.cpu.pc = 0x4205550c → GatewayFIFO.ready locked →
      C3.step producerTake locked .run = some selected → selected.cpu.pc = 0x42055544 →
      runN GatewayQueueScenario.pushCaller selected 2 = some b →
      GatewayService.Action m b c (.push x) n out d → Checked m b c (.push x) n out d
  | pop {m b c x n out d locked} :
      locked.cpu.pc = 0x4205409c → GatewayFIFO.ready locked →
      C3.step consumerTake locked .run = some b → b.cpu.pc = 0x420540d6 →
      GatewayService.Action m b c (.pop x) n out d → Checked m b c (.pop x) n out d
  | reject {m b c out why} : Rejected b why out → Keep m b out 0 →
      Checked m b c (.reject why) m out c
  | complete {m b c x o n out d} : GatewayService.Action m b c (.outcome x o) n out d →
      Checked m b c (.outcome x o) n out d

def justification (b : C3.Board) : GatewayLedger.Event Record → Prop
  | .reject why => GatewayAdmission.reason b why
  | .push _ => b.cpu.pc = 0x4205554c ∧ read b.cpu 8 = q ∧
      ∃ locked selected, read locked.cpu 10 ≠ 0 ∧
        C3.step producerTake locked .run = some selected ∧
        runN GatewayQueueScenario.pushCaller selected 2 = some b
  | .pop _ => b.cpu.pc = 0x420540d6 ∧
      ∃ locked, read locked.cpu 10 ≠ 0 ∧ C3.step consumerTake locked .run = some b
  | .outcome _ _ => True

theorem Checked.sound {m b c e n out d} (a : Checked m b c e n out d) :
    justification b e ∧ GatewayService.Action m b c e n out d := by
  cases a with
  | push site live branch success setup action =>
    rename_i x locked selected
    have granted : read locked.cpu 10 ≠ 0 := by
      intro failed
      rw [producerMutex locked site live,ite_eq_left failed] at branch
      obtain rfl := Option.some.inj branch
      simp [GatewayAdmission.jump] at success
    obtain ⟨u,v,h1,h2,pc,base,_⟩ := enterPush site live granted
    obtain rfl := Option.some.inj (h1.symm.trans branch)
    obtain rfl := Option.some.inj (h2.symm.trans setup)
    exact ⟨⟨pc,base,locked,u,granted,h1,h2⟩,action⟩
  | pop site live branch success action =>
    rename_i x locked
    have granted : read locked.cpu 10 ≠ 0 := by
      intro failed
      rw [consumerMutex locked site live,ite_eq_left failed] at branch
      obtain rfl := Option.some.inj branch
      simp [GatewayAdmission.jump] at success
    exact ⟨⟨success,locked,granted,branch⟩,action⟩
  | reject rejected keep =>
    obtain ⟨why,f,g⟩ := rejected.sound
    exact ⟨why,.reject f g keep⟩
  | complete action => exact ⟨True.intro,action⟩

inductive GuardTrace : Blocks → C3.Board → Counters → List (GatewayLedger.Event Record) →
    Blocks → C3.Board → Counters → Prop
  | stop {m b c} : GuardTrace m b c [] m b c
  | more {m b start c e n out d es l z k} : Handoff m b start → Checked m start c e n out d →
      GuardTrace n out d es l z k → GuardTrace m b c (e::es) l z k

theorem runTrace {m b c es n out d s} (rep : Represents m b c s)
    (path : GuardTrace m b c es n out d) :
    ∃ t, GatewayLedger.run s es = some t ∧ Represents n out d t ∧
      ∀ e ∈ es, ∃ gate, justification gate e := by
  induction path generalizing s with
  | stop => exact ⟨_,rfl,rep,by simp⟩
  | more gap check _ ih =>
    obtain ⟨why,a⟩ := check.sound
    obtain ⟨u,he,mid⟩ := GatewayService.advance (gap.transfer rep) a
    obtain ⟨t,hr,final,checked⟩ := ih mid
    refine ⟨t,by simp [GatewayLedger.run,he,hr],final,?_⟩
    intro e member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨_,why⟩
    · exact checked e member

theorem cut {m b c es n out d} (h : GuardTrace m b c es n out d) (k : Nat) :
    ∃ a x u, GuardTrace m b c (es.take k) a x u ∧ GuardTrace a x u (es.drop k) n out d := by
  induction h generalizing k with
  | stop => exact ⟨_,_,_,by simp; exact .stop,by simp; exact .stop⟩
  | more gap a tail ih =>
    cases k with
    | zero => exact ⟨_,_,_,.stop,.more gap a tail⟩
    | succ k =>
      obtain ⟨_,_,_,left,right⟩ := ih k
      exact ⟨_,_,_,.more gap a left,right⟩

/-- Every represented prefix accounts for all and only the rejection reasons
observed at the compiled decision gates, separately from removals and outcomes. -/
theorem everyPrefix {m b es n out d start}
    (f : At m b (q+8) start) (g : At m b (q+24) start)
    (path : GuardTrace m b {} es n out d) (k : Nat) :
    ∃ a x c t, GuardTrace m b {} (es.take k) a x c ∧
      GatewayLedger.run {} (es.take k) = some t ∧ Represents a x c t ∧
      (t.pushed.map Record.id).Nodup ∧ t.removed ++ t.pending = t.pushed ∧
      t.classified.map Prod.fst ++ c.active.toList = t.removed ∧
      t.rejections = (es.take k).filterMap GatewayService.reason ∧
      ∀ e ∈ es.take k, ∃ gate, justification gate e := by
  have init : Represents m b {} {} :=
    ⟨⟨_,_,_,f,g,.nil _,rfl⟩,by simp,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,x,c,left,_⟩ := cut path k
  obtain ⟨t,r,rep,justified⟩ := runTrace init left
  obtain ⟨admissions,exits⟩ := order_and_accounting _ _ r
  exact ⟨a,x,c,t,left,r,rep,by rw [rep.issued]; exact List.nodup_range, admissions,
    by rwa [← rep.active], GatewayService.rejections r, justified⟩

#print axioms sample
#print axioms Checked.sound
#print axioms everyPrefix
end GatewayGuardService
