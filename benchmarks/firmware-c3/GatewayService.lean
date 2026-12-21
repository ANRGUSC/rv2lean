import GatewayMobile

/-!
Occurrence, content and classification accounting in one simulation.
IDs are unbounded ghost counters assigned at the linked stores, independent
of both data and heap addresses. The concrete state never contains a ledger.
The producer observation includes the bytes in the committed string and
the removal observation is the range at the parser ABI. The only protection
requirement on string storage concerns the slots still live after the step.
-/
namespace GatewayService
open RV2Lean GatewayQueueLocal GatewayDeque GatewayLedger GatewayRelocation
open GatewayPayload (Bytes ReaderAt payload reader)

structure Record where
  id : Nat
  slot : Nat
  bytes : Bytes
  deriving DecidableEq, Repr

structure Counters where
  issued : Nat := 0
  retired : Nat := 0
  active : Option Record := none
  deriving DecidableEq, Repr

def Keep (m : Blocks) (b out : C3.Board) (skip : Nat) :=
  ∀ xs, Resident m b xs → ∀ p ∈ xs.drop skip, payload out p = payload b p

structure Represents (m : Blocks) (b : C3.Board) (c : Counters) (s : Ledger Record) : Prop where
  physical : Resident m b (s.pending.map Record.slot)
  stored : ∀ x ∈ s.pending, payload b x.slot = some x.bytes
  issued : s.pushed.map Record.id = List.range c.issued
  retired : s.removed.map Record.id = List.range c.retired
  waiting : s.pending.map Record.id = List.range' c.retired s.pending.length
  count : c.issued = c.retired + s.pending.length
  active : s.inflight = c.active.toList

inductive Action : Blocks → C3.Board → Counters → Event Record → Blocks → C3.Board → Counters → Prop
  | put {m b c n out slot data} :
      GatewayMobile.Put m b slot n out →
      payload out slot = some data → data ≠ [] → Keep m b out 0 →
      Action m b c (.push ⟨c.issued,slot,data⟩) n out {c with issued := c.issued+1}
  | take {m b c out i parser sp ptr len data} :
      c.active = none → GatewayExecution.Prefix m b [.pop i] out →
      ReaderAt b parser (i.slot m) sp ptr len → reader parser sp = some data →
      Keep m b out 1 →
      Action m b c (.pop ⟨c.retired,i.slot m,data⟩) m out
        {c with retired := c.retired+1, active := some ⟨c.retired,i.slot m,data⟩}
  | reject {m b c out why} :
      Frame b out (q+8) → Frame b out (q+24) → Keep m b out 0 →
      Action m b c (.reject why) m out c
  | complete {m last c gate ret out inputs v x} :
      c.active = some x → GatewayOrderedDispatch.Completion last gate ret out inputs v →
      Keep m last out 0 →
      Action m last c (.outcome x (GatewayPublish.result gate ret)) m out {c with active := none}

private theorem keepAll {m b out c s} (rep : Represents m b c s) (f : Keep m b out 0) :
    ∀ x ∈ s.pending, payload out x.slot = some x.bytes := by
  intro x hx
  exact (f _ rep.physical _ (by simpa using List.mem_map_of_mem (f := Record.slot) hx)).trans
    (rep.stored x hx)

theorem advance {m b c e n out d s} (rep : Represents m b c s)
    (a : Action m b c e n out d) :
    ∃ t, GatewayLedger.step s e = some t ∧ Represents n out d t := by
  cases a with
  | put path sample nonempty keep =>
    rename_i p data
    let x : Record := ⟨c.issued,p,data⟩
    refine ⟨{s with pushed := s.pushed ++ [x], pending := s.pending ++ [x]},rfl,
      ⟨?_,?_,?_,rep.retired,?_,?_,rep.active⟩⟩
    · simpa [x] using path.effect rep.physical
    · intro y hy
      rcases List.mem_append.mp hy with h|h
      · exact keepAll (s := s) rep keep y h
      · obtain rfl := List.mem_singleton.mp h
        exact sample
    · simp [x,rep.issued,List.range_succ]
    · simp [x,rep.waiting,List.range'_concat,rep.count]
    · simp [rep.count,Nat.add_assoc]
  | take idle path observed sample keep =>
    rename_i i parser sp ptr len data
    obtain ⟨ys,eq,res⟩ := GatewayMobile.remove rep.physical path
    cases hp : s.pending with
    | nil => simp [hp] at eq
    | cons x xs =>
      simp only [hp,List.map_cons,List.cons.injEq] at eq
      have ids := rep.waiting
      rw [hp,List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at ids
      have id := ids.1
      have slot := eq.1
      have taken := rep.stored x (by simp [hp])
      rw [slot,← observed.exact] at taken
      have value := Option.some.inj (taken.symm.trans sample)
      have same : x = ⟨c.retired,i.slot m,data⟩ := by rw [←id,←slot,←value]
      have none : s.inflight = [] := by rw [rep.active,idle]; rfl
      refine ⟨{s with pending := xs, removed := s.removed ++ [x], inflight := [x]},
        by simp [GatewayLedger.step,hp,none,same], ⟨?_,?_,rep.issued,?_,ids.2,?_,?_⟩⟩
      · exact eq.2.symm ▸ res
      · intro y hy
        have f := keep _ rep.physical y.slot (by
          rw [hp,List.map_cons]
          exact List.mem_map_of_mem hy)
        exact f.trans (rep.stored y (by simp [hp,hy]))
      · simp [rep.retired,id,List.range_succ]
      · have := rep.count
        rw [hp,List.length_cons] at this
        change c.issued = c.retired + 1 + xs.length
        omega
      · simp [same]
  | reject f g keep =>
    exact ⟨_,rfl,⟨GatewayMobile.frame rep.physical f g, keepAll (s := s) rep keep,rep.issued,
      rep.retired,rep.waiting,rep.count,rep.active⟩⟩
  | complete active h keep =>
    rename_i gate ret inputs v x
    have busy : s.inflight = [x] := by rw [rep.active,active]; rfl
    refine ⟨GatewayPublish.finish s x (GatewayPublish.result gate ret),
      by simp [GatewayLedger.step,busy,GatewayPublish.finish],
      ⟨?_,keepAll (s := s) rep keep,rep.issued,rep.retired,rep.waiting,rep.count,rfl⟩⟩
    exact GatewayMobile.frame rep.physical (h.preserve (by decide) h.front)
      (h.preserve (by decide) h.back)

inductive Trace : Blocks → C3.Board → Counters → List (Event Record) →
    Blocks → C3.Board → Counters → Prop
  | stop {m b c} : Trace m b c [] m b c
  | more {m b c e n out d es l z k} : Action m b c e n out d →
      Trace n out d es l z k → Trace m b c (e::es) l z k

theorem simulate {m b c es n out d s} (rep : Represents m b c s)
    (path : Trace m b c es n out d) :
    ∃ t, GatewayLedger.run s es = some t ∧ Represents n out d t := by
  induction path generalizing s with
  | stop => exact ⟨_,rfl,rep⟩
  | more a _ ih =>
    obtain ⟨u,step,mid⟩ := advance rep a
    obtain ⟨t,run,last⟩ := ih mid
    exact ⟨t,by simp [GatewayLedger.run,step,run],last⟩

theorem fifo {m b es n out d start}
    (f : At m b (q+8) start) (g : At m b (q+24) start)
    (path : Trace m b {} es n out d) :
    ∃ t, GatewayLedger.run {} es = some t ∧ Represents n out d t ∧
      (t.pushed.map Record.id).Nodup ∧ t.removed ++ t.pending = t.pushed ∧
      t.classified.map Prod.fst ++ d.active.toList = t.removed := by
  have init : Represents m b {} {} :=
    ⟨⟨_,_,_,f,g,.nil _,rfl⟩,by simp,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,hr,rep⟩ := simulate init path
  obtain ⟨p,q'⟩ := order_and_accounting _ _ hr
  exact ⟨t,hr,rep,by rw [rep.issued]; exact List.nodup_range,p,by rwa [← rep.active]⟩

/-- Cutting a machine history needs no additional acceptance premise. -/
theorem splitAt {m b c es n out d} (h : Trace m b c es n out d) (k : Nat) :
    ∃ a x q', Trace m b c (es.take k) a x q' ∧ Trace a x q' (es.drop k) n out d := by
  induction h generalizing k with
  | stop => exact ⟨_,_,_,by simp; exact .stop,by simp; exact .stop⟩
  | more a tail ih =>
    cases k with
    | zero => exact ⟨_,_,_,.stop,.more a tail⟩
    | succ k =>
      obtain ⟨_,_,_,left,right⟩ := ih k
      exact ⟨_,_,_,.more a left,right⟩

def reason : Event Record → Option Rejection
  | .reject r => some r
  | _ => none

theorem rejections {s t : Ledger Record} {es}
    (run : GatewayLedger.run s es = some t) :
    t.rejections = s.rejections ++ es.filterMap reason := by
  induction es generalizing s with
  | nil =>
    simp [GatewayLedger.run] at run
    simp [run]
  | cons e es ih =>
    cases he : GatewayLedger.step s e with
    | none => simp [GatewayLedger.run,he] at run
    | some u =>
      have rest : GatewayLedger.run u es = some t := by simpa [GatewayLedger.run,he] using run
      rw [ih rest]
      cases e with
      | push _ | reject _ =>
        cases Option.some.inj he
        simp [List.filterMap,reason]
      | pop _ =>
        cases hp : s.pending <;> simp [GatewayLedger.step,hp] at he
        obtain ⟨_,rfl⟩ := he
        simp [List.filterMap,reason]
      | outcome _ _ =>
        cases hp : s.inflight <;> simp [GatewayLedger.step,hp] at he
        obtain ⟨_,rfl⟩ := he
        simp [List.filterMap,reason]

theorem everyPrefix {m b es n out d start}
    (f : At m b (q+8) start) (g : At m b (q+24) start)
    (path : Trace m b {} es n out d) (k : Nat) :
    ∃ a x c t, Trace m b {} (es.take k) a x c ∧
      GatewayLedger.run {} (es.take k) = some t ∧ Represents a x c t ∧
      (t.pushed.map Record.id).Nodup ∧ t.removed ++ t.pending = t.pushed ∧
      t.classified.map Prod.fst ++ c.active.toList = t.removed ∧
      t.rejections = (es.take k).filterMap reason := by
  obtain ⟨a,x,c,left,_⟩ := splitAt path k
  obtain ⟨t,r,rep,fresh,order,classification⟩ := fifo f g left
  exact ⟨a,x,c,t,left,r,rep,fresh,order,classification,rejections r⟩

#print axioms fifo
#print axioms everyPrefix
end GatewayService
