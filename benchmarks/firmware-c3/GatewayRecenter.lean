import GatewayService

/-! A map with eight entries, one live record and its last pointer slot in use.
Push another copy, taking the linked recenter arm. No map-copy oracle is used.
The new data block allocation is the explicit ABI handoff in GatewayEdge. -/
namespace GatewayRecenter
open RV2Lean Machine.RiscV GatewayQueueLocal GatewayQueueScenario GatewayEdge
open GatewayDeque GatewayRelocation GatewayMobile GatewayEdgeCommit GatewayExecution

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def srcNode := 0x3fca801c
def dstNode := 0x3fca800c
def first : Pos := ⟨srcNode,19⟩
def second : Pos := ⟨srcNode,20⟩
def before : Blocks := fun _ => oldBlock
def after : Blocks := fun p => if p = dstNode then oldBlock else newBlock

-- Both iterators start at slot 19 of the last map entry.
def initial : C3.Board :=
  {edgeBoard with regions := [
    ⟨⟨q,8,true⟩,"0080ca3f08000000"⟩,
    ⟨⟨q+8,16,true⟩,"e85fca3f205eca3f1860ca3f1c80ca3f"⟩,
    ⟨⟨q+24,16,true⟩,"e85fca3f205eca3f1860ca3f1c80ca3f"⟩,
    ⟨⟨0x3fca8000,28,true⟩,""⟩, ⟨⟨srcNode,4,true⟩,"205eca3f"⟩] ++ edgeBoard.regions.drop 4 }

def entry : Option C3.Board := do
  let (one,slot) ← admit initial
  guard (slot == front-24)
  let setup := setRegs one pushCaller.entry fun r => if r = 2 then stack else if r = 18 then src else 0
  C3.run pushCaller setup [.run,.run]

def throughMove (v : C3.Board) : Option C3.Board := do
  let aux ← C3.run edgeCaller v [.run,.run]
  let sub ← C3.run pushAux aux (List.replicate 14 .run)
  let measured ← C3.run distance sub (List.replicate 23 .run)
  guard (read measured.cpu 10 == 1)
  -- Copy a single map pointer using the linked lw / sw pair.
  C3.run pushAux measured (List.replicate 30 .run)

def throughCopy (u : C3.Board) : Option C3.Board := do
  let alloc ← C3.run pushAux u [.run,.run]
  guard (alloc.cpu.pc == 0x42133694 && read alloc.cpu 10 == 504)
  let ctor ← C3.run pushAux (onAllocation alloc) (List.replicate 4 .run)
  guard (ctor.cpu.pc == copyCtor.entry && read ctor.cpu 10 == front)
  C3Segments.run [copyCtor,copyOne] ctor (List.replicate 31 .run)

def replay : Option (C3.Board × C3.Board × C3.Board × C3.Board × C3.Board × C3.Board) := do
  let b ← entry
  let selected ← C3.run pushCaller b (List.replicate 5 .run)
  let c ← throughMove selected
  let u ← C3.run pushAux c (List.replicate 11 .run)
  let r ← throughCopy u
  let out ← C3.run pushAux r (List.replicate 11 .run)
  return (b,selected,c,u,r,out)

abbrev Stages := C3.Board × C3.Board × C3.Board × C3.Board × C3.Board × C3.Board

private def frontFields := [some (front-24), some oldBlock, some (oldBlock+504), some srcNode]
private def backFields := [some front, some oldBlock, some (oldBlock+504), some srcNode]

private theorem iterators {b c p} (eq : fields c p = fields b p) : Frame b c p := by
  simp only [fields,List.cons.injEq,and_true] at eq
  intro a l r d
  have : a = p ∨ a = p+4 ∨ a = p+8 ∨ a = p+12 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact eq.1
  · exact eq.2.1
  · exact eq.2.2.1
  · exact eq.2.2.2

private def valid (x : Stages) : Prop :=
  let (b,v,c,u,r,out) := x
  b.cpu.pc = 0x4205554c ∧ GatewayFIFO.ready b ∧ read b.cpu 8 = q ∧
  v.cpu.pc = 0x42055578 ∧ fields b (q+8) = frontFields ∧ fields b (q+24) = backFields ∧
  fields c (q+8) = fields b (q+8) ∧ fields c (q+24) = fields b (q+24) ∧
  C3.load b srcNode 4 = some oldBlock ∧ C3.load c dstNode 4 = some oldBlock ∧
  c.cpu.pc = 0x42052756 ∧ GatewayFIFO.ready c ∧ read c.cpu 8 = q ∧ read c.cpu 9 = dstNode ∧
  read c.cpu 20 = 0 ∧ Mutable c (q+8) ∧ Mutable c (q+24) ∧
  fields r (q+8) = fields u (q+8) ∧ fields r (q+24) = fields u (q+24) ∧
  GatewayFIFO.ready r ∧ r.cpu.pc = 0x4205278a ∧ read r.cpu 8 = q ∧
  C3.load r (dstNode+4) 4 = some newBlock ∧ Mutable r (q+24) ∧
  C3.load r (addr r.cpu 2 28) 4 = some 0x42055580 ∧
  C3.load r (addr r.cpu 2 20) 4 = some 0 ∧
  C3.load r (addr r.cpu 2 16) 4 = some src ∧
  (addr r.cpu 2 16 + 4 ≤ q+24 ∨ q+40 ≤ addr r.cpu 2 16) ∧
  GatewayPayload.payload b (front-24) = some [49] ∧
  GatewayPayload.payload out (front-24) = some [49] ∧
  GatewayPayload.payload out front = some [49]

private instance (x : Stages) : Decidable (valid x) := by
  rcases x with ⟨b,v,c,u,r,out⟩
  unfold valid
  dsimp only
  unfold GatewayFIFO.ready Mutable
  infer_instance

private theorem checked : (replay.map fun x => decide (valid x)) = some true := by rfl

theorem movingPush :
    ∃ b v c u r out, replay = some (b,v,c,u,r,out) ∧
      Grow before after b out first second dstNode v c u r ∧
      Resident after out [front-24,front] ∧
      GatewayPayload.payload b (front-24) = some [49] ∧
      GatewayPayload.payload out (front-24) = some [49] ∧
      GatewayPayload.payload out front = some [49] := by
  have ok := checked
  obtain ⟨⟨b,v,c,u,r,out⟩,run,h⟩ := Option.map_eq_some_iff.mp ok
  have data := of_decide_eq_true h
  obtain ⟨pc,live,base,branch,frontAt,backAt,f,g,old,new,start,ready,queue,dst,span,w1,w2,
    f',g',ready',site,queue',link,w3,ra,s1,s2,bound,stored⟩ := data
  have steps := run
  simp only [replay,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,
    Prod.mk.injEq] at steps
  obtain ⟨b',_,v',test,c',_,u',update,r',_,o',commit,hb,hv,hc,hu,hr,ho⟩ := steps
  subst b' v' c' u' r' o'
  simp only [fields,frontFields,backFields,List.cons.injEq,and_true] at frontAt backAt
  have lo : At before b (q+8) first :=
    ⟨by decide,frontAt.1,frontAt.2.1,frontAt.2.2.1,frontAt.2.2.2⟩
  have hi : At before b (q+24) second :=
    ⟨by decide,backAt.1,backAt.2.1,backAt.2.2.1,backAt.2.2.2⟩
  have cp : Copy before after b c first second dstNode := by
    refine ⟨iterators f,iterators g,?_,?_,?_⟩
    all_goals
      intro p l z _
      obtain rfl := Nat.le_antisymm (show p ≤ srcNode from z) (show srcNode ≤ p from l)
    · exact old
    · exact new
    · exact new.trans old.symm
  have reb : Rebase before after b u first second dstNode c :=
    ⟨lo,hi,cp,⟨start,ready,queue,dst,span,by decide,by decide,by decide,new,new,by decide,w1,w2⟩,
      update⟩
  have growStep : Grow before after b out first second dstNode v c u r := by
    refine ⟨pc,live,base,test,branch,reb,iterators f',iterators g',ready',?_⟩
    rw [branch]
    exact .boundary site queue' link w3 (by decide) (by decide) ra s1 s2 bound commit
  have init : Resident before b [front-24] := ⟨_,_,[first],lo,hi,.cons (.nil _),rfl⟩
  exact ⟨_,_,_,_,_,_,run,growStep,(grow growStep init).2,stored⟩

private theorem unique {a xs ys z} (s : Segment a xs z) (t : Segment a ys z) : xs = ys := by
  induction s generalizing ys with
  | nil =>
    cases t with
    | nil => rfl
    | cons rest =>
      have h := interval (.cons rest) (List.mem_cons_self)
      omega
  | cons rest ih =>
    cases t with
    | nil =>
      have h := interval (.cons rest) (List.mem_cons_self)
      omega
    | cons t => rw [ih t]

/-- The new record receives ID 1 while the prior live ID 0 remains
resident at the same address with the same bytes after the map moves. -/
theorem serviceStep :
    ∃ b out, GatewayService.Action before b {issued := 1}
        (.push ⟨1,front,[49]⟩) after out {issued := 2} ∧
      GatewayService.Represents after out {issued := 2}
        {pushed := [⟨0,front-24,[49]⟩,⟨1,front,[49]⟩],
         pending := [⟨0,front-24,[49]⟩,⟨1,front,[49]⟩]} := by
  obtain ⟨b,v,c,u,r,out,_,h,_,pre,held,sample⟩ := movingPush
  have lo := h.rebind.lo
  have hi := h.rebind.hi
  have seg : Segment first [first] second := .cons (.nil _)
  have frame : GatewayService.Keep before b out 0 := by
    rintro slots ⟨i,j,xs,a,d,s,rfl⟩ p mem
    obtain rfl := lo.unique a
    obtain rfl := hi.unique d
    obtain rfl := unique s seg
    have eq : p = front-24 := List.mem_singleton.mp mem
    rw [eq,pre,held]
  have step : GatewayService.Action before b {issued := 1}
      (.push ⟨1,front,[49]⟩) after out {issued := 2} :=
    .put (.relocated h) sample (by decide) frame
  have initialRep : GatewayService.Represents before b {issued := 1}
      {pushed := [⟨0,front-24,[49]⟩],pending := [⟨0,front-24,[49]⟩]} := by
    refine ⟨⟨_,_,_,lo,hi,seg,rfl⟩,?_,rfl,rfl,rfl,rfl,rfl⟩
    intro y mem
    obtain rfl := List.mem_singleton.mp mem
    exact pre
  obtain ⟨t,run,rep⟩ := GatewayService.advance initialRep step
  cases Option.some.inj run
  exact ⟨b,out,step,rep⟩

#print axioms movingPush
#print axioms serviceStep
end GatewayRecenter
