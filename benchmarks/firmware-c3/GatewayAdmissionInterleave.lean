import GatewayAdmissionSchedule

/-! A concrete preemption point inside the unlocked iterator subtraction.
A producer can run between the last load of block metadata and the load
of the back cursor. The paused CPU is restored over the *new* memory.
The linearization point moves past all the intervening ordinary pushes.
The argument requires room in the last block, not an atomic deque read. -/
namespace GatewayAdmissionInterleave
open RV2Lean Machine.RiscV GatewayQueueLocal GatewayDeque GatewayGuard GatewayAdmission
open GatewayAdmissionSchedule GatewayService GatewayGuardService
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem adds {m b out i j xs} (lo : At m b (q+8) i) (hi : At m b (q+24) j)
    (seg : Segment i xs j) (ys : List Pos)
    (steps : History m b (ys.map GatewayLedger.Event.push) out)
    (room : j.index + ys.length < 21) :
    At m out (q+8) i ∧ ∃ z, At m out (q+24) z ∧ z.link = j.link ∧ Segment i (xs++ys) z := by
  generalize ev : ys.map GatewayLedger.Event.push = events at steps
  induction steps generalizing j xs ys with
  | stop =>
    have h : ys = [] := by simpa using ev
    subst ys
    exact ⟨lo,j,hi,rfl,by simpa⟩
  | handoff f g _ ih => exact ih (lo.keep f) (hi.keep g) seg ys room ev
  | more action _ ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at ev
      obtain ⟨rfl,rfl⟩ := ev
      cases action with
      | enqueue start changed other =>
        obtain rfl := hi.unique start
        simp only [List.length_cons] at room
        have same : j.succ.link = j.link ∧ j.succ.index = j.index+1 := by
          simp [Pos.succ,show j.index ≠ 20 by omega]
        obtain ⟨l,z,r,h,s⟩ := ih (lo.keep other) (changed.next start) seg.snoc ys (by omega) rfl
        exact ⟨l,z,r,h.trans same.1,by simpa using s⟩

/-- Memory separation at the time of the refresh. Both the string
metadata and the pointed-to range are above the two global words. -/
def Placed (m : Blocks) (b : C3.Board) : Prop :=
  ∀ slots, GatewayRelocation.Resident m b slots → ∀ p ∈ slots,
    highWater+4 ≤ p ∧ ∀ addr, C3.load b p 4 = some addr → highWater+4 ≤ addr

private theorem protect {m b out} (placed : Placed m b)
    (stable : ∀ a w, highWater+4 ≤ a → C3.load out a w = C3.load b a w) :
    Keep m b out 0 := by
  intro slots res p member
  obtain ⟨hp,ptr⟩ := placed slots res p (by simpa using member)
  unfold GatewayPayload.payload
  rw [stable p _ hp,stable (p+4) _ (by omega)]
  cases h : C3.load b p 4 with
  | none => rfl
  | some a =>
    have ha := ptr a h
    have eq : (fun i => C3.load out (a+i) 1) = (fun i => C3.load b (a+i) 1) :=
      funext fun i => stable _ _ (by omega)
    simp only [Option.bind_eq_bind,Option.bind_some,GatewayPayload.readBytes,eq]

/-- The real interrupted suffix (14 instructions) and uninterrupted
measurement (23 instructions) reach the same board. The consumer's
next branch and cache store use the post-push length. -/
theorem resume {m b paused nextBoard i j xs ys h}
    (lo : At m b (q+8) i) (hi : At m b (q+24) j) (seg : Segment i xs j)
    (site : b.cpu.pc = 0x420523b0) (live : GatewayFIFO.ready b)
    (front : read b.cpu 11 = q+8) (back : read b.cpu 10 = q+24)
    (link : read b.cpu 1 = 0x42054054) (gp : read b.cpu 3 = 0x3fc95000)
    (allocated : j.link ≠ 0) (bounded : j.link < modulus)
    (loRoom : m i.link + 504 < modulus) (hiRoom : m j.link + 504 < modulus)
    (pause : runN GatewayEdge.distance b 9 = some paused)
    (path : GatewayExecution.Prefix m paused (List.map GatewayLedger.Event.push ys) nextBoard)
    (room : j.index + ys.length < 21)
    (size : xs.length + ys.length < 2147483648)
    (previous : C3.load nextBoard highWater 4 = some h) (peak : h < 2147483648)
    (wc : C3.mapped nextBoard cached 4 true = true)
    (wh : C3.mapped nextBoard highWater 4 true = true) (placed : Placed m nextBoard) :
    let shadow := {nextBoard with cpu := b.cpu}
    let n := xs.length + ys.length
    ∃ measured out,
      runN GatewayEdge.distance {nextBoard with cpu := paused.cpu} 14 = some measured ∧
      runN GatewayEdge.distance shadow 23 = some measured ∧
      runN consumerGuard measured (if n ≤ h then 5 else 6) = some out ∧
      C3.load out cached 4 = some n ∧ C3.load out highWater 4 = some (max h n) ∧
      out.cpu.pc = (if n = 0 then 0x420540c2 else 0x4205406c) ∧
      Handoff m nextBoard shadow ∧ Observation m shadow out n := by
  let shadow := {nextBoard with cpu := b.cpu}
  obtain ⟨p,k,a,_,len,_,_,_,_,_,_,_,rg,wr,_,eq⟩ :=
    distanceNodes lo hi seg site live front back allocated bounded (by omega)
  obtain rfl := Option.some.inj (pause.symm.trans a)
  have frame (x : Nat) : Frame b paused x := fun _ _ _ _ => sameLoads rg wr _ _
  obtain ⟨l,z,r,same,all⟩ := adds (lo.keep (frame _)) (hi.keep (frame _)) seg ys
    (GatewayExecution.refinePrefix path) room
  have gap : Handoff m nextBoard shadow :=
    ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  have sz : (xs++ys).length < 2147483648 := by simpa
  have ok : z.link ≠ 0 := same.symm ▸ allocated
  have bd : z.link < modulus := same.symm ▸ bounded
  have space : m z.link + 504 < modulus := same.symm ▸ hiRoom
  have left := l.keep gap.lo
  have right := r.keep gap.hi
  obtain ⟨p',k',a',_,len',_,_,_,_,_,_,_,_,_,_,eq'⟩ :=
    distanceNodes left right all site live front back ok bd sz
  obtain ⟨u,off,lenU⟩ := segmentLength seg
  obtain ⟨v,off',lenV⟩ := segmentLength all
  have ke : k' = k := by omega
  have resumed : p' = {nextBoard with cpu := paused.cpu} := by
    rw [eq',eq,same,ke]
    rfl
  obtain ⟨measured,run,pc,val,g,ready,reg,writes,_⟩ :=
    distanceExact left right all site live front back link ok bd loRoom space sz
  have tail : runN GatewayEdge.distance {nextBoard with cpu := paused.cpu} 14 = some measured := by
    rw [←resumed]
    change runN GatewayEdge.distance shadow (9+14) = _ at run
    unfold runN C3.run at *
    rw [← List.replicate_append_replicate,List.foldlM_append,a'] at run
    exact run
  have old := (sameLoads reg writes highWater 4).trans previous
  have mc : C3.mapped measured cached 4 true = true := by
    rw [C3.mapped,reg]; exact wc
  have mh : C3.mapped measured highWater 4 true = true := by
    rw [C3.mapped,reg]; exact wh
  obtain ⟨out,test,exit,cache,water,_,stable⟩ := refresh pc ready (g.trans gp) val sz old peak mc mh
  have keep : Keep m shadow out 0 := by
    apply protect (show Placed m shadow from fun slots res p mem =>
      placed slots (GatewayMobile.frame res (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)) p mem)
    intro a w ha
    exact (stable a w (.inr (Nat.le_trans (by decide) ha)) (.inr ha)).trans
      (sameLoads reg writes a w)
  simp only [List.length_append] at test exit cache water
  exact ⟨measured,out,tail,run,test,cache,water,exit,gap,
    ⟨_,_,_,h,measured,left,right,all,List.length_append,site,live,front,back,link,gp,ok,bd,
      loRoom,space,sz,previous,peak,wc,wh,run,by simpa using test⟩,keep⟩

#print axioms resume
end GatewayAdmissionInterleave
