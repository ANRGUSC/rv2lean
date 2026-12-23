import GatewayRelocation

/-! From compiled deque operations to a physical queue under a changing map.
The handoff to a copied map is allowed inside an edge push. The selected
slot is read before that handoff. Neither direction of map motion nor the
address of any subsequently allocated block determines FIFO order. -/
namespace GatewayMobile
open RV2Lean Machine.RiscV GatewayQueueLocal GatewayDeque GatewayLedger
open GatewayRelocation GatewayExecution GatewayQueueScenario

theorem frame {m b out xs} (h : Resident m b xs)
    (f : Frame b out (q+8)) (g : Frame b out (q+24)) : Resident m out xs := by
  obtain ⟨i,j,ys,lo,hi,s,eq⟩ := h
  exact ⟨_,_,_,lo.keep f,hi.keep g,s,eq⟩

private theorem single {m b out slots e}
    (h : Resident m b slots) (path : History m b [e] out) :
    ∃ ps t, ps.map (fun p => p.slot m) = slots ∧
      GatewayLedger.step { pushed := ps, pending := ps } e = some t ∧
      Resident m out (t.pending.map (fun p => p.slot m)) := by
  obtain ⟨i,j,xs,lo,hi,s,eq⟩ := h
  have init : Layout m i b {pushed := xs, pending := xs} :=
    ⟨i,j,lo,hi,s,.nil _,s⟩
  obtain ⟨t,run,a,d,l,r,_,_,seg⟩ := GatewayDeque.simulate init path
  exact ⟨xs, t, eq, by simpa [GatewayLedger.run] using run, _,_,_,l,r,seg,rfl⟩

theorem append {m b out slots i} (h : Resident m b slots)
    (path : History m b [.push i] out) : Resident m out (slots ++ [i.slot m]) := by
  obtain ⟨ps,t,rfl,he,ht⟩ := single h path
  cases Option.some.inj he
  simpa using ht

theorem remove {m b out slots i} (h : Resident m b slots)
    (path : GatewayExecution.Prefix m b [.pop i] out) :
    ∃ ys, slots = i.slot m :: ys ∧ Resident m out ys := by
  obtain ⟨ps,t,rfl,he,ht⟩ := single h (refinePrefix path)
  cases ps with
  | nil => simp [GatewayLedger.step] at he
  | cons x xs =>
    simp [GatewayLedger.step] at he
    obtain ⟨rfl,rfl⟩ := he
    exact ⟨_,rfl,ht⟩

/-- A relocated push. The entry is the selected producer branch.
The copy can allocate or recenter within the original map. Both the
rebind and the later cursor commit execute on the linked image. -/
structure Grow (m n : Blocks) (b out : C3.Board) (i j : Pos) (dst : Nat)
    (selected c u r : C3.Board) : Prop where
  site : b.cpu.pc = 0x4205554c
  live : GatewayFIFO.ready b
  queue : read b.cpu 8 = q
  test : C3.run pushCaller b (List.replicate 5 .run) = some selected
  branch : selected.cpu.pc = 0x42055578
  rebind : Rebase m n b u i j dst c
  front : Frame u r (q+8)
  back : Frame u r (q+24)
  ready : GatewayFIFO.ready r
  commit : PushReturn n (GatewayRelocation.move i.link dst j) r out selected.cpu.pc

theorem grow {m n b out i j dst selected c u r xs}
    (a : Grow m n b out i j dst selected c u r) (before : Resident m b xs) :
    read selected.cpu 10 = j.slot m ∧ Resident n out (xs ++ [j.slot m]) := by
  have h := a.rebind
  obtain ⟨v,exec,arm,slot,_⟩ :=
    GatewayEdgeGuard.producer h.hi a.site a.live a.queue h.inputs.endRoom
  obtain rfl := Option.some.inj (exec.symm.trans a.test)
  refine ⟨slot,?_⟩
  have last : j.index = 20 := by
    by_cases ne : j.index = 20
    · exact ne
    rw [ite_eq_right ne] at arm
    have := a.branch
    omega
  obtain ⟨after,_,_⟩ := rebase h before
  obtain ⟨lo,hi,ps,l,f,seg,_⟩ := before
  obtain rfl := h.lo.unique l
  obtain rfl := h.hi.unique f
  have same := h.copy.equal (nondecreasing seg) (Nat.le_refl _) (aligned seg).1
  have nh : At n u (q+24) (GatewayRelocation.move i.link dst j) := by
    obtain ⟨y,run,_,_,back,_⟩ := GatewayEdgeCommit.MapUpdate.compiled h.inputs
    obtain rfl := Option.some.inj (run.symm.trans h.update)
    refine ⟨h.hi.valid, back.1.trans ?_, ?_, ?_, back.2.2.2⟩
    · simpa [GatewayRelocation.move,Pos.slot,same] using (h.hi.keep h.copy.back).cur
    · simpa [GatewayRelocation.move,same] using back.2.1
    · simpa [GatewayRelocation.move,same] using back.2.2.1
  have ret := a.commit
  rw [a.branch] at ret
  have oldSlot : (GatewayRelocation.move i.link dst j).slot n = j.slot m := by simp [GatewayRelocation.move,Pos.slot,same]
  cases ret with
  | boundary pc base link w nodeBound blockBound saved one two stack run =>
    obtain ⟨actual,hr,eff⟩ := GatewayDeque.pushEdge (nh.keep a.back) last pc a.ready base link w
      nodeBound blockBound _ _ _ saved one two stack
    obtain rfl := Option.some.inj (hr.symm.trans run)
    rw [← oldSlot]
    exact append (frame after a.front a.back) (.more eff .stop)

/-- Allow both stable-map commits and moving-map commits. -/
inductive Put : Blocks → C3.Board → Nat → Blocks → C3.Board → Prop
  | regular {m b out i} : GatewayExecution.Prefix m b [.push i] out →
      Put m b (i.slot m) m out
  | relocated {m n b out i j dst selected c u r} :
      Grow m n b out i j dst selected c u r → Put m b (j.slot m) n out

theorem Put.effect {m b p n out xs} (a : Put m b p n out) (before : Resident m b xs) :
    Resident n out (xs ++ [p]) := by
  cases a with
  | regular h => exact append before (refinePrefix h)
  | relocated h => exact (grow h before).2

#print axioms grow
end GatewayMobile
