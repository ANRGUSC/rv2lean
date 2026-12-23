import TasmotaOffCommand

/-!
Forward simulation for execution on a larger RAM map. The hardware and
callback ABI models stay fixed. Unobserved RAM may be populated with
arbitrary bytes. Nonempty prior write logs and aliases are admissible
exactly when they leave the already mapped bytes unchanged.
-/
namespace TasmotaOff
open RV2Lean Machine.RiscV Tasmota

structure Extends (b c : C3.Board) : Prop where
  cpu : b.cpu = c.cpu
  io : b.io = c.io
  maps : ∀ p n w, C3.mapped b p n w = true → C3.mapped c p n w = true
  bytes : ∀ p v, C3.byteAt b p = some v → C3.byteAt c p = some v

variable {b c k : C3.Board}

theorem extend (b : C3.Board) (extra : List DataSegment) :
    Extends b {b with regions := b.regions ++ extra} := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro p n w h
    simp only [C3.mapped, Bool.and_eq_true, List.any_append] at h ⊢
    exact ⟨h.1, by rw [h.2, Bool.true_or]⟩
  · intro p v h
    simp only [C3.byteAt, mappedByte, List.findSome?_append] at h ⊢
    cases hw : b.writes.lookup p with
    | some x => rw [hw] at h; exact h
    | none =>
      rw [hw] at h
      change (List.findSome? _ b.regions) = some v at h
      rw [h]
      rfl

theorem Extends.update (r : Extends b c) (s : State) :
    Extends {b with cpu := s} {c with cpu := s} :=
  ⟨rfl,r.io,r.maps,r.bytes⟩

theorem Extends.put (r : Extends b c) (writes : List (Nat × Byte)) :
    Extends {b with writes := writes ++ b.writes} {c with writes := writes ++ c.writes} := by
  refine ⟨r.cpu,r.io,r.maps,?_⟩
  intro p v h
  simp only [C3.byteAt,List.lookup_append] at h ⊢
  cases hw : writes.lookup p with
  | none => rw [hw] at h; exact r.bytes p v h
  | some _ => rw [hw] at h; exact h

private theorem mapM_success {α β : Type} {f g : α → Option β}
    (h : ∀ a v, f a = some v → g a = some v) (xs : List α)
    (vs : List β) (he : xs.mapM f = some vs) : xs.mapM g = some vs := by
  induction xs generalizing vs with
  | nil => exact he
  | cons a as ih =>
    rw [List.mapM_cons] at he ⊢
    cases ha : f a with
    | none => rw [ha] at he; contradiction
    | some v =>
      rw [ha] at he
      rw [h _ _ ha]
      cases hv : as.mapM f with
      | none => rw [hv] at he; contradiction
      | some rest =>
        rw [hv] at he
        rw [ih _ hv]
        exact he

theorem Extends.load (r : Extends b c) {p n v : Nat}
    (h : C3.load b p n = some v) : C3.load c p n = some v := by
  simp only [C3.load, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨_,g,xs,hx,out⟩ := h
  refine ⟨(), ?_, xs, ?_, out⟩
  · have mb : C3.mapped b p n false = true := by
      cases e : C3.mapped b p n false with
      | false => simp [e,guard] at g
      | true => rfl
    simp [r.maps _ _ _ mb,guard]
  · refine mapM_success ?_ _ _ hx
    intro i x hi
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hi
    rw [r.bytes _ _ hy]
    rfl

theorem Extends.store (r : Extends b c) {p n v}
    (h : C3.store b p n v = some k) :
    ∃ u, C3.store c p n v = some u ∧ Extends k u := by
  unfold C3.store at h ⊢
  split <;> rename_i test
  · rw [ite_eq_left test] at h
    cases Option.some.inj h
    exact ⟨_, rfl, r.cpu, by simp [r.io], r.maps, r.bytes⟩
  · rw [ite_eq_right test] at h
    cases e : C3.mapped b p n true with
    | false => rw [e] at h; contradiction
    | true =>
      rw [e] at h
      cases Option.some.inj h
      rw [r.maps _ _ _ e]
      exact ⟨_,rfl,r.put _⟩


private theorem Extends.readMem (r : Extends b c) {w d a x n z}
    (h : C3.readMem b w d a x n z = some k) :
    ∃ u, C3.readMem c w d a x n z = some u ∧ Extends k u := by
  simp only [C3.readMem, Option.bind_eq_bind, Option.bind_eq_some_iff, ← r.cpu] at h ⊢
  obtain ⟨v,hv,h⟩ := h
  cases Option.some.inj h
  exact ⟨_, ⟨v,r.load hv,rfl⟩, r.update _⟩

private theorem Extends.writeMem (r : Extends b c) {w a d x n}
    (h : C3.writeMem b w a d x n = some k) :
    ∃ u, C3.writeMem c w a d x n = some u ∧ Extends k u := by
  simp only [C3.writeMem, Option.bind_eq_bind, Option.bind_eq_some_iff, ← r.cpu] at h ⊢
  obtain ⟨v,hv,h⟩ := h
  cases Option.some.inj h
  obtain ⟨u,hu,ru⟩ := r.store hv
  refine ⟨_,⟨u,hu,rfl⟩,?_⟩
  rw [← ru.cpu]
  exact ru.update _

private theorem Extends.regs (r : Extends b c) {w i}
    (h : (C.execute w i b.cpu).map (fun s => {b with cpu := s}) = some k) :
    ∃ u, (C.execute w i c.cpu).map (fun s => {c with cpu := s}) = some u ∧ Extends k u := by
  obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [← r.cpu,hs]
  exact ⟨_,rfl,r.update _⟩

theorem Extends.execute (r : Extends b c) {w i}
    (h : C3.execute b w i = some k) :
    ∃ u, C3.execute c w i = some u ∧ Extends k u := by
  cases i <;> simp only [C3.execute] at h ⊢ <;> first | exact r.readMem h | exact r.writeMem h | exact r.regs h

theorem Extends.instruction (r : Extends b c) {image}
    (h : C3.step image b .run = some k) :
    ∃ u, C3.step image c .run = some u ∧ Extends k u := by
  simp only [C3.step, Option.bind_eq_bind, Option.bind_eq_some_iff, ← r.cpu] at h ⊢
  obtain ⟨_,a,_,d,⟨w,i⟩,f,h⟩ := h
  obtain ⟨u,hu,ru⟩ := r.execute h
  exact ⟨u,⟨_,a,_,d,(w,i),f,hu⟩,ru⟩

theorem Extends.wordRead (r : Extends b c) {w d a imm}
    (h : wordRead b w d a imm = some k) :
    ∃ u, wordRead c w d a imm = some u ∧ Extends k u := by
  simp only [TasmotaOff.wordRead, Option.bind_eq_bind, Option.bind_eq_some_iff, ← r.cpu] at h ⊢
  obtain ⟨_,g,_,x,_,y,_,z,_,t,h⟩ := h
  cases Option.some.inj h
  exact ⟨_,⟨_,g,_,r.load x,_,r.load y,_,r.load z,_,r.load t,rfl⟩,r.update _⟩

theorem Extends.machine (r : Extends b c) {image}
    (h : machine image b = some k) :
    ∃ u, machine image c = some u ∧ Extends k u := by
  simp only [TasmotaOff.machine, ← r.cpu] at h ⊢
  split <;> rename_i test
  · rw [ite_eq_left test] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨_,g,⟨w,i⟩,f,h⟩ := h
    cases i <;> try contradiction
    obtain ⟨u,hu,ru⟩ := r.wordRead h
    exact ⟨u,⟨_,g,_,f,hu⟩,ru⟩
  · rw [ite_eq_right test] at h
    exact r.instruction h


theorem Extends.applyOps (r : Extends b c) {ops}
    (h : applyOps b ops = some k) :
    ∃ u, applyOps c ops = some u ∧ Extends k u := by
  induction ops generalizing b c with
  | nil =>
    cases Option.some.inj h
    exact ⟨c,rfl,r⟩
  | cons op ops ih =>
    cases op with
    | expect p v =>
      rw [applyOps] at h ⊢
      by_cases hv : C3.load b p 1 = some v
      · rw [hv] at h
        rw [r.load hv]
        simp [guard] at h ⊢
        exact ih r h
      · have no : (C3.load b p 1 == some v) = false := by simp [hv]
        rw [no] at h
        contradiction
    | put p v =>
      simp only [TasmotaOff.applyOps,Option.bind_eq_bind,Option.bind_eq_some_iff] at h ⊢
      obtain ⟨tmp,hs,hr⟩ := h
      obtain ⟨other,hc,ro⟩ := r.store hs
      obtain ⟨u,hu,ru⟩ := ih ro hr
      exact ⟨_,⟨other,hc,hu⟩,ru⟩

structure Includes (a b : Log) : Prop where
  state : Extends a.board b.board
  gpio : a.gpio = b.gpio
  calls : a.calls = b.calls
  route : a.route = b.route

theorem Includes.step {a b out : Log} (r : Includes a b)
    (h : TasmotaOff.step a = some out) :
    ∃ u, TasmotaOff.step b = some u ∧ Includes out u := by
  simp only [TasmotaOff.step, ← r.state.cpu] at h ⊢
  cases hs : service a.board.cpu with
  | none =>
    rw [hs] at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h ⊢
    obtain ⟨image,himage,k,hk,h⟩ := h
    cases Option.some.inj h
    obtain ⟨u,hu,ru⟩ := r.state.machine hk
    exact ⟨_, ⟨image,himage,u,hu,rfl⟩,ru,r.gpio,r.calls,by simp [observe,r.route,r.state.cpu]⟩
  | some reply =>
    rw [hs] at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h ⊢
    obtain ⟨k,hk,h⟩ := h
    cases Option.some.inj h
    obtain ⟨u,hu,ru⟩ := r.state.applyOps hk
    refine ⟨_,⟨u,hu,rfl⟩,?_,by simp [r.gpio],by simp [r.calls],r.route⟩
    simp only [returned,← ru.cpu]
    exact ru.update _

theorem Includes.run {a b out : Log} {fuel} (r : Includes a b)
    (h : TasmotaOff.run fuel a = some out) :
    ∃ u, TasmotaOff.run fuel b = some u ∧ Includes out u := by
  induction fuel generalizing a b with
  | zero => contradiction
  | succ n ih =>
    rw [TasmotaOff.run] at h ⊢
    rw [← r.state.cpu]
    split <;> rename_i test
    · rw [ite_eq_left test] at h
      cases Option.some.inj h
      exact ⟨_,rfl,r⟩
    · rw [ite_eq_right test] at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨k,hk,hr⟩ := h
      obtain ⟨c,hc,rc⟩ := r.step hk
      obtain ⟨u,hu,ru⟩ := ih rc hr
      exact ⟨u,⟨c,hc,hu⟩,ru⟩

end TasmotaOff
