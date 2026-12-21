import TasmotaOffCommand
namespace TasmotaOff
open RV2Lean Machine.RiscV Tasmota

/-! Checkpoint equalities include all 32 raw registers, the complete
memory and write history, CPU events, region permissions, and call log.
The executable interpreter only proposes intermediate states. -/
private theorem regsEq {f g : Reg → Nat} (h : List.ofFn f = List.ofFn g) : f = g := by
  funext i
  have hi : i.val < (List.ofFn f).length := by simp
  have hj : i.val < (List.ofFn g).length := by simp
  have e : (List.ofFn f)[i.val] = (List.ofFn g)[i.val] := by simp only [h]
  exact (List.getElem_ofFn hi).symm.trans (e.trans (List.getElem_ofFn hj))

def freezeCPU (s : State) :=
  (s.pc, List.ofFn s.regs, s.memory, s.events, s.halted, s.trap)

private theorem cpuEq {s t : State} (h : freezeCPU s = freezeCPU t) : s = t := by
  cases s; cases t
  simp only [freezeCPU, Prod.mk.injEq] at h
  obtain ⟨rfl, regs, rfl, rfl, rfl, rfl⟩ := h
  rw [regsEq regs]

deriving instance DecidableEq for DataSegment

def freeze (t : Log) :=
  let b := t.board
  (freezeCPU b.cpu, b.regions, b.writes, b.io, b.saved.map freezeCPU, t.gpio, t.calls, t.route)

private theorem logEq {a b : Log} (h : freeze a = freeze b) : a = b := by
  rcases a with ⟨⟨⟨_,_,_,_,s⟩,_,_⟩,_⟩
  rcases b with ⟨⟨⟨_,_,_,_,t⟩,_,_⟩,_⟩
  simp only [freeze, Prod.mk.injEq] at h
  obtain ⟨cpu, rfl, rfl, rfl, saved, rfl, rfl, rfl⟩ := h
  rw [cpuEq cpu]
  cases s <;> cases t <;> simp at saved ⊢
  exact cpuEq saved

theorem certified {o : Option Log} {b : Log}
    (h : o.map freeze = some (freeze b)) : o = some b := by
  obtain ⟨a,ha,e⟩ := Option.map_eq_some_iff.mp h
  exact ha.trans (congrArg some (logEq e))

def advance : Nat → Log → Option Log
  | 0, t => some t
  | n+1, t => do
    guard (t.board.cpu.pc != 0)
    let next ← step t
    advance n next

theorem compose {n m t u v} (h : advance n t = some u) (j : advance m u = some v) :
    advance (n+m) t = some v := by
  induction n generalizing t with
  | zero =>
    cases Option.some.inj h; rw [Nat.zero_add]; exact j
  | succ n ih =>
    rw [Nat.succ_add, advance]
    rw [advance] at h
    cases hp : t.board.cpu.pc == 0 with
    | true =>
      have hz : t.board.cpu.pc = 0 := eq_of_beq hp
      rw [hz] at h; contradiction
    | false =>
      have nz : (t.board.cpu.pc != 0) = true := by simp [bne,hp]
      cases hs : step t with
      | none => rw [nz] at h; simp [guard,hs] at h
      | some x =>
        rw [nz] at h ⊢
        simp [guard,hs] at h ⊢
        exact ih h

def snapshot (prev : Log) (pc : Nat) (regs : List Nat) (writes : List (Nat × Byte))
    (events : List Event) (route : List (Nat × Nat × Nat × Nat))
    (calls : List Nat) (gpio : List (Nat × Nat)) : Log :=
  {board := {cpu := {pc, regs := fun r => regs[r.val]?.getD 0, memory := [],
                     events := prev.board.cpu.events ++ events}
             regions := prev.board.regions, writes := writes ++ prev.board.writes}
   gpio, route, calls}
end TasmotaOff
