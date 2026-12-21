import GatewayQueueLocal

/-!
Machine-level cursor effects at the two same-block deque commit sites.
The runs start at the return from the string constructor or destructor.
They require the saved return address to be readable where the pop reloads it.
Neither the callees' behavior nor entry to this branch is assumed to follow
from a successful cursor update.
-/
namespace GatewayPopCommit
open Machine.RiscV RV2Lean GatewayQueueLocal
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private theorem mapM_congr {f g : Nat → Option Nat} {l : List Nat}
    (h : ∀ i ∈ l, f i = g i) : l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    rw [List.mapM_cons, List.mapM_cons, h i (by simp), ih (by
      intro j hj
      exact h j (List.mem_cons_of_mem _ hj))]

/-- Each cursor commit preserves *all* disjoint board reads, including
multi-byte reads spanning any subset of a live string or its metadata. -/
theorem loadAway {b out : C3.Board} {p value : Nat} (regions : out.regions = b.regions)
    (writes : out.writes = ((List.range 4).map fun i => (p+i, C3.tx (value / 256^i))) ++ b.writes)
    (a n : Nat) (away : a+n ≤ p ∨ p+4 ≤ a) :
    C3.load out a n = C3.load b a n := by
  have bytes :
      (List.range n).mapM (fun i => (C3.byteAt out (a+i)).map (fun x => x.val * 256^i)) =
      (List.range n).mapM (fun i => (C3.byteAt b (a+i)).map (fun x => x.val * 256^i)) := by
    apply mapM_congr
    intro i hi
    have disjoint :
        ((List.range 4).map fun j => (p+j, C3.tx (value / 256^j))).lookup (a+i) = none := by
      apply List.lookup_eq_none_iff.mpr
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      simp only [List.mem_range] at hi hj
      simp only [bne_iff_ne]
      omega
    simp only [C3.byteAt, writes, List.lookup_append, disjoint, Option.none_or, regions]
  simp only [C3.load, C3.mapped, regions, bytes]
  rfl

private theorem sum4 (a b c d : Nat) : [a,b,c,d].sum = a+(b+(c+d)) := by simp
private theorem reassemble (v : Nat) (hv : v < 4294967296) :
      [(C3.tx (v/256^0)).val * 256^0, (C3.tx (v/256^1)).val * 256^1,
        (C3.tx (v/256^2)).val * 256^2, (C3.tx (v/256^3)).val * 256^3].sum = v := by
  rw [sum4]
  change (v / 1) % 256 * 1 + ((v / 256) % 256 * 256 + ((v / 65536) % 256 * 65536 +
      (v / 16777216) % 256 * 16777216)) = v
  omega

private theorem loadWord {b out : C3.Board} {p value : Nat} (regions : out.regions = b.regions)
    (writes : out.writes = ((List.range 4).map fun i => (p+i, C3.tx (value / 256^i))) ++ b.writes)
    (writable : C3.mapped b p 4 true = true)
    (bounded : value < modulus) : C3.load out p 4 = some value := by
  have mapped : C3.mapped out p 4 false = true := by
    simp [C3.mapped, regions, List.any_eq_true] at writable ⊢
    obtain ⟨aligned, d, hd, hs, _⟩ := writable
    exact ⟨aligned, d, hd, hs⟩
  have h : List.range 4 = [0,1,2,3] := rfl
  have h1 : (p+1 == p) = false := by rw [beq_eq_false_iff_ne]; omega
  have h2 : (p+2 == p) = false := by rw [beq_eq_false_iff_ne]; omega
  have h3 : (p+3 == p) = false := by rw [beq_eq_false_iff_ne]; omega
  have bytes (i : Nat) (hi : i < 4) :
      C3.byteAt out (p+i) = some (C3.tx (value / 256^i)) := by
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi' with rfl | rfl | rfl | rfl <;>
      simp [C3.byteAt, writes, h, List.lookup_cons, h1, h2, h3]
  have b0 := bytes 0 (by decide)
  have b1 := bytes 1 (by decide)
  have b2 := bytes 2 (by decide)
  have b3 := bytes 3 (by decide)
  simp only [C3.load, mapped, guard, h, List.mapM_cons, List.mapM_nil, b0, b1, b2, b3,
    Option.map_some, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]
  simp only [Option.pure_def, Option.bind_some, Option.some.injEq]
  exact reassemble value bounded

private theorem boundedInc {v : Nat} (h : v < modulus) : incValue v < modulus := by
  rw [incValue_eq v h]
  exact Nat.mod_lt _ (by decide)

theorem postCopyCommitLoads (b : C3.Board) (atStart : b.cpu.pc = 0x4205555c)
    (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true)
    (base : addr b.cpu 8 24 = q + 24) (v : Nat)
    (readable : C3.load b (q+24) 4 = some v)
    (writable : C3.mapped b (q+24) 4 true = true) (bounded : v < modulus) :
    ∃ out, C3.run pushPostCopy b [.run,.run,.run] = some out ∧
      out.cpu.pc = 0x42055562 ∧ C3.load out (q+24) 4 = some (incValue v) ∧
      C3.load out (q+8) 4 = C3.load b (q+8) 4 ∧
      out.regions = b.regions ∧ out.io = b.io ∧ out.cpu.memory = b.cpu.memory ∧
      out.writes = ((List.range 4).map fun i => (q+24+i, C3.tx (incValue v / 256^i))) ++ b.writes := by
  obtain ⟨out, hr, hp, regions, hi, hm, writes⟩ :=
    postCopyCommitWithRegions b atStart ready base v readable writable bounded
  exact ⟨out, hr, hp, loadWord regions writes writable (boundedInc bounded),
    loadAway regions writes (q+8) 4 (by decide), regions, hi, hm, writes⟩

private theorem resolve (b : C3.Board) (pc : Nat) (w : Nat) (i : Instr)
    (same : b.cpu.pc = pc) (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true)
    (inRange : (pop.base ≤ pc && pc < modulus && pc % 2 == 0) = true)
    (decoded : C3.fetch pop.text (pc - pop.base) = some (w, i)) :
    C3.step pop b .run = C3.execute b w i := by
  exact C3Segments.step_from_fetch pop b w i ready
    ((congrArg (fun n => (pop.base ≤ n && n < modulus && n % 2 == 0)) same).trans inRange)
    ((congrArg (fun n => C3.fetch pop.text (n - pop.base)) same).trans decoded)


theorem postDisposeCommit (b : C3.Board) (atStart : b.cpu.pc = 0x42051e6c)
    (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true)
    (base : addr b.cpu 8 8 = q + 8) (v : Nat)
    (readable : C3.load b (q+8) 4 = some v)
    (writable : C3.mapped b (q+8) 4 true = true) (bounded : v < modulus)
    (ra : Nat) (saved : C3.load b (addr b.cpu 2 12) 4 = some ra) :
    ∃ out, C3.run pop b [.run,.run,.run,.run] = some out ∧
      out.cpu.pc = 0x42051e74 ∧ C3.load out (q+8) 4 = some (incValue v) ∧
      C3.load out (q+24) 4 = C3.load b (q+24) 4 ∧
      out.regions = b.regions ∧ out.io = b.io ∧ out.cpu.memory = b.cpu.memory ∧
      out.writes = ((List.range 4).map fun i => (q+8+i, C3.tx (incValue v / 256^i))) ++ b.writes := by
  let b3 : C3.Board := { b with cpu := {write b.cpu 15 v with
    pc := 0x42051e6e, events := b.cpu.events ++ [.load (q+8) 4]} }
  let b4 : C3.Board := { b3 with cpu := {write b3.cpu 15 (incValue v) with pc := 0x42051e70} }
  let b5 : C3.Board := { b4 with cpu := {write b4.cpu 1 ra with
    pc := 0x42051e72, events := b4.cpu.events ++ [.load (addr b.cpu 2 12) 4]} }
  let newWrites := ((List.range 4).map fun i => (q+8+i, C3.tx (incValue v / 256^i))) ++ b.writes
  let out : C3.Board := { b5 with writes := newWrites, cpu := {b5.cpu with
    pc := 0x42051e74, events := b5.cpu.events ++ [.store (q+8) 4 (incValue v)]} }
  have r3 : (!b3.cpu.halted && b3.cpu.trap.isNone) = true := ready
  have r4 : (!b4.cpu.halted && b4.cpu.trap.isNone) = true := ready
  have s3 : C3.step pop b .run = some b3 := by
    rw [resolve b 0x42051e6c 2 (.lw 15 8 8) atStart ready (by decide +kernel) (by decide +kernel)]
    simp only [C3.execute, C3.readMem, base, readable]
    have pe : mask (b.cpu.pc+2) = 0x42051e6e := by change mask (b.cpu.pc + 2) = _; rw [atStart]; decide +kernel
    change some ({b with cpu := {write b.cpu 15 v with pc := mask (b.cpu.pc+2), events := b.cpu.events ++ [.load (q+8) 4]}} : C3.Board) = some b3
    rw [pe]
  have s4 : C3.step pop b3 .run = some b4 := by
    rw [resolve b3 0x42051e6e 2 (.addi 15 15 24) rfl r3 (by decide +kernel) (by decide +kernel)]
    have hv : read b3.cpu 15 = v := by
      simp [b3, Machine.RiscV.read, write, mask, Nat.mod_eq_of_lt bounded]
    have clean : b3.cpu.trap = none := by
      cases hc : b3.cpu.trap with
      | none => rfl
      | some t => simp [hc] at r3
    simp only [C3.execute, C.execute, Machine.RiscV.exec, hv]
    change (C.data 2 b3.cpu (some (next (write b3.cpu 15 (incValue v))))).map _ = _
    have trap : (next (write b3.cpu 15 (incValue v))).trap = none := clean
    simp only [C.data, show (2 : Nat) ≠ 4 by decide, ite_false, Option.map_some, trap,
      Option.isSome_none, Bool.false_eq_true, ite_false]
    have pc4 : mask (b3.cpu.pc + 2) = 0x42051e70 := by
      change mask (0x42051e6e + 2) = _
      decide +kernel
    rw [pc4]
    have writtenClean : (write b3.cpu 15 (incValue v)).trap = none := clean
    simp only [b4, next, writtenClean]
  have s5 : C3.step pop b4 .run = some b5 := by
    rw [resolve b4 0x42051e70 2 (.lw 1 2 12) rfl r4 (by decide +kernel) (by decide +kernel)]
    have stackAddr : addr b4.cpu 2 12 = addr b.cpu 2 12 := by
      simp [b4, b3, addr, Machine.RiscV.read, write]
    have savedRA : C3.load b4 (addr b.cpu 2 12) 4 = some ra := saved
    simp only [C3.execute, C3.readMem, stackAddr, savedRA]
    rfl
  have r5 : (!b5.cpu.halted && b5.cpu.trap.isNone) = true := ready
  have a5 : addr b5.cpu 8 8 = q + 8 := by
    simpa [b5, b4, b3, addr, Machine.RiscV.read, write] using base
  have v5 : read b5.cpu 15 = incValue v := by
    simp [b5, b4, Machine.RiscV.read, write, incValue_eq v bounded, mask]
  have w5 : C3.mapped b5 (q + 8) 4 true = true := writable
  have s6 : C3.step pop b5 .run = some out := by
    rw [resolve b5 0x42051e72 2 (.sw 8 15 8) rfl r5 (by decide +kernel) (by decide +kernel)]
    simp only [C3.execute, C3.writeMem, a5, v5]
    have notMMIO : ((q + 8) == 0x60000000 && (4 : Nat) == 4) = false := by decide +kernel
    have stored : C3.store b5 (q + 8) 4 (incValue v) = some {b5 with writes := newWrites} := by
      simp only [C3.store, notMMIO, Bool.false_eq_true, ite_false, w5]
      rfl
    rw [stored]
    rfl
  have regions : out.regions = b.regions := rfl
  have writes : out.writes = ((List.range 4).map fun i =>
      (q+8+i, C3.tx (incValue v / 256^i))) ++ b.writes := rfl
  refine ⟨out, ?_, rfl, loadWord regions writes writable (boundedInc bounded),
    loadAway regions writes (q+24) 4 (by decide), regions, rfl, rfl, writes⟩
  simp [C3.run, List.foldlM, s3, s4, s5, s6]

#print axioms loadAway
#print axioms postCopyCommitLoads
#print axioms postDisposeCommit

end GatewayPopCommit
