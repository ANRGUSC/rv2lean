import GatewayDeque
import GatewayEdgeCommit

/-!
Construct each stable-map FIFO transition from a compiled cursor update.
Call returns, available map entries and the choice of arm remain inputs.
-/
namespace GatewayDeque
open RV2Lean Machine.RiscV GatewayQueueLocal GatewayPopCommit GatewayEdge GatewayEdgeCommit

theorem pushInternal {blocks b i} (hi : At blocks b (q+24) i)
    (arm : i.index < 20) (site : b.cpu.pc = 0x4205555c) (live : GatewayFIFO.ready b)
    (base : addr b.cpu 8 24 = q+24) (w : C3.mapped b (q+24) 4 true = true)
    (room : i.slot blocks + 24 < modulus) :
    ∃ out, C3.run pushPostCopy b [.run,.run,.run] = some out ∧
      Effect blocks b out (.push i) := by
  obtain ⟨out,run,_,cur,_,regions,_,_,writes⟩ :=
    postCopyCommitLoads b site live base _ hi.cur w (by omega)
  rw [incValue_eq _ (by omega), mask, Nat.mod_eq_of_lt room] at cur
  refine ⟨out, run, .enqueue hi (.internal arm cur ?_) ?_⟩
  · intro a h _ _
    exact loadAway regions writes a 4 (.inr h)
  · intro a _ h _
    exact loadAway regions writes a 4 (.inl h)

theorem popInternal {blocks b i j} (lo : At blocks b (q+8) i) (hi : At blocks b (q+24) j)
    (ne : i ≠ j) (arm : i.index < 20) (site : b.cpu.pc = 0x42051e6c)
    (live : GatewayFIFO.ready b) (base : addr b.cpu 8 8 = q+8)
    (w : C3.mapped b (q+8) 4 true = true) (room : i.slot blocks + 24 < modulus)
    (ra : Nat) (saved : C3.load b (addr b.cpu 2 12) 4 = some ra) :
    ∃ out, C3.run GatewayQueueLocal.pop b [.run,.run,.run,.run] = some out ∧
      Effect blocks b out (.pop i) := by
  obtain ⟨out,run,_,cur,_,regions,_,_,writes⟩ :=
    postDisposeCommit b site live base _ lo.cur w (by omega) ra saved
  rw [incValue_eq _ (by omega), mask, Nat.mod_eq_of_lt room] at cur
  refine ⟨out, run, .dequeue lo hi ne (.internal arm cur ?_) ?_⟩
  · intro a h _ _
    exact loadAway regions writes a 4 (.inr h)
  · intro a h _ _
    exact loadAway regions writes a 4 (.inr (by omega))

theorem pushEdge {blocks b i} (hi : At blocks b (q+24) i)
    (arm : i.index = 20) (site : b.cpu.pc = 0x4205278a) (live : GatewayFIFO.ready b)
    (base : read b.cpu 8 = q) (link : C3.load b (i.link+4) 4 = some (blocks (i.link+4)))
    (w : Mutable b (q+24)) (mapRoom : i.link+4 < modulus)
    (room : blocks (i.link+4)+504 < modulus) (ra s1 s2 : Nat)
    (saved : C3.load b (addr b.cpu 2 28) 4 = some ra)
    (one : C3.load b (addr b.cpu 2 20) 4 = some s1)
    (two : C3.load b (addr b.cpu 2 16) 4 = some s2)
    (splitStack : addr b.cpu 2 16 + 4 ≤ q+24 ∨ q+40 ≤ addr b.cpu 2 16) :
    ∃ out, C3.run pushAux b (List.replicate 11 .run) = some out ∧
      Effect blocks b out (.push i) := by
  obtain ⟨out,run,_,⟨cur,first,last,node⟩,keep⟩ :=
    postConstructor b _ _ ra s1 s2 site live base hi.node link w mapRoom room saved one two splitStack
  refine ⟨out, run, .enqueue hi (.boundary arm cur first last node) ?_⟩
  intro a _ h _
  exact keep a 4 (.inl h)

theorem popEdge {blocks b i j} (lo : At blocks b (q+8) i) (hi : At blocks b (q+24) j)
    (ne : i ≠ j) (arm : i.index = 20) (site : b.cpu.pc = 0x42051e88)
    (live : GatewayFIFO.ready b) (base : read b.cpu 8 = q)
    (link : C3.load b (i.link+4) 4 = some (blocks (i.link+4)))
    (w : Mutable b (q+8)) (mapRoom : i.link+4 < modulus)
    (room : blocks (i.link+4)+504 < modulus)
    (ra : Nat) (saved : C3.load b (addr b.cpu 2 12) 4 = some ra)
    (splitStack : addr b.cpu 2 12 + 4 ≤ q+8 ∨ q+24 ≤ addr b.cpu 2 12) :
    ∃ out, C3.run popFull b (List.replicate 10 .run) = some out ∧
      Effect blocks b out (.pop i) := by
  obtain ⟨out,run,_,⟨cur,first,last,node⟩,keep⟩ :=
    postDelete b _ _ ra site live base lo.node link w mapRoom room saved splitStack
  refine ⟨out, run, .dequeue lo hi ne (.boundary arm cur first last node) ?_⟩
  intro a h _ _
  exact keep a 4 (.inr h)

end GatewayDeque
