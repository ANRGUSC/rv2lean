import EmonRestartReading
import EmonTimerCore

/-! The number reader's temporary slots cannot change the UART or timer
preconditions. The three closed boards exercise those same hypotheses. -/
namespace EmonTimer
open RV2Lean EmonRestartDigits EmonRestartReading EmonRestartReading.Examples

theorem Memory.afterParse {b c : C3.Board} {p u : Nat} {m : Layout}
    (mem : Memory b p m.obj u) (space : Space p m.obj u) (stack : m.sp = p+64)
    (f : Frame m b c) : Memory c p m.obj u := by
  obtain ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8⟩ := space
  have same (a n : Nat) : C3.mapped c a n true = C3.mapped b a n true := by
    simp only [C3.mapped, f.regions]
  refine ⟨?_,?_,?_,?_,?_,?_,fun i h k => (same _ _).trans (mem.word i h k),
    (same _ _).trans mem.byte,(same _ _).trans mem.lock,(same _ _).trans mem.retry,
    (same _ _).trans mem.previous⟩
  · exact (f.outside _ _ (by omega)).trans mem.unpaused
  · exact (f.outside _ _ (by omega)).trans mem.device
  · exact (f.outside _ _ (by omega)).trans mem.vptr
  · exact (f.outside _ _ (by omega)).trans mem.method
  · exact (f.outside _ _ (by omega)).trans mem.version
  · exact (f.outside _ _ (by omega)).trans mem.nul

namespace Checked
open EmonBinary

def bottom := sp-64

theorem space : Space bottom obj uart := by
  constructor <;> decide +kernel

def canStore (b : C3.Board) : Bool :=
  (List.range 61).all (fun i => i%4 != 0 || C3.mapped b (bottom+i) 4 true)

private theorem writeable {b : C3.Board} (h : canStore b = true) :
    ∀ i, i ≤ 60 → i%4 = 0 → C3.mapped b (bottom+i) 4 true = true := by
  intro i hi aligned
  have test := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
  simpa [aligned] using test

theorem shortMemory : Memory shortInput bottom obj uart := by
  refine ⟨?_,?_,?_,?_,?_,?_,writeable ?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem fallbackMemory : Memory fallbackInput bottom obj uart := by
  refine ⟨?_,?_,?_,?_,?_,?_,writeable ?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem jsonMemory : Memory jsonInput bottom obj uart := by
  refine ⟨?_,?_,?_,?_,?_,?_,writeable ?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Checked

#print axioms Memory.afterParse
#print axioms Checked.jsonMemory
end EmonTimer
