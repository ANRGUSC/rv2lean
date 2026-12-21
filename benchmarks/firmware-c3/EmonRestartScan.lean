import EmonRestartLoop
namespace EmonRestartScan
open RV2Lean Machine.RiscV EmonWindows EmonRestartCPU EmonRestartDigits EmonRestartLoop
set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

def Bytes (b : C3.Board) (p : Nat) : List Nat → Prop
  | [] => True
  | x::xs => x < 256 ∧ C3.load b p 1 = some x ∧ Bytes b (p+1) xs

def takeDigits (n : Nat) (bs : List Nat) :=
  ((bs.takeWhile (fun x => 48 ≤ x && x ≤ 57)).take n).map (·-48)

def value (a n : Nat) (bs : List Nat) :=
  (takeDigits n bs).foldl (fun acc d => 10*acc + d) a

theorem sameBytes {m b c p xs} (f : Frame m b c) (lo : m.src ≤ p)
    (hi : p+xs.length ≤ m.limit) (seen : Bytes b p xs) : Bytes c p xs := by
  induction xs generalizing p with
  | nil => exact trivial
  | cons x xs ih =>
    obtain ⟨hx,r,t⟩ := seen
    rw [List.length_cons] at hi
    have sep := m.unmixed
    exact ⟨hx, (f.outside p 1 (by omega)).trans r, ih (p:=p+1) (by omega) (by omega) t⟩

/-- The measured board, cursor and remaining line determine every step.
No parse or branch verdict is a premise. -/
theorem scan {m b k a} (xs : List Nat) (loop : Loop m b k a)
    (seen : Bytes b (m.src+k) xs) (size : m.src+k+xs.length = m.limit)
    (width : k ≤ 9) (bounded : a < 10^k) :
    ∃ c, Path b c ∧ Frame m b c ∧ c.cpu.pc = 0x42010a14 ∧
      Test m c (k + (takeDigits (9-k) xs).length) (value a (9-k) xs) := by
  induction xs generalizing b k a with
  | nil =>
    have small := Nat.pow_le_pow_right (by decide : 0 < 10) width
    obtain ⟨c,p,f,t,hpc⟩ := check loop (by change a < 4294967296; change 10^k ≤ 1000000000 at small; omega) width
    obtain ⟨e,q,g,u,he⟩ := move t hpc width
    simp only [List.length_nil] at size
    rw [ite_eq_right (by omega)] at he
    exact ⟨_,.seq p q,f.trans g,he,by simpa [value,takeDigits] using u⟩
  | cons x xs ih =>
    have small := Nat.pow_le_pow_right (by decide : 0 < 10) width
    obtain ⟨c,p,f,t,hpc⟩ := check loop (by change a < 4294967296; change 10^k ≤ 1000000000 at small; omega) width
    obtain ⟨e,q,g,u,he⟩ := move t hpc width
    rw [List.length_cons] at size
    by_cases hk : k < 9
    · have room : m.src+k < m.limit := by omega
      rw [ite_eq_left ⟨room,hk⟩] at he
      obtain ⟨hx,head,tail⟩ := seen
      have sep := m.unmixed
      have mem := ((f.trans g).outside (m.src+k) 1 (by omega)).trans head
      obtain ⟨r,w,fr,tr,hr⟩ := inspect u he room hx mem
      by_cases dig : 48 ≤ x ∧ x ≤ 57
      · rw [ite_eq_left dig] at hr
        have aa : a < 100000000 := Nat.lt_of_lt_of_le bounded
          (Nat.pow_le_pow_right (by decide : 0 < 10) (show k ≤ 8 by omega))
        obtain ⟨z,pz,fz,lz⟩ := nextDigit tr hr room dig aa
          ((fr.outside (m.src+k) 1 (by omega)).trans mem)
        have allFrames := ((f.trans g).trans fr).trans fz
        have rest : Bytes z (m.src+(k+1)) xs := by
          rw [← Nat.add_assoc]
          exact sameBytes allFrames (by omega) (by omega) tail
        obtain ⟨d,pd,fd,hpcd,td⟩ := ih lz rest (by omega) (by omega)
          (by rw [Nat.pow_succ]; omega)
        have take : takeDigits (9-k) (x::xs) = (x-48)::takeDigits (9-(k+1)) xs := by
          rw [show 9-k = (9-(k+1))+1 by omega]
          simp [takeDigits,dig.1,dig.2]
        refine ⟨d,.seq p (.seq q (.seq w (.seq pz pd))),allFrames.trans fd,hpcd,?_⟩
        simp only [value,take,List.foldl_cons,List.length_cons]
        rw [show k + ((takeDigits (9-(k+1)) xs).length+1) =
          k+1 + (takeDigits (9-(k+1)) xs).length by omega]
        exact td
      · rw [ite_eq_right dig] at hr
        have take : takeDigits (9-k) (x::xs) = [] := by
          simp [takeDigits,dig]
        exact ⟨r,.seq p (.seq q w),(f.trans g).trans fr,hr,by simpa [value,take] using tr⟩
    · rw [ite_eq_right (by omega)] at he
      have take : takeDigits (9-k) (x::xs) = [] := by
        simp [takeDigits,show 9-k = 0 by omega]
      exact ⟨e,.seq p q,f.trans g,he,by simpa [value,take] using u⟩

end EmonRestartScan
