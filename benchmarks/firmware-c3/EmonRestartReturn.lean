import EmonRestartCall
import EmonRestartScan

/-!
The complete parsed-count handoff. Start after either MSG prefix has
matched, with an arbitrary suffix in memory. Include the real call, number
body, success flag, register reloads and nonincreasing-counter branch.
-/
namespace EmonRestartReturn
open RV2Lean Machine.RiscV EmonWindows EmonRestartCPU EmonRestartDigits
open EmonRestartCall EmonRestartScan EmonRestartLedger
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

structure AtRequest (m : Layout) (b : C3.Board) (count : Nat) : Prop where
  point : Point b 0x42010fa0
  sp : read b.cpu 2 = m.sp
  obj : read b.cpu 8 = m.obj
  arg : read b.cpu 10 = m.obj
  counter : read b.cpu 9 = count
  link : read b.cpu 1 = 0x4201105c

structure Compared (m : Layout) (b : C3.Board) (a old : Nat) : Prop where
  point : Point b 0x42011052
  sp : read b.cpu 2 = m.sp
  obj : read b.cpu 8 = m.obj
  counter : read b.cpu 9 = a
  previous : read b.cpu 15 = old

theorem reloadCount {m b k a old} (h : Test m b k a) (pc : b.cpu.pc = 0x42010a14)
    (nonempty : 0 < k) (previous : C3.load b (m.obj+28) 4 = some old)
    (bound : old < modulus) (fits : a < modulus) :
    ∃ c, Path b c ∧ Frame m b c ∧ Compared m c a old := by
  let t := reg b 10 1 0x42010a18
  let x := atPC t 0x4201104c
  let y := atPC x 0x4201104e
  let z := get y 9 a (m.sp+12) 4 0x42011050
  let u := get z 15 old (m.obj+28) 4 0x42011052
  have object := m.object
  have snez : Path b t := by
    apply go ⟨pc,h.ready⟩ .decimal 4 (.sltu 10 0 16) (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.data,Machine.RiscV.exec,show read b.cpu 0 = 0 from rfl,
      h.len,ite_eq_left nonempty,ite_true,Option.map_some,t,reg,Machine.RiscV.next,write,
      show (10:Reg) ≠ 0 by decide,ite_false,pc]
    rfl
  have link : read t.cpu 1 = 0x4201104c := h.link
  have ret : Path t x := by
    apply go (b:=t) (pc:=0x42010a18) ⟨rfl,h.ready⟩ .decimal 2 (.jalr 0 1 0)
      (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.jumpTo,addrZero link (by decide),
      show (0x4201104c:Nat) &&& 0xfffffffe = 0x4201104c by decide +kernel,
      show (0x4201104c:Nat) % 2 = 0 by decide,ite_true,Option.map_some]
    rfl
  have ok : Path x y := go (b:=x) (pc:=0x4201104c) ⟨rfl,h.ready⟩ .caller 2 (.beq 10 0 26)
    (by decide +kernel) (by decide +kernel) rfl
  have sy : read y.cpu 2 = m.sp := h.sp
  have load : Path y z := go (b:=y) (pc:=0x4201104e) ⟨rfl,h.ready⟩ .caller 2 (.lw 9 2 12)
    (by decide +kernel) (by decide +kernel)
    (loadFour (stackAddr sy m.stack (by decide : 12 ≤ 32)) h.stack rfl)
  have oz : read z.cpu 8 = m.obj := h.obj
  have ad : addr z.cpu 8 28 = m.obj+28 := by
    rw [addr,oz]; exact addiSmall (by omega) (by omega) (by omega)
  have other : Path z u := go (b:=z) (pc:=0x42011050) ⟨rfl,h.ready⟩ .caller 2 (.lw 15 8 28)
    (by decide +kernel) (by decide +kernel) (loadFour ad previous rfl)
  have ro : read u.cpu 15 = old := getRead (by decide) bound
  have rn : read z.cpu 9 = a := getRead (by decide) fits
  exact ⟨u,.seq snez (.seq ret (.seq ok (.seq load other))),
    ⟨rfl,fun _ _ _ => rfl⟩,⟨⟨rfl,h.ready⟩,h.sp,h.obj,rn,ro⟩⟩

theorem returnCount {m b k a old} (h : Test m b k a) (pc : b.cpu.pc = 0x42010a14)
    (nonempty : 0 < k) (previous : C3.load b (m.obj+28) 4 = some old)
    (bound : old < modulus) (restart : a ≤ old) :
    ∃ c, Path b c ∧ Frame m b c ∧ AtRequest m c a := by
  obtain ⟨u,path,frame,cmp⟩ := reloadCount h pc nonempty previous bound (Nat.lt_of_le_of_lt restart bound)
  have object := m.object
  let w := atPC u 0x42011056
  let r := reg w 10 m.obj 0x42011058
  let c := reg r 1 0x4201105c 0x42010fa0
  have dec := EmonBinary.restartDecision u old a cmp.point.site cmp.point.ready cmp.previous cmp.counter
  rw [ite_eq_left restart] at dec
  have branchTaken : Path u w := .one .check dec
  have ow : read w.cpu 8 = m.obj := cmp.obj
  have arg : Path w r := go (b:=w) (pc:=0x42011056) ⟨rfl,cmp.point.ready⟩ .check 2 (.add 10 0 8)
    (by decide +kernel) (by decide +kernel) (mv (b:=w) cmp.point.clean ow rfl)
  have call : Path r c := go (b:=r) (pc:=0x42011058) ⟨rfl,cmp.point.ready⟩ .check 4 (.jal 1 (-184))
    (by decide +kernel) (by decide +kernel) (by
      simp only [C3.execute,C.execute,C.jumpTo,show r.cpu.pc = 0x42011058 from rfl,
        show unsigned (Int.ofNat 0x42011058 + (-184)) = 0x42010fa0 by decide +kernel,
        show (0x42010fa0:Nat) % 2 = 0 by decide,ite_true,Option.map_some]
      rfl)
  have oa : read r.cpu 10 = m.obj := regRead (by decide) (by change m.obj < 4294967296; omega)
  exact ⟨c,.seq path (.seq branchTaken (.seq arg call)),⟨frame.regions,frame.outside⟩,
    ⟨⟨rfl,cmp.point.ready⟩,cmp.sp,cmp.obj,oa,cmp.counter,rfl⟩⟩

/-- Entire post-prefix binary parse and branch, for arbitrary suffix
lengths, leading zeros, nondigit terminators, embedded delimiters and
counter values. Both text and JSON callers share this continuation. -/
theorem compiledRestart {m b old} (bs : List Nat) (h : Entry m b)
    (input : Bytes b m.src bs) (extent : m.src+bs.length = m.limit)
    (previous : C3.load b (m.obj+28) 4 = some old)
    (bound : old < modulus) (positive : 0 < decimal (digits bs))
    (restart : decimal (digits bs) ≤ old) :
    ∃ c, Path b c ∧ Frame m b c ∧ AtRequest m c (decimal (digits bs)) := by
  have space : m.src ≤ m.limit := by omega
  obtain ⟨t,p,f,ht⟩ := setup h space
  obtain ⟨x,q,g,hx⟩ := beginLoop ht space
  have seen := sameBytes (f.trans g) (Nat.le_refl _) (Nat.le_of_eq extent) input
  obtain ⟨y,v,j,pc,hy⟩ := scan bs hx seen extent (by decide) (by decide)
  have all := (f.trans g).trans j
  have sep := m.apart
  have oldLoad := (all.outside (m.obj+28) 4 (by omega)).trans previous
  have nonempty : 0 < 0+(takeDigits (9-0) bs).length := by
    change 0 < 0+(digits bs).length
    cases hds : digits bs with
    | nil => simp [decimal,hds] at positive
    | cons x xs => simp
  obtain ⟨z,w,l,hz⟩ := returnCount hy pc nonempty oldLoad bound restart
  exact ⟨z,.seq p (.seq q (.seq v w)),all.trans l,hz⟩

#print axioms compiledRestart
end EmonRestartReturn
