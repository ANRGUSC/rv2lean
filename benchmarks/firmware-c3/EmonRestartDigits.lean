import EmonRestartCPU

/-!
Unsigned MSG numbers in the EM-D image. This proof follows the counter loop,
including both loads of each accepted character, the two stack writes, the
nine-digit cutoff, the nondigit branch and return via the saved link.
-/
namespace EmonRestartDigits
open RV2Lean Machine.RiscV EmonWindows EmonRestartCPU
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

structure Layout where
  sp : Nat
  obj : Nat
  src : Nat
  limit : Nat
  stack : sp + 32 < 0x60000000
  buffer : limit < 2147483648
  object : obj + 32 < 2147483648
  unmixed : limit ≤ sp+8 ∨ sp+16 ≤ src
  apart : obj+32 ≤ sp+8 ∨ sp+16 ≤ obj

structure Frame (m : Layout) (b c : C3.Board) : Prop where
  regions : c.regions = b.regions
  outside : ∀ p n, p+n ≤ m.sp+8 ∨ m.sp+16 ≤ p → C3.load c p n = C3.load b p n

theorem Frame.refl (m : Layout) (b : C3.Board) : Frame m b b := ⟨rfl,fun _ _ _ => rfl⟩

theorem Frame.trans {m b c d} (f : Frame m b c) (g : Frame m c d) : Frame m b d :=
  ⟨g.regions.trans f.regions, fun p n h => (g.outside p n h).trans (f.outside p n h)⟩

structure Base (m : Layout) (b : C3.Board) : Prop where
  ready : live b
  sp : read b.cpu 2 = m.sp
  obj : read b.cpu 8 = m.obj
  src : read b.cpu 17 = m.src
  limit : read b.cpu 11 = m.limit
  ptr : read b.cpu 10 = m.sp+8
  res : read b.cpu 12 = m.sp+12
  cap : read b.cpu 28 = 8
  maxDigit : read b.cpu 6 = 9
  ten : read b.cpu 29 = 10
  link : read b.cpu 1 = 0x4201104c
  wp : C3.mapped b (m.sp+8) 4 true = true
  wr : C3.mapped b (m.sp+12) 4 true = true

structure Loop (m : Layout) (b : C3.Board) (k a : Nat) : Prop extends Base m b where
  pc : b.cpu.pc = 0x420109f6
  cur : read b.cpu 15 = m.src+k
  acc : read b.cpu 14 = a

structure Test (m : Layout) (b : C3.Board) (k a : Nat) : Prop extends Base m b where
  cur : read b.cpu 15 = m.src+k
  acc : read b.cpu 14 = a
  len : read b.cpu 16 = k
  stack : C3.load b (m.sp+12) 4 = some a

theorem check {m b k a} (h : Loop m b k a) (ak : a < modulus) (kk : k ≤ 9) :
    ∃ c, Path b c ∧ Frame m b c ∧ Test m c k a ∧ c.cpu.pc = 0x420109fc := by
  let t := put b (m.sp+12) 4 a 0x420109f8
  let c := reg t 16 k 0x420109fc
  have st := m.stack
  have p : Path b t := go ⟨h.pc,h.ready⟩ .decimal 2 (.sw 12 14 0) (by decide +kernel) (by decide +kernel)
    (storeFour (addrZero h.res (by omega)) h.acc (by omega) h.wr (by rw [h.pc]; decide))
  have r : read t.cpu 15 = m.src+k := h.cur
  have s : read t.cpu 17 = m.src := h.src
  have d : mask (m.src+k+modulus-m.src) = mask k := by
    simp only [mask,modulus]; change (m.src+k+4294967296-m.src)%4294967296 = k%4294967296; omega
  have q : Path t c := by
    apply go (b := t) (pc := 0x420109f8) ⟨rfl,h.ready⟩ .decimal 4 (.sub 16 15 17) (by decide +kernel) (by decide +kernel)
    simp only [C3.execute, C.execute, C.data, Machine.RiscV.exec, r, s, ite_true, Option.map_some]
    simp only [c, Machine.RiscV.next, reg, write, d, show (16 : Reg) ≠ 0 by decide, ite_false]
    rfl
  refine ⟨c, .seq p q, ⟨rfl, ?_⟩, ⟨⟨h.ready,h.sp,h.obj,h.src,h.limit,h.ptr,h.res,
      h.cap,h.maxDigit,h.ten,h.link,h.wp,h.wr⟩,h.cur,h.acc,
      regRead (by decide) (by change k < 4294967296; omega), ?_⟩,rfl⟩
  · intro x n sep
    exact away (b:=b) (pc:=0x420109f8) (p:=m.sp+12) (v:=a) (a:=x) (n:=n) (by omega)
  · exact word (pc:=0x420109f8) h.wr ak


theorem move {m b k a} (h : Test m b k a) (pc : b.cpu.pc = 0x420109fc)
    (kk : k ≤ 9) :
    ∃ c, Path b c ∧ Frame m b c ∧ Test m c k a ∧
      c.cpu.pc = if m.src+k < m.limit ∧ k < 9 then 0x42010a04 else 0x42010a14 := by
  have guard1 : C3.execute b 4 (.bgeu 15 11 24) =
      some (atPC b (if m.src+k ≥ m.limit then 0x42010a14 else 0x42010a00)) := by
    simp only [C3.execute, C.execute, C.choose,h.cur,h.limit,branch,C.fall,pc,atPC]
    split <;> rfl
  have ran := go ⟨pc,h.ready⟩ .decimal 4 (.bgeu 15 11 24) (by decide +kernel) (by decide +kernel) guard1
  by_cases endp : m.src+k ≥ m.limit
  · rw [ite_eq_left endp] at ran
    exact ⟨_,ran,⟨rfl,fun _ _ _ => rfl⟩,⟨⟨h.ready,h.sp,h.obj,h.src,h.limit,h.ptr,h.res,h.cap,h.maxDigit,h.ten,h.link,h.wp,h.wr⟩,h.cur,h.acc,h.len,h.stack⟩,by rw [ite_eq_right (by omega)]; rfl⟩
  rw [ite_eq_right endp] at ran
  let t := atPC b 0x42010a00
  have r : read t.cpu 16 = k := h.len
  have s : read t.cpu 28 = 8 := h.cap
  have signed : signed32 k = k := by
    change (if k%4294967296 < 2147483648 then ((k%4294967296 : Nat) : Int)
      else ((k%4294967296 : Nat) : Int) - 4294967296) = _
    split <;> omega
  let dest := if m.src+k < m.limit ∧ k < 9 then 0x42010a04 else 0x42010a14
  have guard2 : C3.execute t 4 (.blt 28 16 20) = some (atPC t dest) := by
    simp only [C3.execute,C.execute,C.choose,s,r,signed,show signed32 8 = 8 from rfl,
      branch,C.fall,atPC,dest]
    split <;> split <;> first | rfl | omega
  have next := go (b:=t) (pc:=0x42010a00) ⟨rfl,h.ready⟩ .decimal 4 (.blt 28 16 20)
    (by decide +kernel) (by decide +kernel) guard2
  exact ⟨_,.seq ran next,⟨rfl,fun _ _ _ => rfl⟩,⟨⟨h.ready,h.sp,h.obj,h.src,h.limit,h.ptr,h.res,h.cap,h.maxDigit,h.ten,h.link,h.wp,h.wr⟩,h.cur,h.acc,h.len,h.stack⟩,rfl⟩

def shift (d : Nat) := (d+208)%256

theorem minusDigit {d : Nat} (hd : d < 256) :
    unsigned (signed32 d + (-48)) = (d+4294967248)%4294967296 := by
  change (((if d%4294967296 < 2147483648 then ((d%4294967296 : Nat) : Int)
    else ((d%4294967296 : Nat) : Int) - 4294967296) + (-48)) % 4294967296).toNat = _
  split <;> omega

theorem inspect {m b k a d} (h : Test m b k a) (pc : b.cpu.pc = 0x42010a04)
    (room : m.src+k < m.limit) (hd : d < 256) (loaded : C3.load b (m.src+k) 1 = some d) :
    ∃ c, Path b c ∧ Frame m b c ∧ Test m c k a ∧
      c.cpu.pc = if 48 ≤ d ∧ d ≤ 57 then 0x42010a1a else 0x42010a14 := by
  let x := get b 13 d (m.src+k) 1 0x42010a08
  let v := (d+4294967248)%4294967296
  let y := reg x 13 v 0x42010a0c
  let z := reg y 13 (shift d) 0x42010a10
  have cap := m.buffer
  have p : Path b x := go ⟨pc,h.ready⟩ .decimal 4 (.lbu 13 15 0) (by decide +kernel) (by decide +kernel)
    (loadOne (addrZero h.cur (by omega)) loaded (by rw [pc]; decide))
  have rx : read x.cpu 13 = d := getRead (by decide) (by change d < 4294967296; omega)
  have q : Path x y := by
    apply go (b:=x) (pc:=0x42010a08) ⟨rfl,h.ready⟩ .decimal 4 (.addi 13 13 (-48))
      (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.data,Machine.RiscV.exec,rx,minusDigit hd,ite_true,Option.map_some]
    rfl
  have ry : read y.cpu 13 = v := regRead (by decide) (Nat.mod_lt _ (by decide))
  have sh : v &&& unsigned 255 = shift d := by
    change v &&& (2^8-1) = shift d
    rw [Nat.and_two_pow_sub_one_eq_mod]
    change ((d+4294967248)%4294967296)%256 = (d+208)%256
    omega
  have u : Path y z := by
    apply go (b:=y) (pc:=0x42010a0c) ⟨rfl,h.ready⟩ .decimal 4 (.andi 13 13 255)
      (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.data,Machine.RiscV.exec,ry,sh,ite_true,Option.map_some]
    rfl
  have rz : read z.cpu 13 = shift d := regRead (by decide) (by
    change (d+208)%256 < 4294967296; omega)
  have digit : read z.cpu 6 = 9 := h.maxDigit
  let dest := if 48 ≤ d ∧ d ≤ 57 then 0x42010a1a else 0x42010a14
  have w : Path z (atPC z dest) := by
    apply go (b:=z) (pc:=0x42010a10) ⟨rfl,h.ready⟩ .decimal 4 (.bgeu 6 13 10)
      (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.choose,digit,rz,show 9 ≥ shift d ↔ 48 ≤ d ∧ d ≤ 57 by unfold shift; omega,branch,C.fall,atPC,dest]
    split <;> rfl
  exact ⟨_,.seq p (.seq q (.seq u w)), ⟨rfl, fun _ _ _ => rfl⟩,
    ⟨⟨h.ready,h.sp,h.obj,h.src,h.limit,h.ptr,h.res,h.cap,h.maxDigit,h.ten,h.link,h.wp,h.wr⟩,
     h.cur,h.acc,h.len,h.stack⟩,rfl⟩

end EmonRestartDigits
