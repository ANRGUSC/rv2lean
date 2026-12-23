import EmonRestartDigits
namespace EmonRestartLoop
open RV2Lean Machine.RiscV EmonWindows EmonRestartCPU EmonRestartDigits
set_option maxRecDepth 32768
set_option maxHeartbeats 650000

private theorem sub48 (x : Nat) (small : x < 2147483648) :
    unsigned (signed32 x + (-48)) = (x+4294967248)%4294967296 := by
  change (((if x%4294967296 < 2147483648 then ((x%4294967296 : Nat) : Int)
    else ((x%4294967296 : Nat) : Int) - 4294967296) + (-48)) % 4294967296).toNat = _
  rw [Nat.mod_eq_of_lt (by omega : x < 4294967296), ite_eq_left small]
  by_cases h : x < 48
  · rw [Nat.mod_eq_of_lt (by omega : x + 4294967248 < 4294967296)]
    omega
  · rw [show x+4294967248 = x-48+4294967296 by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : x-48 < 4294967296)]
    omega

private theorem calcDigit {a d : Nat} (aa : a < 100000000) (hd : 48 ≤ d ∧ d ≤ 57) :
    let v := unsigned (signed32 (a*10) + (-48))
    v < modulus ∧ d < modulus ∧ mask (v+d) = mask (10*a+(d-48)) ∧ 10*a+(d-48) < modulus := by
  have small : a*10 < 2147483648 := by omega
  simp only [sub48 _ small, mask, modulus]
  change _ < 4294967296 ∧ d < 4294967296 ∧ ((a*10+4294967248)%4294967296+d)%4294967296 =
    (10*a+(d-48))%4294967296 ∧ 10*a+(d-48) < 4294967296
  refine ⟨Nat.mod_lt _ (by decide), by omega, ?_, by omega⟩
  rw [Nat.mod_add_mod,show a*10+4294967248+d = 10*a+(d-48)+4294967296 by omega,
    Nat.add_mod_right]

private theorem separated {p n sp : Nat} (sep : p+n ≤ sp+8 ∨ sp+16 ≤ p) :
    p+n ≤ sp+8 ∨ sp+8+4 ≤ p := by omega

theorem nextDigit {m b k a d} (h : Test m b k a) (pc : b.cpu.pc = 0x42010a1a)
    (room : m.src+k < m.limit) (hd : 48 ≤ d ∧ d ≤ 57) (aa : a < 100000000)
    (loaded : C3.load b (m.src+k) 1 = some d) :
    ∃ c, Path b c ∧ Frame m b c ∧ Loop m c (k+1) (10*a+(d-48)) := by
  let t := reg b 14 (a*10) 0x42010a1e
  let x := reg t 15 (m.src+k+1) 0x42010a20
  let y := put x (m.sp+8) 4 (m.src+k+1) 0x42010a22
  let z := get y 13 d (m.src+k) 1 0x42010a26
  let v := unsigned (signed32 (a*10) + (-48))
  let u := reg z 14 v 0x42010a2a
  let w := reg u 14 (10*a+(d-48)) 0x42010a2c
  let c := atPC w 0x420109f6
  have buf := m.buffer
  have st := m.stack
  have mulstep : Path b t := by
    apply go ⟨pc,h.ready⟩ .decimal 4 (.mul 14 14 29) (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.data,Machine.RiscV.exec,h.acc,h.ten,ite_true,
      Option.map_some,t,reg,Machine.RiscV.next,write,show (14:Reg) ≠ 0 by decide,ite_false,pc]
    rfl
  have cur : read t.cpu 15 = m.src+k := h.cur
  have clean : t.cpu.trap = none := Point.clean (b:=b) ⟨pc,h.ready⟩
  have inc : Path t x := by
    apply go (b:=t) (pc:=0x42010a1e) ⟨rfl,h.ready⟩ .decimal 2 (.addi 15 15 1)
      (by decide +kernel) (by decide +kernel)
    have add : unsigned (signed32 (m.src+k) + 1) = m.src+k+1 :=
      addiSmall (by omega) (by omega) (by omega)
    simp only [C3.execute,C.execute,C.data,Machine.RiscV.exec,cur,add,show (2:Nat) ≠ 4 by decide,
      ite_false,Option.map_some,x,reg,Machine.RiscV.next,write,show (15:Reg) ≠ 0 by decide,clean,
      Option.isSome_none,Bool.false_eq_true]
    rfl
  have rx : read x.cpu 15 = m.src+k+1 := regRead (by decide) (by change m.src+k+1 < 4294967296; omega)
  have px : read x.cpu 10 = m.sp+8 := h.ptr
  have save : Path x y := go (b:=x) (pc:=0x42010a20) ⟨rfl,h.ready⟩ .decimal 2 (.sw 10 15 0)
    (by decide +kernel) (by decide +kernel)
    (storeFour (addrZero px (by omega)) rx (by omega) h.wp rfl)
  have ad : addr y.cpu 15 (-1) = m.src+k := by
    have ry : read y.cpu 15 = m.src+k+1 := rx
    rw [addr,ry]
    exact addiSmall (by omega) (by omega) (by omega)
  have mem : C3.load y (m.src+k) 1 = some d := by
    have sep := m.unmixed
    exact (away (b:=x) (p:=m.sp+8) (pc:=0x42010a22) (v:=m.src+k+1)
      (a:=m.src+k) (n:=1) (by omega)).trans loaded
  have again : Path y z := go (b:=y) (pc:=0x42010a22) ⟨rfl,h.ready⟩ .decimal 4 (.lbu 13 15 (-1))
    (by decide +kernel) (by decide +kernel) (loadOne ad mem rfl)
  have rz : read z.cpu 14 = a*10 := regRead (b:=b) (rd:=14) (pc:=0x42010a1e)
    (by decide) (by change a*10 < 4294967296; omega)
  have sub : Path z u := by
    apply go (b:=z) (pc:=0x42010a26) ⟨rfl,h.ready⟩ .decimal 4 (.addi 14 14 (-48))
      (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.data,Machine.RiscV.exec,rz,ite_true,Option.map_some]
    rfl
  obtain ⟨small, digit, masked, bounded⟩ := calcDigit aa hd
  have ru : read u.cpu 14 = v := regRead (by decide) small
  have rd : read u.cpu 13 = d := getRead (b:=y) (rd:=13) (p:=m.src+k) (n:=1)
    (pc:=0x42010a26) (by decide) digit
  change mask (v+d) = mask (10*a+(d-48)) at masked
  have cleanU : u.cpu.trap = none := clean
  have add : Path u w := by
    apply go (b:=u) (pc:=0x42010a2a) ⟨rfl,h.ready⟩ .decimal 2 (.add 14 14 13)
      (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.data,Machine.RiscV.exec,ru,rd,show (2:Nat) ≠ 4 by decide,
      ite_false,Option.map_some,w,reg,Machine.RiscV.next,write,show (14:Reg) ≠ 0 by decide,cleanU,
      Option.isSome_none,Bool.false_eq_true,masked]
    rfl
  have jump : Path w c := go (b:=w) (pc:=0x42010a2c) ⟨rfl,h.ready⟩ .decimal 2 (.jal 0 (-54))
    (by decide +kernel) (by decide +kernel) (by
      simp only [C3.execute,C.execute,C.jumpTo,show w.cpu.pc = 0x42010a2c from rfl,
        show unsigned (Int.ofNat 0x42010a2c + (-54)) = 0x420109f6 by decide +kernel,
        show (0x420109f6:Nat) % 2 = 0 by decide,ite_true,Option.map_some]
      rfl)
  have nxt : read w.cpu 14 = 10*a+(d-48) :=
    regRead (by decide) bounded
  refine ⟨c, .seq mulstep (.seq inc (.seq save (.seq again (.seq sub (.seq add jump))))),
    ⟨rfl,?_⟩, ⟨⟨h.ready,h.sp,h.obj,h.src,h.limit,h.ptr,h.res,h.cap,h.maxDigit,h.ten,h.link,h.wp,h.wr⟩,
      rfl,?_,nxt⟩⟩
  · intro p n sep
    exact away (b:=x) (p:=m.sp+8) (pc:=0x42010a22) (v:=m.src+k+1) (a:=p) (n:=n) (separated sep)
  · rw [← Nat.add_assoc]
    exact rx

end EmonRestartLoop
