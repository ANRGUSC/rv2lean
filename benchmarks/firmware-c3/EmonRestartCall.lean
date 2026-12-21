import EmonRestartDigits

namespace EmonRestartCall
open RV2Lean Machine.RiscV EmonWindows EmonRestartCPU EmonRestartDigits
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem li {b : C3.Board} {rd : Reg} {v : Nat} {pc : Nat}
    (clean : b.cpu.trap = none) (up : mask (b.cpu.pc+2) = pc) (hv : v < modulus) :
    C3.execute b 2 (.addi rd 0 v) = some (reg b rd v pc) := by
  have eq : unsigned (signed32 0 + (v:Int)) = v := addiSmall (by decide) hv (by simp)
  by_cases h : rd = 0 <;> simp [C3.execute,C.execute,C.data,Machine.RiscV.exec,
    show read b.cpu 0 = 0 from rfl,eq,Machine.RiscV.next,reg,write,h,clean,up]

theorem mv {b : C3.Board} {rd rs : Reg} {v pc : Nat}
    (clean : b.cpu.trap = none) (src : read b.cpu rs = v) (up : mask (b.cpu.pc+2) = pc) :
    C3.execute b 2 (.add rd 0 rs) = some (reg b rd v pc) := by
  by_cases h : rd = 0 <;> simp [C3.execute,C.execute,C.data,Machine.RiscV.exec,
    show read b.cpu 0 = 0 from rfl,src,Machine.RiscV.next,reg,write,h,clean,up]

theorem inc {b : C3.Board} {rd rs : Reg} {d : Int} {v pc : Nat}
    (clean : b.cpu.trap = none) (src : addr b.cpu rs d = v) (up : mask (b.cpu.pc+2) = pc) :
    C3.execute b 2 (.addi rd rs d) = some (reg b rd v pc) := by
  unfold addr at src
  by_cases h : rd = 0 <;> simp [C3.execute,C.execute,C.data,Machine.RiscV.exec,
    src,Machine.RiscV.next,reg,write,h,clean,up]

structure Entry (m : Layout) (b : C3.Board) : Prop where
  point : Point b 0x4201103e
  sp : read b.cpu 2 = m.sp
  obj : read b.cpu 8 = m.obj
  ptr : read b.cpu 15 = m.src
  extent : read b.cpu 9 + read b.cpu 18 = m.limit
  wp : C3.mapped b (m.sp+8) 4 true = true
  wr : C3.mapped b (m.sp+12) 4 true = true

structure Init (m : Layout) (b : C3.Board) : Prop where
  point : Point b 0x420109e8
  sp : read b.cpu 2 = m.sp
  obj : read b.cpu 8 = m.obj
  ptr : read b.cpu 10 = m.sp+8
  res : read b.cpu 12 = m.sp+12
  limit : read b.cpu 11 = m.limit
  link : read b.cpu 1 = 0x4201104c
  start : C3.load b (m.sp+8) 4 = some m.src
  wp : C3.mapped b (m.sp+8) 4 true = true
  wr : C3.mapped b (m.sp+12) 4 true = true

theorem stackAddr {b : C3.Board} {sp n : Nat} {r : Reg} (reg : read b.cpu r = sp)
    (space : sp+32 < 0x60000000) (hn : n ≤ 32) : addr b.cpu r n = sp+n := by
  rw [addr,reg]; exact addiSmall (by omega) (by omega) (by omega)

theorem setup {m b} (h : Entry m b) (space : m.src ≤ m.limit) :
    ∃ c, Path b c ∧ Frame m b c ∧ Init m c := by
  let x := reg b 12 (m.sp+12) 0x42011040
  let y := reg x 11 m.limit 0x42011044
  let z := reg y 10 (m.sp+8) 0x42011046
  let u := put z (m.sp+8) 4 m.src 0x42011048
  let c := reg u 1 0x4201104c 0x420109e8
  have st := m.stack
  have buf := m.buffer
  have live := h.point.ready
  have start : Path b x := go h.point .caller 2 (.addi 12 2 12)
    (by decide +kernel) (by decide +kernel)
    (inc h.point.clean (stackAddr h.sp st (by decide : 12 ≤ 32)) (by rw [h.point.site]; decide))
  have extent : read x.cpu 9 + read x.cpu 18 = m.limit := h.extent
  have plus : Path x y := by
    apply go (b:=x) (pc:=0x42011040) ⟨rfl,live⟩ .caller 4 (.add 11 9 18)
      (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.data,Machine.RiscV.exec,extent,ite_true,Option.map_some]
    rfl
  have sy : read y.cpu 2 = m.sp := h.sp
  have ptr : Path y z := go (b:=y) (pc:=0x42011044) ⟨rfl,live⟩ .caller 2 (.addi 10 2 8)
    (by decide +kernel) (by decide +kernel)
    (inc (b:=y) h.point.clean (stackAddr sy st (by decide : 8 ≤ 32)) rfl)
  have sz : read z.cpu 2 = m.sp := h.sp
  have save : Path z u := go (b:=z) (pc:=0x42011046) ⟨rfl,live⟩ .caller 2 (.sw 2 15 8)
    (by decide +kernel) (by decide +kernel)
    (storeFour (stackAddr sz st (by decide : 8 ≤ 32)) h.ptr (by omega) h.wp rfl)
  have jump : Path u c := go (b:=u) (pc:=0x42011048) ⟨rfl,live⟩ .caller 4 (.jal 1 (-1632))
    (by decide +kernel) (by decide +kernel) (by
      simp only [C3.execute,C.execute,C.jumpTo,show u.cpu.pc = 0x42011048 from rfl,
        show unsigned (Int.ofNat 0x42011048 + (-1632)) = 0x420109e8 by decide +kernel,
        show (0x420109e8:Nat) % 2 = 0 by decide,ite_true,Option.map_some]
      rfl)
  have rx : read x.cpu 12 = m.sp+12 := regRead (by decide) (by change m.sp+12 < 4294967296; omega)
  have ry : read y.cpu 11 = m.limit := regRead (by decide) (by change m.limit < 4294967296; omega)
  have rz : read z.cpu 10 = m.sp+8 := regRead (by decide) (by change m.sp+8 < 4294967296; omega)
  have wi : C3.mapped z (m.sp+8) 4 true = true := h.wp
  have src : m.src < modulus := by change m.src < 4294967296; omega
  refine ⟨c,.seq start (.seq plus (.seq ptr (.seq save jump))),⟨rfl,?_⟩,
    ⟨⟨rfl,live⟩,h.sp,h.obj,rz,rx,ry,rfl,word (pc:=0x42011048) wi src,h.wp,h.wr⟩⟩
  intro p n sep
  exact away (b:=z) (p:=m.sp+8) (pc:=0x42011048) (v:=m.src) (a:=p) (n:=n) (by omega)


theorem beginLoop {m b} (h : Init m b) (space : m.src ≤ m.limit) :
    ∃ c, Path b c ∧ Frame m b c ∧ Loop m c 0 0 := by
  let t := get b 17 m.src (m.sp+8) 4 0x420109ec
  let x := reg t 14 0 0x420109ee
  let y := reg x 28 8 0x420109f0
  let z := reg y 15 m.src 0x420109f2
  let u := reg z 6 9 0x420109f4
  let c := reg u 29 10 0x420109f6
  have st := m.stack
  have buf := m.buffer
  have live := h.point.ready
  have clean := h.point.clean
  have load : Path b t := go h.point .decimal 4 (.lw 17 10 0)
    (by decide +kernel) (by decide +kernel)
    (loadFour (addrZero h.ptr (by omega)) h.start (by rw [h.point.site]; decide))
  have a : Path t x := go (b:=t) (pc:=0x420109ec) ⟨rfl,live⟩ .decimal 2 (.addi 14 0 0)
    (by decide +kernel) (by decide +kernel) (li (b:=t) clean rfl (by decide))
  have b8 : Path x y := go (b:=x) (pc:=0x420109ee) ⟨rfl,live⟩ .decimal 2 (.addi 28 0 8)
    (by decide +kernel) (by decide +kernel) (li (b:=x) clean rfl (by decide))
  have rt : read t.cpu 17 = m.src := getRead (by decide) (by change m.src < 4294967296; omega)
  have copy : Path y z := go (b:=y) (pc:=0x420109f0) ⟨rfl,live⟩ .decimal 2 (.add 15 0 17)
    (by decide +kernel) (by decide +kernel) (mv (b:=y) clean rt rfl)
  have b9 : Path z u := go (b:=z) (pc:=0x420109f2) ⟨rfl,live⟩ .decimal 2 (.addi 6 0 9)
    (by decide +kernel) (by decide +kernel) (li (b:=z) clean rfl (by decide))
  have b10 : Path u c := go (b:=u) (pc:=0x420109f4) ⟨rfl,live⟩ .decimal 2 (.addi 29 0 10)
    (by decide +kernel) (by decide +kernel) (li (b:=u) clean rfl (by decide))
  have rz : read z.cpu 15 = m.src := regRead (by decide) (by change m.src < 4294967296; omega)
  exact ⟨c,.seq load (.seq a (.seq b8 (.seq copy (.seq b9 b10)))),⟨rfl,fun _ _ _ => rfl⟩,
    ⟨⟨live,h.sp,h.obj,rt,h.limit,h.ptr,h.res,rfl,rfl,rfl,h.link,h.wp,h.wr⟩,rfl,rz,rfl⟩⟩

end EmonRestartCall
