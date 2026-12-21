import EmonTimerRequest

namespace EmonTimer
open RV2Lean Machine.RiscV EmonWindows EmonRestartCPU
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

theorem enterCommand {b : C3.Board} {p o u x y z k capture : Nat} (layout : Space p o u)
    (mem : Memory b p o u) (pt : Point b 0x42011522)
    (in10 : read b.cpu 10 = capture)
    (in2 : read b.cpu 2 = (p+32))
    (in8 : read b.cpu 8 = x)
    (in18 : read b.cpu 18 = y)
    (in1 : read b.cpu 1 = z)
    (in9 : read b.cpu 9 = k)
    (slot : capture+4 < 2147483648) (captured : C3.load b (capture+4) 4 = some o)
    (rx : x < 4294967296) (ry : y < 4294967296)
    (rz : z < 4294967296) (rk : k < 4294967296)
    : ∃ c, Path b c ∧ Point c 0x4200f380 ∧
      Memory c p o u ∧
      read c.cpu 2 = (p+16) ∧
      read c.cpu 1 = 0x420113f6 ∧
      read c.cpu 8 = o ∧
      read c.cpu 18 = 0x3c0b4e8c ∧
      read c.cpu 14 = 0x3c0b4e8c ∧
      C3.load c (p+24) 4 = some x ∧
      C3.load c (p+16) 4 = some y ∧
      C3.load c (p+28) 4 = some z ∧
      C3.load c (p+20) 4 = some k := by
  have ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8⟩ := layout
  let b1 := get b 10 o (capture+4) 4 0x42011524
  have h1 : Path b b1 := by
    apply go pt .cb 2 (.lw 10 10 4) (by decide +kernel) (by decide +kernel)
    exact loadFour (shiftAddr (v := capture) in10 (by omega) (by omega) (by omega))
      captured (by rw [pt.site]; decide)
  have v1 : read b1.cpu 10 = o := by change mask (mask o) = _; exact twice (by omega)
  let b2 := reg b1 11 0x3c0b5000 0x42011528
  have h2 : Path b1 b2 := by
    apply go (show Point b1 0x42011524 from ⟨rfl,pt.ready⟩) .cb 4 (.lui 11 0x3c0b5) (by decide +kernel) (by decide +kernel)
    rfl
  have v2 : read b2.cpu 11 = 0x3c0b5000 := rfl
  let b3 := reg b2 11 0x3c0b4e8c 0x4201152c
  have h3 : Path b2 b3 := by
    apply go (show Point b2 0x42011528 from ⟨rfl,pt.ready⟩) .cb 4 (.addi 11 11 (-372)) (by decide +kernel) (by decide +kernel)
    exact plus (shiftAddr (v := 0x3c0b5000) v2 (by omega) (by omega) (by omega)) rfl
  have v3 : read b3.cpu 11 = 0x3c0b4e8c := rfl
  let b4 := atPC b3 0x420113a6
  have h4 : Path b3 b4 := by
    apply go (show Point b3 0x4201152c from ⟨rfl,pt.ready⟩) .cb 4 (.jal 0 (-390)) (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.jumpTo,show b3.cpu.pc = 0x4201152c from rfl,
      show unsigned (Int.ofNat 0x4201152c + (-390)) = 0x420113a6 by decide +kernel,
      show (0x420113a6:Nat) % 2 = 0 by decide,ite_true,Option.map_some]
    rfl
  let b5 := reg b4 2 (p+16) 0x420113a8
  have h5 : Path b4 b5 := by
    apply go (show Point b4 0x420113a6 from ⟨rfl,pt.ready⟩) .command 2 (.addi 2 2 (-16)) (by decide +kernel) (by decide +kernel)
    exact EmonRestartCall.inc pt.clean (shiftAddr (v := (p+32)) in2 (by omega) (by omega) (by omega)) rfl
  have v5 : read b5.cpu 2 = (p+16) := by change mask (mask (p+16)) = _; exact twice (by omega)
  let b6 := put b5 (p+24) 4 x 0x420113aa
  have h6 : Path b5 b6 := by
    apply go (show Point b5 0x420113a8 from ⟨rfl,pt.ready⟩) .command 2 (.sw 2 8 8) (by decide +kernel) (by decide +kernel)
    exact storeFour (shiftAddr (v := (p+16)) v5 (by omega) (by omega) (by omega)) in8 (by omega) (mem.word 24 (by decide) (by decide)) rfl
  have m6 : Memory b6 p o u := stable (b := b5) layout (mem.same rfl rfl) (by omega)
  let b7 := put b6 (p+16) 4 y 0x420113ac
  have h7 : Path b6 b7 := by
    apply go (show Point b6 0x420113aa from ⟨rfl,pt.ready⟩) .command 2 (.sw 2 18 0) (by decide +kernel) (by decide +kernel)
    exact storeFour (shiftAddr (v := (p+16)) v5 (by omega) (by omega) (by omega)) in18 (by omega) (mem.word 16 (by decide) (by decide)) rfl
  have m7 : Memory b7 p o u := stable (b := b6) layout (m6.same rfl rfl) (by omega)
  let b8 := put b7 (p+28) 4 z 0x420113ae
  have h8 : Path b7 b8 := by
    apply go (show Point b7 0x420113ac from ⟨rfl,pt.ready⟩) .command 2 (.sw 2 1 12) (by decide +kernel) (by decide +kernel)
    exact storeFour (shiftAddr (v := (p+16)) v5 (by omega) (by omega) (by omega)) in1 (by omega) (mem.word 28 (by decide) (by decide)) rfl
  have m8 : Memory b8 p o u := stable (b := b7) layout (m7.same rfl rfl) (by omega)
  let b9 := reg b8 18 0x3c0b4e8c 0x420113b0
  have h9 : Path b8 b9 := by
    apply go (show Point b8 0x420113ae from ⟨rfl,pt.ready⟩) .command 2 (.add 18 0 11) (by decide +kernel) (by decide +kernel)
    exact moveReg pt.clean v3 rfl
  have v9 : read b9.cpu 18 = 0x3c0b4e8c := rfl
  let b10 := put b9 (p+20) 4 k 0x420113b2
  have h10 : Path b9 b10 := by
    apply go (show Point b9 0x420113b0 from ⟨rfl,pt.ready⟩) .command 2 (.sw 2 9 4) (by decide +kernel) (by decide +kernel)
    exact storeFour (shiftAddr (v := (p+16)) v5 (by omega) (by omega) (by omega)) in9 (by omega) (mem.word 20 (by decide) (by decide)) rfl
  have m10 : Memory b10 p o u := stable (b := b9) layout (m8.same rfl rfl) (by omega)
  let b11 := reg b10 8 o 0x420113b4
  have h11 : Path b10 b11 := by
    apply go (show Point b10 0x420113b2 from ⟨rfl,pt.ready⟩) .command 2 (.add 8 0 10) (by decide +kernel) (by decide +kernel)
    exact moveReg pt.clean v1 rfl
  have v11 : read b11.cpu 8 = o := by change mask (mask o) = _; exact twice (by omega)
  let b12 := reg b11 1 0x420113b8 0x42010ede
  have h12 : Path b11 b12 := by
    apply go (show Point b11 0x420113b4 from ⟨rfl,pt.ready⟩) .command 4 (.jal 1 (-1238)) (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.jumpTo,show b11.cpu.pc = 0x420113b4 from rfl,
      show unsigned (Int.ofNat 0x420113b4 + (-1238)) = 0x42010ede by decide +kernel,
      show (0x42010ede:Nat) % 2 = 0 by decide,ite_true,Option.map_some]
    rfl
  have v12 : read b12.cpu 1 = 0x420113b8 := rfl
  let b13 := reg b12 15 (o+20) 0x42010ee2
  have h13 : Path b12 b13 := by
    apply go (show Point b12 0x42010ede from ⟨rfl,pt.ready⟩) .pause 4 (.addi 15 10 (20)) (by decide +kernel) (by decide +kernel)
    exact plus (shiftAddr (v := o) v1 (by omega) (by omega) (by omega)) rfl
  have v13 : read b13.cpu 15 = (o+20) := by change mask (mask (o+20)) = _; exact twice (by omega)
  let b14 := get b13 10 0 (o+20) 1 0x42010ee6
  have h14 : Path b13 b14 := by
    apply go (show Point b13 0x42010ee2 from ⟨rfl,pt.ready⟩) .pause 4 (.lb 10 15 0) (by decide +kernel) (by decide +kernel)
    exact lbZero (shiftAddr (v := (o+20)) v13 (by omega) (by omega) (by omega)) m10.unpaused rfl
  let b15 := reg b14 10 0 0x42010eea
  have h15 : Path b14 b15 := by
    apply go (show Point b14 0x42010ee6 from ⟨rfl,pt.ready⟩) .pause 4 (.andi 10 10 255) (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.data,Machine.RiscV.exec,show read b14.cpu 10 = 0 from rfl,ite_true,Option.map_some]; rfl
  let b16 := reg b15 10 0 0x42010eee
  have h16 : Path b15 b16 := by
    apply go (show Point b15 0x42010eea from ⟨rfl,pt.ready⟩) .pause 4 (.sltu 10 0 10) (by decide +kernel) (by decide +kernel)
    rfl
  let b17 := atPC b16 0x420113b8
  have h17 : Path b16 b17 := by
    apply go (show Point b16 0x42010eee from ⟨rfl,pt.ready⟩) .pause 2 (.jalr 0 1 (0)) (by decide +kernel) (by decide +kernel)
    have dest : addr b16.cpu 1 (0) = 0x420113b8 := by unfold addr; rw [show read b16.cpu 1 = 0x420113b8 from v12]; decide +kernel
    simp only [C3.execute,C.execute,dest,C.jumpTo,show (0x420113b8:Nat) &&& 0xfffffffe = 0x420113b8 by decide +kernel,show (0x420113b8:Nat) % 2 = 0 by decide,ite_true,Option.map_some]; rfl
  let b18 := reg b17 11 0x3c0b5000 0x420113bc
  have h18 : Path b17 b18 := by
    apply go (show Point b17 0x420113b8 from ⟨rfl,pt.ready⟩) .command 4 (.lui 11 0x3c0b5) (by decide +kernel) (by decide +kernel)
    rfl
  have v18 : read b18.cpu 11 = 0x3c0b5000 := rfl
  let b19 := reg b18 14 0x3c0b4e8c 0x420113be
  have h19 : Path b18 b19 := by
    apply go (show Point b18 0x420113bc from ⟨rfl,pt.ready⟩) .command 2 (.add 14 0 18) (by decide +kernel) (by decide +kernel)
    exact moveReg pt.clean v9 rfl
  have v19 : read b19.cpu 14 = 0x3c0b4e8c := rfl
  let b20 := atPC b19 0x420113e0
  have h20 : Path b19 b20 := by
    apply go (show Point b19 0x420113be from ⟨rfl,pt.ready⟩) .command 2 (.beq 10 0 34) (by decide +kernel) (by decide +kernel)
    rfl
  let b21 := reg b20 13 0x3c0b5000 0x420113e4
  have h21 : Path b20 b21 := by
    apply go (show Point b20 0x420113e0 from ⟨rfl,pt.ready⟩) .command 4 (.lui 13 0x3c0b5) (by decide +kernel) (by decide +kernel)
    rfl
  have v21 : read b21.cpu 13 = 0x3c0b5000 := rfl
  let b22 := reg b21 13 0x3c0b4dec 0x420113e8
  have h22 : Path b21 b22 := by
    apply go (show Point b21 0x420113e4 from ⟨rfl,pt.ready⟩) .command 4 (.addi 13 13 (-532)) (by decide +kernel) (by decide +kernel)
    exact plus (shiftAddr (v := 0x3c0b5000) v21 (by omega) (by omega) (by omega)) rfl
  let b23 := reg b22 12 281 0x420113ec
  have h23 : Path b22 b23 := by
    apply go (show Point b22 0x420113e8 from ⟨rfl,pt.ready⟩) .command 4 (.addi 12 0 281) (by decide +kernel) (by decide +kernel)
    rfl
  let b24 := reg b23 11 0x3c0b4ce0 0x420113f0
  have h24 : Path b23 b24 := by
    apply go (show Point b23 0x420113ec from ⟨rfl,pt.ready⟩) .command 4 (.addi 11 11 (-800)) (by decide +kernel) (by decide +kernel)
    exact plus (shiftAddr (v := 0x3c0b5000) v18 (by omega) (by omega) (by omega)) rfl
  let b25 := reg b24 10 5 0x420113f2
  have h25 : Path b24 b25 := by
    apply go (show Point b24 0x420113f0 from ⟨rfl,pt.ready⟩) .command 2 (.addi 10 0 5) (by decide +kernel) (by decide +kernel)
    exact EmonRestartCall.li pt.clean rfl (by decide)
  let b26 := reg b25 1 0x420113f6 0x4200f380
  have h26 : Path b25 b26 := by
    apply go (show Point b25 0x420113f2 from ⟨rfl,pt.ready⟩) .command 4 (.jal 1 (-8306)) (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.jumpTo,show b25.cpu.pc = 0x420113f2 from rfl,
      show unsigned (Int.ofNat 0x420113f2 + (-8306)) = 0x4200f380 by decide +kernel,
      show (0x4200f380:Nat) % 2 = 0 by decide,ite_true,Option.map_some]
    rfl
  have v26 : read b26.cpu 1 = 0x420113f6 := rfl
  exact ⟨b26,(.seq h1 (.seq h2 (.seq h3 (.seq h4 (.seq h5 (.seq h6 (.seq h7 (.seq h8 (.seq h9 (.seq h10 (.seq h11 (.seq h12 (.seq h13 (.seq h14 (.seq h15 (.seq h16 (.seq h17 (.seq h18 (.seq h19 (.seq h20 (.seq h21 (.seq h22 (.seq h23 (.seq h24 (.seq h25 h26))))))))))))))))))))))))),
    ⟨rfl,pt.ready⟩,
    m10.same rfl rfl,
    v5,
    v26,
    v11,
    v9,
    v19,
    ((outside b9 (p+20) 4 k 0x420113b2 (p+24) 4 (by omega)).trans
        ((outside b7 (p+28) 4 z 0x420113ae (p+24) 4 (by omega)).trans
        ((outside b6 (p+16) 4 y 0x420113ac (p+24) 4 (by omega)).trans
        (EmonRestartCPU.word (b := b5) (p := (p+24)) (v := x) (pc := 0x420113aa) (mem.word 24 (by decide) (by decide)) (by change x < 4294967296; omega))))),
    ((outside b9 (p+20) 4 k 0x420113b2 (p+16) 4 (by omega)).trans
        ((outside b7 (p+28) 4 z 0x420113ae (p+16) 4 (by omega)).trans
        (EmonRestartCPU.word (b := b6) (p := (p+16)) (v := y) (pc := 0x420113ac) (mem.word 16 (by decide) (by decide)) (by change y < 4294967296; omega)))),
    ((outside b9 (p+20) 4 k 0x420113b2 (p+28) 4 (by omega)).trans
        (EmonRestartCPU.word (b := b7) (p := (p+28)) (v := z) (pc := 0x420113ae) (mem.word 28 (by decide) (by decide)) (by change z < 4294967296; omega))),
    (EmonRestartCPU.word (b := b9) (p := (p+20)) (v := k) (pc := 0x420113b2) (mem.word 20 (by decide) (by decide)) (by change k < 4294967296; omega))⟩

theorem commandLength {b : C3.Board} {p o u : Nat} (layout : Space p o u)
    (mem : Memory b p o u) (pt : Point b 0x420113f6)
    (in8 : read b.cpu 8 = o)
    (in18 : read b.cpu 18 = 0x3c0b4e8c)
    (in2 : read b.cpu 2 = (p+16))
    : ∃ c, Path b c ∧ Point c 0x40000374 ∧
      Memory c p o u ∧
      read c.cpu 2 = (p+16) ∧
      read c.cpu 1 = 0x42011402 ∧
      read c.cpu 8 = o ∧
      read c.cpu 18 = 0x3c0b4e8c ∧
      read c.cpu 9 = u ∧
      read c.cpu 10 = 0x3c0b4e8c ∧
      c.regions = b.regions ∧ c.writes = b.writes := by
  have ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8⟩ := layout
  let b1 := get b 9 u (o+8) 4 0x420113f8
  have h1 : Path b b1 := by
    apply go pt .command 2 (.lw 9 8 8) (by decide +kernel) (by decide +kernel)
    exact loadFour (shiftAddr (v := o) in8 (by omega) (by omega) (by omega))
      mem.device (by rw [pt.site]; decide)
  have v1 : read b1.cpu 9 = u := by change mask (mask u) = _; exact twice (by omega)
  let b2 := reg b1 10 0x3c0b4e8c 0x420113fa
  have h2 : Path b1 b2 := by
    apply go (show Point b1 0x420113f8 from ⟨rfl,pt.ready⟩) .command 2 (.add 10 0 18) (by decide +kernel) (by decide +kernel)
    exact moveReg pt.clean in18 rfl
  have v2 : read b2.cpu 10 = 0x3c0b4e8c := rfl
  let b3 := reg b2 1 0x1400003fa 0x420113fe
  have h3 : Path b2 b3 := by
    apply go (show Point b2 0x420113fa from ⟨rfl,pt.ready⟩) .command 4 (.auipc 1 0xfdfef) (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.data,Machine.RiscV.exec,ite_true,Option.map_some,
      show b2.cpu.pc = 0x420113fa from rfl,
      show (0x420113fa:Nat) + 0xfdfef * 4096 = 0x1400003fa by decide +kernel]
    rfl
  have v3 : read b3.cpu 1 = 0x400003fa := by
    change mask (mask 0x1400003fa) = 0x400003fa
    decide +kernel
  let b4 := reg b3 1 0x42011402 0x40000374
  have h4 : Path b3 b4 := by
    apply go (show Point b3 0x420113fe from ⟨rfl,pt.ready⟩) .command 4 (.jalr 1 1 (-134)) (by decide +kernel) (by decide +kernel)
    have dest : addr b3.cpu 1 (-134) = 0x40000374 := by unfold addr; rw [show read b3.cpu 1 = 0x400003fa from v3]; decide +kernel
    simp only [C3.execute,C.execute,dest,C.jumpTo,show (0x40000374:Nat) &&& 0xfffffffe = 0x40000374 by decide +kernel,show (0x40000374:Nat) % 2 = 0 by decide,ite_true,Option.map_some]; rfl
  have v4 : read b4.cpu 1 = 0x42011402 := rfl
  exact ⟨b4,(.seq h1 (.seq h2 (.seq h3 h4))),
    ⟨rfl,pt.ready⟩,
    mem.same rfl rfl,
    in2,
    v4,
    in8,
    in18,
    v1,
    v2,
    rfl, rfl⟩

theorem writeVersion {b : C3.Board} {p o u : Nat} (layout : Space p o u)
    (mem : Memory b p o u) (pt : Point b 0x42011402)
    (in8 : read b.cpu 8 = o)
    (in18 : read b.cpu 18 = 0x3c0b4e8c)
    (in2 : read b.cpu 2 = (p+16))
    (in9 : read b.cpu 9 = u)
    (in10 : read b.cpu 10 = 1)
    : ∃ c, Path b c ∧ Point c 0x42018044 ∧
      Memory c p o u ∧
      read c.cpu 2 = (p+16) ∧
      read c.cpu 1 = 0x4201140e ∧
      read c.cpu 8 = o ∧
      read c.cpu 10 = u ∧
      read c.cpu 11 = 0x3c0b4e8c ∧
      read c.cpu 12 = 1 ∧
      c.regions = b.regions ∧ c.writes = b.writes := by
  have ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8⟩ := layout
  let b1 := get b 15 0x3c0c3410 u 4 0x42011404
  have h1 : Path b b1 := by
    apply go pt .command 2 (.lw 15 9 0) (by decide +kernel) (by decide +kernel)
    exact loadFour (shiftAddr (v := u) in9 (by omega) (by omega) (by omega))
      mem.vptr (by rw [pt.site]; decide)
  have v1 : read b1.cpu 15 = 0x3c0c3410 := rfl
  let b2 := reg b1 11 0x3c0b4e8c 0x42011406
  have h2 : Path b1 b2 := by
    apply go (show Point b1 0x42011404 from ⟨rfl,pt.ready⟩) .command 2 (.add 11 0 18) (by decide +kernel) (by decide +kernel)
    exact moveReg pt.clean in18 rfl
  have v2 : read b2.cpu 11 = 0x3c0b4e8c := rfl
  let b3 := reg b2 12 1 0x42011408
  have h3 : Path b2 b3 := by
    apply go (show Point b2 0x42011406 from ⟨rfl,pt.ready⟩) .command 2 (.add 12 0 10) (by decide +kernel) (by decide +kernel)
    exact moveReg pt.clean in10 rfl
  have v3 : read b3.cpu 12 = 1 := rfl
  let b4 := get b3 15 0x42018044 0x3c0c3410 4 0x4201140a
  have h4 : Path b3 b4 := by
    apply go (show Point b3 0x42011408 from ⟨rfl,pt.ready⟩) .command 2 (.lw 15 15 0) (by decide +kernel) (by decide +kernel)
    exact loadFour (shiftAddr (v := 0x3c0c3410) v1 (by omega) (by omega) (by omega))
      mem.method rfl
  have v4 : read b4.cpu 15 = 0x42018044 := rfl
  let b5 := reg b4 10 u 0x4201140c
  have h5 : Path b4 b5 := by
    apply go (show Point b4 0x4201140a from ⟨rfl,pt.ready⟩) .command 2 (.add 10 0 9) (by decide +kernel) (by decide +kernel)
    exact moveReg pt.clean in9 rfl
  have v5 : read b5.cpu 10 = u := by change mask (mask u) = _; exact twice (by omega)
  let b6 := reg b5 1 0x4201140e 0x42018044
  have h6 : Path b5 b6 := by
    apply go (show Point b5 0x4201140c from ⟨rfl,pt.ready⟩) .command 2 (.jalr 1 15 (0)) (by decide +kernel) (by decide +kernel)
    have dest : addr b5.cpu 15 (0) = 0x42018044 := by unfold addr; rw [show read b5.cpu 15 = 0x42018044 from v4]; decide +kernel
    simp only [C3.execute,C.execute,dest,C.jumpTo,show (0x42018044:Nat) &&& 0xfffffffe = 0x42018044 by decide +kernel,show (0x42018044:Nat) % 2 = 0 by decide,ite_true,Option.map_some]; rfl
  have v6 : read b6.cpu 1 = 0x4201140e := rfl
  exact ⟨b6,(.seq h1 (.seq h2 (.seq h3 (.seq h4 (.seq h5 h6))))),
    ⟨rfl,pt.ready⟩,
    mem.same rfl rfl,
    in2,
    v6,
    in8,
    v5,
    v2,
    v3,
    rfl, rfl⟩

theorem trailingLF {b : C3.Board} {p o u x y z k : Nat} (layout : Space p o u)
    (mem : Memory b p o u) (pt : Point b 0x4201140e)
    (in8 : read b.cpu 8 = o)
    (in2 : read b.cpu 2 = (p+16))
    (rx : x < 4294967296) (_ry : y < 4294967296)
    (rz : z < 4294967296) (_rk : k < 4294967296)
    (slotx : C3.load b (p+24) 4 = some x)
    (slotz : C3.load b (p+28) 4 = some z)
    (slotk : C3.load b (p+20) 4 = some k)
    (sloty : C3.load b (p+16) 4 = some y)
    : ∃ c, Path b c ∧ Point c 0x42010b8c ∧
      Memory c p o u ∧
      read c.cpu 2 = (p+32) ∧
      read c.cpu 1 = z ∧
      read c.cpu 8 = x ∧
      read c.cpu 10 = u ∧
      read c.cpu 11 = 10 := by
  have ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8⟩ := layout
  let b1 := get b 10 u (o+8) 4 0x42011410
  have h1 : Path b b1 := by
    apply go pt .command 2 (.lw 10 8 8) (by decide +kernel) (by decide +kernel)
    exact loadFour (shiftAddr (v := o) in8 (by omega) (by omega) (by omega))
      mem.device (by rw [pt.site]; decide)
  have v1 : read b1.cpu 10 = u := by change mask (mask u) = _; exact twice (by omega)
  let b2 := get b1 8 x (p+24) 4 0x42011412
  have h2 : Path b1 b2 := by
    apply go (show Point b1 0x42011410 from ⟨rfl,pt.ready⟩) .command 2 (.lw 8 2 8) (by decide +kernel) (by decide +kernel)
    exact loadFour (shiftAddr (v := (p+16)) in2 (by omega) (by omega) (by omega))
      slotx rfl
  have v2 : read b2.cpu 8 = x := by change mask (mask x) = _; exact twice (by omega)
  let b3 := get b2 1 z (p+28) 4 0x42011414
  have h3 : Path b2 b3 := by
    apply go (show Point b2 0x42011412 from ⟨rfl,pt.ready⟩) .command 2 (.lw 1 2 12) (by decide +kernel) (by decide +kernel)
    exact loadFour (shiftAddr (v := (p+16)) in2 (by omega) (by omega) (by omega))
      slotz rfl
  have v3 : read b3.cpu 1 = z := by change mask (mask z) = _; exact twice (by omega)
  let b4 := get b3 9 k (p+20) 4 0x42011416
  have h4 : Path b3 b4 := by
    apply go (show Point b3 0x42011414 from ⟨rfl,pt.ready⟩) .command 2 (.lw 9 2 4) (by decide +kernel) (by decide +kernel)
    exact loadFour (shiftAddr (v := (p+16)) in2 (by omega) (by omega) (by omega))
      slotk rfl
  let b5 := get b4 18 y (p+16) 4 0x42011418
  have h5 : Path b4 b5 := by
    apply go (show Point b4 0x42011416 from ⟨rfl,pt.ready⟩) .command 2 (.lw 18 2 0) (by decide +kernel) (by decide +kernel)
    exact loadFour (shiftAddr (v := (p+16)) in2 (by omega) (by omega) (by omega))
      sloty rfl
  let b6 := reg b5 11 10 0x4201141a
  have h6 : Path b5 b6 := by
    apply go (show Point b5 0x42011418 from ⟨rfl,pt.ready⟩) .command 2 (.addi 11 0 10) (by decide +kernel) (by decide +kernel)
    exact EmonRestartCall.li pt.clean rfl (by decide)
  have v6 : read b6.cpu 11 = 10 := rfl
  let b7 := reg b6 2 (p+32) 0x4201141c
  have h7 : Path b6 b7 := by
    apply go (show Point b6 0x4201141a from ⟨rfl,pt.ready⟩) .command 2 (.addi 2 2 (16)) (by decide +kernel) (by decide +kernel)
    exact EmonRestartCall.inc pt.clean (shiftAddr (v := (p+16)) in2 (by omega) (by omega) (by omega)) rfl
  have v7 : read b7.cpu 2 = (p+32) := by change mask (mask (p+32)) = _; exact twice (by omega)
  let b8 := atPC b7 0x42010b8c
  have h8 : Path b7 b8 := by
    apply go (show Point b7 0x4201141c from ⟨rfl,pt.ready⟩) .command 4 (.jal 0 (-2192)) (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.jumpTo,show b7.cpu.pc = 0x4201141c from rfl,
      show unsigned (Int.ofNat 0x4201141c + (-2192)) = 0x42010b8c by decide +kernel,
      show (0x42010b8c:Nat) % 2 = 0 by decide,ite_true,Option.map_some]
    rfl
  exact ⟨b8,(.seq h1 (.seq h2 (.seq h3 (.seq h4 (.seq h5 (.seq h6 (.seq h7 h8))))))),
    ⟨rfl,pt.ready⟩,
    mem.same rfl rfl,
    v7,
    v3,
    v2,
    v1,
    v6⟩

end EmonTimer
