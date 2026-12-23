import EmonTimerCore

namespace EmonTimer
open RV2Lean Machine.RiscV EmonWindows EmonRestartCPU
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

theorem sendRequest {b : C3.Board} {p o u : Nat} (layout : Space p o u)
    (mem : Memory b p o u) (pt : Point b 0x42010fa0)
    (in2 : read b.cpu 2 = (p+64))
    (in8 : read b.cpu 8 = o)
    (in10 : read b.cpu 10 = o)
    (in1 : read b.cpu 1 = 0x4201105c)
    : ∃ c, Path b c ∧ Point c 0x42010b8c ∧
      Memory c p o u ∧
      read c.cpu 2 = (p+32) ∧
      read c.cpu 8 = o ∧
      read c.cpu 10 = u ∧
      read c.cpu 11 = 10 ∧
      read c.cpu 1 = 0x42010f7e ∧
      C3.load c (p+56) 4 = some o ∧
      C3.load c (p+60) 4 = some 0x4201105c := by
  have ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8⟩ := layout
  let b1 := reg b 15 6 0x42010fa2
  have h1 : Path b b1 := by
    apply go pt .request 2 (.addi 15 0 6) (by decide +kernel) (by decide +kernel)
    exact EmonRestartCall.li pt.clean (by rw [pt.site]; decide) (by decide)
  have v1 : read b1.cpu 15 = 6 := rfl
  let b2 := put b1 (o+23) 1 0 0x42010fa6
  have h2 : Path b1 b2 := by
    apply go (show Point b1 0x42010fa2 from ⟨rfl,pt.ready⟩) .request 4 (.sb 10 0 23) (by decide +kernel) (by decide +kernel)
    exact byteStore (shiftAddr (v := o) in10 (by omega) (by omega) (by omega)) rfl mem.lock rfl
  have m2 : Memory b2 p o u := stable (b := b1) layout (mem.same rfl rfl) (by omega)
  let b3 := put b2 (o+25) 1 6 0x42010faa
  have h3 : Path b2 b3 := by
    apply go (show Point b2 0x42010fa6 from ⟨rfl,pt.ready⟩) .request 4 (.sb 10 15 25) (by decide +kernel) (by decide +kernel)
    exact byteStore (shiftAddr (v := o) in10 (by omega) (by omega) (by omega)) v1 mem.retry rfl
  have m3 : Memory b3 p o u := stable (b := b2) layout (m2.same rfl rfl) (by omega)
  let b4 := atPC b3 0x42010f68
  have h4 : Path b3 b4 := by
    apply go (show Point b3 0x42010faa from ⟨rfl,pt.ready⟩) .request 4 (.jal 0 (-66)) (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.jumpTo,show b3.cpu.pc = 0x42010faa from rfl,
      show unsigned (Int.ofNat 0x42010faa + (-66)) = 0x42010f68 by decide +kernel,
      show (0x42010f68:Nat) % 2 = 0 by decide,ite_true,Option.map_some]
    rfl
  let b5 := reg b4 2 (p+32) 0x42010f6a
  have h5 : Path b4 b5 := by
    apply go (show Point b4 0x42010f68 from ⟨rfl,pt.ready⟩) .version 2 (.addi 2 2 (-32)) (by decide +kernel) (by decide +kernel)
    exact EmonRestartCall.inc pt.clean (shiftAddr (v := (p+64)) in2 (by omega) (by omega) (by omega)) rfl
  have v5 : read b5.cpu 2 = (p+32) := by change mask (mask (p+32)) = _; exact twice (by omega)
  let b6 := put b5 (p+56) 4 o 0x42010f6c
  have h6 : Path b5 b6 := by
    apply go (show Point b5 0x42010f6a from ⟨rfl,pt.ready⟩) .version 2 (.sw 2 8 24) (by decide +kernel) (by decide +kernel)
    exact storeFour (shiftAddr (v := (p+32)) v5 (by omega) (by omega) (by omega)) in8 (by omega) (mem.word 56 (by decide) (by decide)) rfl
  have m6 : Memory b6 p o u := stable (b := b5) layout (m3.same rfl rfl) (by omega)
  let b7 := put b6 (p+60) 4 0x4201105c 0x42010f6e
  have h7 : Path b6 b7 := by
    apply go (show Point b6 0x42010f6c from ⟨rfl,pt.ready⟩) .version 2 (.sw 2 1 28) (by decide +kernel) (by decide +kernel)
    exact storeFour (shiftAddr (v := (p+32)) v5 (by omega) (by omega) (by omega)) in1 (by omega) (mem.word 60 (by decide) (by decide)) rfl
  have m7 : Memory b7 p o u := stable (b := b6) layout (m6.same rfl rfl) (by omega)
  let b8 := reg b7 8 o 0x42010f70
  have h8 : Path b7 b8 := by
    apply go (show Point b7 0x42010f6e from ⟨rfl,pt.ready⟩) .version 2 (.add 8 0 10) (by decide +kernel) (by decide +kernel)
    exact moveReg pt.clean in10 rfl
  have v8 : read b8.cpu 8 = o := by change mask (mask o) = _; exact twice (by omega)
  let b9 := reg b8 1 0x42010f74 0x42010ede
  have h9 : Path b8 b9 := by
    apply go (show Point b8 0x42010f70 from ⟨rfl,pt.ready⟩) .version 4 (.jal 1 (-146)) (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.jumpTo,show b8.cpu.pc = 0x42010f70 from rfl,
      show unsigned (Int.ofNat 0x42010f70 + (-146)) = 0x42010ede by decide +kernel,
      show (0x42010ede:Nat) % 2 = 0 by decide,ite_true,Option.map_some]
    rfl
  have v9 : read b9.cpu 1 = 0x42010f74 := rfl
  let b10 := reg b9 15 (o+20) 0x42010ee2
  have h10 : Path b9 b10 := by
    apply go (show Point b9 0x42010ede from ⟨rfl,pt.ready⟩) .pause 4 (.addi 15 10 (20)) (by decide +kernel) (by decide +kernel)
    exact plus (shiftAddr (v := o) in10 (by omega) (by omega) (by omega)) rfl
  have v10 : read b10.cpu 15 = (o+20) := by change mask (mask (o+20)) = _; exact twice (by omega)
  let b11 := get b10 10 0 (o+20) 1 0x42010ee6
  have h11 : Path b10 b11 := by
    apply go (show Point b10 0x42010ee2 from ⟨rfl,pt.ready⟩) .pause 4 (.lb 10 15 0) (by decide +kernel) (by decide +kernel)
    exact lbZero (shiftAddr (v := (o+20)) v10 (by omega) (by omega) (by omega)) m7.unpaused rfl
  let b12 := reg b11 10 0 0x42010eea
  have h12 : Path b11 b12 := by
    apply go (show Point b11 0x42010ee6 from ⟨rfl,pt.ready⟩) .pause 4 (.andi 10 10 255) (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.data,Machine.RiscV.exec,show read b11.cpu 10 = 0 from rfl,ite_true,Option.map_some]; rfl
  let b13 := reg b12 10 0 0x42010eee
  have h13 : Path b12 b13 := by
    apply go (show Point b12 0x42010eea from ⟨rfl,pt.ready⟩) .pause 4 (.sltu 10 0 10) (by decide +kernel) (by decide +kernel)
    rfl
  let b14 := atPC b13 0x42010f74
  have h14 : Path b13 b14 := by
    apply go (show Point b13 0x42010eee from ⟨rfl,pt.ready⟩) .pause 2 (.jalr 0 1 (0)) (by decide +kernel) (by decide +kernel)
    have dest : addr b13.cpu 1 (0) = 0x42010f74 := by unfold addr; rw [show read b13.cpu 1 = 0x42010f74 from v9]; decide +kernel
    simp only [C3.execute,C.execute,dest,C.jumpTo,show (0x42010f74:Nat) &&& 0xfffffffe = 0x42010f74 by decide +kernel,show (0x42010f74:Nat) % 2 = 0 by decide,ite_true,Option.map_some]; rfl
  let b15 := atPC b14 0x42010f76
  have h15 : Path b14 b15 := by
    apply go (show Point b14 0x42010f74 from ⟨rfl,pt.ready⟩) .version 2 (.bne 10 0 36) (by decide +kernel) (by decide +kernel)
    rfl
  let b16 := get b15 10 u (o+8) 4 0x42010f78
  have h16 : Path b15 b16 := by
    apply go (show Point b15 0x42010f76 from ⟨rfl,pt.ready⟩) .version 2 (.lw 10 8 8) (by decide +kernel) (by decide +kernel)
    exact loadFour (shiftAddr (v := o) v8 (by omega) (by omega) (by omega))
      m7.device rfl
  have v16 : read b16.cpu 10 = u := by change mask (mask u) = _; exact twice (by omega)
  let b17 := reg b16 11 10 0x42010f7a
  have h17 : Path b16 b17 := by
    apply go (show Point b16 0x42010f78 from ⟨rfl,pt.ready⟩) .version 2 (.addi 11 0 10) (by decide +kernel) (by decide +kernel)
    exact EmonRestartCall.li pt.clean rfl (by decide)
  have v17 : read b17.cpu 11 = 10 := rfl
  let b18 := reg b17 1 0x42010f7e 0x42010b8c
  have h18 : Path b17 b18 := by
    apply go (show Point b17 0x42010f7a from ⟨rfl,pt.ready⟩) .version 4 (.jal 1 (-1006)) (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.jumpTo,show b17.cpu.pc = 0x42010f7a from rfl,
      show unsigned (Int.ofNat 0x42010f7a + (-1006)) = 0x42010b8c by decide +kernel,
      show (0x42010b8c:Nat) % 2 = 0 by decide,ite_true,Option.map_some]
    rfl
  have v18 : read b18.cpu 1 = 0x42010f7e := rfl
  exact ⟨b18,(.seq h1 (.seq h2 (.seq h3 (.seq h4 (.seq h5 (.seq h6 (.seq h7 (.seq h8 (.seq h9 (.seq h10 (.seq h11 (.seq h12 (.seq h13 (.seq h14 (.seq h15 (.seq h16 (.seq h17 h18))))))))))))))))),
    ⟨rfl,pt.ready⟩,
    m7.same rfl rfl,
    v5,
    v8,
    v16,
    v17,
    v18,
    ((outside b6 (p+60) 4 0x4201105c 0x42010f6e (p+56) 4 (by omega)).trans
        (EmonRestartCPU.word (b := b5) (p := (p+56)) (v := o) (pc := 0x42010f6c) (mem.word 56 (by decide) (by decide)) (by change o < 4294967296; omega))),
    (EmonRestartCPU.word (b := b6) (p := (p+60)) (v := 0x4201105c) (pc := 0x42010f6e) (mem.word 60 (by decide) (by decide)) (by change 0x4201105c < 4294967296; omega))⟩

theorem writeLF {b : C3.Board} {p o u ra kept : Nat} (layout : Space p o u)
    (mem : Memory b p o u) (pt : Point b 0x42010b8c)
    (in2 : read b.cpu 2 = (p+32))
    (in10 : read b.cpu 10 = u)
    (in11 : read b.cpu 11 = 10)
    (in1 : read b.cpu 1 = ra)
    (in8 : read b.cpu 8 = kept)
    (bounded : ra < 4294967296)
    : ∃ c, Path b c ∧ Point c 0x42018044 ∧
      Memory c p o u ∧
      read c.cpu 2 = p ∧
      read c.cpu 1 = 0x42010ba0 ∧
      read c.cpu 10 = u ∧
      read c.cpu 11 = (p+15) ∧
      read c.cpu 12 = 1 ∧
      read c.cpu 8 = kept ∧
      C3.load c (p+15) 1 = some 10 ∧
      C3.load c (p+28) 4 = some ra := by
  have ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8⟩ := layout
  let b1 := get b 15 0x3c0c3410 u 4 0x42010b8e
  have h1 : Path b b1 := by
    apply go pt .byte 2 (.lw 15 10 0) (by decide +kernel) (by decide +kernel)
    exact loadFour (shiftAddr (v := u) in10 (by omega) (by omega) (by omega))
      mem.vptr (by rw [pt.site]; decide)
  have v1 : read b1.cpu 15 = 0x3c0c3410 := rfl
  let b2 := reg b1 2 p 0x42010b90
  have h2 : Path b1 b2 := by
    apply go (show Point b1 0x42010b8e from ⟨rfl,pt.ready⟩) .byte 2 (.addi 2 2 (-32)) (by decide +kernel) (by decide +kernel)
    exact EmonRestartCall.inc pt.clean (shiftAddr (v := (p+32)) in2 (by omega) (by omega) (by omega)) rfl
  have v2 : read b2.cpu 2 = p := by change mask (mask p) = _; exact twice (by omega)
  let b3 := put b2 (p+28) 4 ra 0x42010b92
  have h3 : Path b2 b3 := by
    apply go (show Point b2 0x42010b90 from ⟨rfl,pt.ready⟩) .byte 2 (.sw 2 1 28) (by decide +kernel) (by decide +kernel)
    exact storeFour (shiftAddr (v := p) v2 (by omega) (by omega) (by omega)) in1 (by omega) (mem.word 28 (by decide) (by decide)) rfl
  have m3 : Memory b3 p o u := stable (b := b2) layout (mem.same rfl rfl) (by omega)
  let b4 := get b3 15 0x42018044 0x3c0c3410 4 0x42010b94
  have h4 : Path b3 b4 := by
    apply go (show Point b3 0x42010b92 from ⟨rfl,pt.ready⟩) .byte 2 (.lw 15 15 0) (by decide +kernel) (by decide +kernel)
    exact loadFour (shiftAddr (v := 0x3c0c3410) v1 (by omega) (by omega) (by omega))
      m3.method rfl
  have v4 : read b4.cpu 15 = 0x42018044 := rfl
  let b5 := put b4 (p+15) 1 10 0x42010b98
  have h5 : Path b4 b5 := by
    apply go (show Point b4 0x42010b94 from ⟨rfl,pt.ready⟩) .byte 4 (.sb 2 11 15) (by decide +kernel) (by decide +kernel)
    exact byteStore (shiftAddr (v := p) v2 (by omega) (by omega) (by omega)) in11 mem.byte rfl
  have m5 : Memory b5 p o u := stable (b := b4) layout (m3.same rfl rfl) (by omega)
  let b6 := reg b5 12 1 0x42010b9a
  have h6 : Path b5 b6 := by
    apply go (show Point b5 0x42010b98 from ⟨rfl,pt.ready⟩) .byte 2 (.addi 12 0 1) (by decide +kernel) (by decide +kernel)
    exact EmonRestartCall.li pt.clean rfl (by decide)
  have v6 : read b6.cpu 12 = 1 := rfl
  let b7 := reg b6 11 (p+15) 0x42010b9e
  have h7 : Path b6 b7 := by
    apply go (show Point b6 0x42010b9a from ⟨rfl,pt.ready⟩) .byte 4 (.addi 11 2 (15)) (by decide +kernel) (by decide +kernel)
    exact plus (shiftAddr (v := p) v2 (by omega) (by omega) (by omega)) rfl
  have v7 : read b7.cpu 11 = (p+15) := by change mask (mask (p+15)) = _; exact twice (by omega)
  let b8 := reg b7 1 0x42010ba0 0x42018044
  have h8 : Path b7 b8 := by
    apply go (show Point b7 0x42010b9e from ⟨rfl,pt.ready⟩) .byte 2 (.jalr 1 15 (0)) (by decide +kernel) (by decide +kernel)
    have dest : addr b7.cpu 15 (0) = 0x42018044 := by unfold addr; rw [show read b7.cpu 15 = 0x42018044 from v4]; decide +kernel
    simp only [C3.execute,C.execute,dest,C.jumpTo,show (0x42018044:Nat) &&& 0xfffffffe = 0x42018044 by decide +kernel,show (0x42018044:Nat) % 2 = 0 by decide,ite_true,Option.map_some]; rfl
  have v8 : read b8.cpu 1 = 0x42010ba0 := rfl
  exact ⟨b8,(.seq h1 (.seq h2 (.seq h3 (.seq h4 (.seq h5 (.seq h6 (.seq h7 h8))))))),
    ⟨rfl,pt.ready⟩,
    m5.same rfl rfl,
    v2,
    v8,
    in10,
    v7,
    v6,
    in8,
    (byteHere (b := b4) (pc := 0x42010b98) mem.byte),
    ((outside b4 (p+15) 1 10 0x42010b98 (p+28) 4 (by omega)).trans
        (EmonRestartCPU.word (b := b2) (p := (p+28)) (v := ra) (pc := 0x42010b92) (mem.word 28 (by decide) (by decide)) (by change ra < 4294967296; omega)))⟩

theorem registerTimer {b : C3.Board} {p o u : Nat} (layout : Space p o u)
    (mem : Memory b p o u) (pt : Point b 0x42010ba0)
    (in2 : read b.cpu 2 = p)
    (in8 : read b.cpu 8 = o)
    (saved : C3.load b (p+28) 4 = some 0x42010f7e)
    : ∃ c, Path b c ∧ Point c 0x4200e8f4 ∧
      Memory c p o u ∧
      read c.cpu 10 = o ∧
      read c.cpu 11 = 1 ∧
      read c.cpu 12 = 250 ∧
      read c.cpu 13 = (p+32) ∧
      C3.load c (p+32) 4 = some 0x42011522 ∧
      C3.load c (p+36) 4 = some o := by
  have ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8⟩ := layout
  let b1 := get b 1 0x42010f7e (p+28) 4 0x42010ba2
  have h1 : Path b b1 := by
    apply go pt .byte 2 (.lw 1 2 28) (by decide +kernel) (by decide +kernel)
    exact loadFour (shiftAddr (v := p) in2 (by omega) (by omega) (by omega))
      saved (by rw [pt.site]; decide)
  have v1 : read b1.cpu 1 = 0x42010f7e := rfl
  let b2 := reg b1 2 (p+32) 0x42010ba4
  have h2 : Path b1 b2 := by
    apply go (show Point b1 0x42010ba2 from ⟨rfl,pt.ready⟩) .byte 2 (.addi 2 2 (32)) (by decide +kernel) (by decide +kernel)
    exact EmonRestartCall.inc pt.clean (shiftAddr (v := p) in2 (by omega) (by omega) (by omega)) rfl
  have v2 : read b2.cpu 2 = (p+32) := by change mask (mask (p+32)) = _; exact twice (by omega)
  let b3 := atPC b2 0x42010f7e
  have h3 : Path b2 b3 := by
    apply go (show Point b2 0x42010ba4 from ⟨rfl,pt.ready⟩) .byte 2 (.jalr 0 1 (0)) (by decide +kernel) (by decide +kernel)
    have dest : addr b2.cpu 1 (0) = 0x42010f7e := by unfold addr; rw [show read b2.cpu 1 = 0x42010f7e from v1]; decide +kernel
    simp only [C3.execute,C.execute,dest,C.jumpTo,show (0x42010f7e:Nat) &&& 0xfffffffe = 0x42010f7e by decide +kernel,show (0x42010f7e:Nat) % 2 = 0 by decide,ite_true,Option.map_some]; rfl
  let b4 := reg b3 15 0x42011000 0x42010f82
  have h4 : Path b3 b4 := by
    apply go (show Point b3 0x42010f7e from ⟨rfl,pt.ready⟩) .version 4 (.lui 15 0x42011) (by decide +kernel) (by decide +kernel)
    rfl
  have v4 : read b4.cpu 15 = 0x42011000 := rfl
  let b5 := reg b4 15 0x42011522 0x42010f86
  have h5 : Path b4 b5 := by
    apply go (show Point b4 0x42010f82 from ⟨rfl,pt.ready⟩) .version 4 (.addi 15 15 (1314)) (by decide +kernel) (by decide +kernel)
    exact plus (shiftAddr (v := 0x42011000) v4 (by omega) (by omega) (by omega)) rfl
  have v5 : read b5.cpu 15 = 0x42011522 := rfl
  let b6 := reg b5 13 (p+32) 0x42010f88
  have h6 : Path b5 b6 := by
    apply go (show Point b5 0x42010f86 from ⟨rfl,pt.ready⟩) .version 2 (.add 13 0 2) (by decide +kernel) (by decide +kernel)
    exact moveReg pt.clean v2 rfl
  have v6 : read b6.cpu 13 = (p+32) := by change mask (mask (p+32)) = _; exact twice (by omega)
  let b7 := reg b6 12 250 0x42010f8c
  have h7 : Path b6 b7 := by
    apply go (show Point b6 0x42010f88 from ⟨rfl,pt.ready⟩) .version 4 (.addi 12 0 250) (by decide +kernel) (by decide +kernel)
    rfl
  have v7 : read b7.cpu 12 = 250 := rfl
  let b8 := reg b7 11 1 0x42010f8e
  have h8 : Path b7 b8 := by
    apply go (show Point b7 0x42010f8c from ⟨rfl,pt.ready⟩) .version 2 (.addi 11 0 1) (by decide +kernel) (by decide +kernel)
    exact EmonRestartCall.li pt.clean rfl (by decide)
  have v8 : read b8.cpu 11 = 1 := rfl
  let b9 := reg b8 10 o 0x42010f90
  have h9 : Path b8 b9 := by
    apply go (show Point b8 0x42010f8e from ⟨rfl,pt.ready⟩) .version 2 (.add 10 0 8) (by decide +kernel) (by decide +kernel)
    exact moveReg pt.clean in8 rfl
  have v9 : read b9.cpu 10 = o := by change mask (mask o) = _; exact twice (by omega)
  let b10 := put b9 (p+32) 4 0x42011522 0x42010f92
  have h10 : Path b9 b10 := by
    apply go (show Point b9 0x42010f90 from ⟨rfl,pt.ready⟩) .version 2 (.sw 2 15 0) (by decide +kernel) (by decide +kernel)
    exact storeFour (shiftAddr (v := (p+32)) v2 (by omega) (by omega) (by omega)) v5 (by omega) (mem.word 32 (by decide) (by decide)) rfl
  have m10 : Memory b10 p o u := stable (b := b9) layout (mem.same rfl rfl) (by omega)
  let b11 := put b10 (p+36) 4 o 0x42010f94
  have h11 : Path b10 b11 := by
    apply go (show Point b10 0x42010f92 from ⟨rfl,pt.ready⟩) .version 2 (.sw 2 8 4) (by decide +kernel) (by decide +kernel)
    exact storeFour (shiftAddr (v := (p+32)) v2 (by omega) (by omega) (by omega)) in8 (by omega) (mem.word 36 (by decide) (by decide)) rfl
  have m11 : Memory b11 p o u := stable (b := b10) layout (m10.same rfl rfl) (by omega)
  let b12 := reg b11 1 0x42010f98 0x4200e8f4
  have h12 : Path b11 b12 := by
    apply go (show Point b11 0x42010f94 from ⟨rfl,pt.ready⟩) .version 4 (.jal 1 (-9888)) (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.jumpTo,show b11.cpu.pc = 0x42010f94 from rfl,
      show unsigned (Int.ofNat 0x42010f94 + (-9888)) = 0x4200e8f4 by decide +kernel,
      show (0x4200e8f4:Nat) % 2 = 0 by decide,ite_true,Option.map_some]
    rfl
  exact ⟨b12,(.seq h1 (.seq h2 (.seq h3 (.seq h4 (.seq h5 (.seq h6 (.seq h7 (.seq h8 (.seq h9 (.seq h10 (.seq h11 h12))))))))))),
    ⟨rfl,pt.ready⟩,
    m11.same rfl rfl,
    v9,
    v8,
    v7,
    v6,
    ((outside b10 (p+36) 4 o 0x42010f94 (p+32) 4 (by omega)).trans
        (EmonRestartCPU.word (b := b9) (p := (p+32)) (v := 0x42011522) (pc := 0x42010f92) (mem.word 32 (by decide) (by decide)) (by change 0x42011522 < 4294967296; omega))),
    (EmonRestartCPU.word (b := b10) (p := (p+36)) (v := o) (pc := 0x42010f94) (mem.word 36 (by decide) (by decide)) (by change o < 4294967296; omega))⟩

end EmonTimer
