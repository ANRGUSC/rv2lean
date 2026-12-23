import EmonContinuity

/-!
Continue on the board left by the first MSG observation. The EM-D return
sequence restores the saved words and calls parse_version_line_ at
0x420110ac. The continuation assumption begins there. It still includes
the version parser, the loop tail and any scheduling between reports.
-/
namespace EmonResume
open RV2Lean Machine.RiscV EmonStreamWindows EmonDispatch EmonContinuity
open EmonRestartCPU EmonRestartCall
open EmonBinary (obj uart)
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option Elab.async false

structure Handoff (c d : C3.Board) (top : Nat) : Prop where
  steps : ∃ x y, C3.step afterStore c .run = some x ∧
    C3.run handlerReturn x [.run,.run,.run,.run,.run,.run] = some y ∧
    C3.run afterHandler y [.run,.run,.run,.run] = some d
  target : Point d 0x420110ac
  link : read d.cpu 1 = 0x4201133e
  stack : read d.cpu 2 = top
  component : read d.cpu 8 = obj
  receiver : read d.cpu 10 = obj
  pointer : read d.cpu 11 = read c.cpu 19
  length : read d.cpu 12 = read d.cpu 9
  regions : d.regions = c.regions
  writes : d.writes = c.writes

private theorem small (b : C3.Board) (r : Reg) : read b.cpu r < modulus := by
  unfold Machine.RiscV.read; split
  · decide
  · exact Nat.mod_lt _ (by decide)

theorem handoff {b c : C3.Board} {top n : Nat}
    (s : Stack top) (h : Stored b c top n) :
    ∃ d, Handoff c d top ∧ C3.load d (obj+28) 4 = some n := by
  obtain ⟨base,saved,component⟩ := h.saved
  have low := s.above
  have high := s.below
  have ok := h.site.ready
  have clean := h.site.clean
  have ad {v : C3.Board} (r : read v.cpu 2 = top-32) (k : Nat) (hk : k ≤ 32) :
      addr v.cpu 2 k = top-32+k := stackAddr r (by omega) hk
  let x := atPC c 0x42011066
  let a := get x 1 0x42011334 (top-32+28) 4 0x42011068
  let u := get a 8 obj (top-32+24) 4 0x4201106a
  let v := get u 9 (read base.cpu 9) (top-32+20) 4 0x4201106c
  let w := get v 18 (read base.cpu 18) (top-32+16) 4 0x4201106e
  let z := reg w 2 top 0x42011070
  let y := atPC z 0x42011334
  let k := reg y 12 (read base.cpu 9) 0x42011336
  let m := reg k 11 (read c.cpu 19) 0x42011338
  let p := reg m 10 obj 0x4201133a
  let d := reg p 1 0x4201133e 0x420110ac
  have jump : C3.step afterStore c .run = some x := by
    rw [EmonStream.decoded afterStore c 0x4201105e 2 (.jal 0 8) h.site.site ok
      (by decide +kernel) (by decide +kernel)]
    simp only [C3.execute,C.execute,C.jumpTo,h.site.site,
      show unsigned (Int.ofNat 0x4201105e + 8) = 0x42011066 by decide +kernel,
      show (0x42011066:Nat) % 2 = 0 by decide,ite_true,Option.map_some]
    rfl
  have ra : C3.step handlerReturn x .run = some a := by
    rw [EmonStream.decoded handlerReturn x 0x42011066 2 (.lw 1 2 28) rfl ok
      (by decide +kernel) (by decide +kernel)]
    exact loadFour (ad (v:=x) h.stack 28 (by decide)) saved.link rfl
  have receiver : C3.step handlerReturn a .run = some u := by
    rw [EmonStream.decoded handlerReturn a 0x42011068 2 (.lw 8 2 24) rfl ok
      (by decide +kernel) (by decide +kernel)]
    have mem : C3.load c (top-32+24) 4 = some obj := by rw [← component]; exact saved.component
    exact loadFour (ad (v:=a) h.stack 24 (by decide)) mem rfl
  have len : C3.step handlerReturn u .run = some v := by
    rw [EmonStream.decoded handlerReturn u 0x4201106a 2 (.lw 9 2 20) rfl ok
      (by decide +kernel) (by decide +kernel)]
    exact loadFour (ad (v:=u) h.stack 20 (by decide)) saved.length rfl
  have cursor : C3.step handlerReturn v .run = some w := by
    rw [EmonStream.decoded handlerReturn v 0x4201106c 2 (.lw 18 2 16) rfl ok
      (by decide +kernel) (by decide +kernel)]
    exact loadFour (ad (v:=v) h.stack 16 (by decide)) saved.cursor rfl
  have sp : C3.step handlerReturn w .run = some z := by
    rw [EmonStream.decoded handlerReturn w 0x4201106e 2 (.addi 2 2 32) rfl ok
      (by decide +kernel) (by decide +kernel)]
    exact inc (b:=w) clean ((ad (v:=w) h.stack 32 (by decide)).trans (by omega)) rfl
  have ret : C3.step handlerReturn z .run = some y := by
    rw [EmonStream.decoded handlerReturn z 0x42011070 2 (.jalr 0 1 0) rfl ok
      (by decide +kernel) (by decide +kernel)]
    have link : read z.cpu 1 = 0x42011334 := rfl
    simp only [C3.execute,C.execute,C.jumpTo,addrZero link (by decide),
      show (0x42011334:Nat) &&& 0xfffffffe = 0x42011334 by decide +kernel,
      show (0x42011334:Nat) % 2 = 0 by decide,ite_true,Option.map_some]
    rfl
  have length : read v.cpu 9 = read base.cpu 9 := getRead (by decide) (small base 9)
  have arg2 : C3.step afterHandler y .run = some k := by
    rw [EmonStream.decoded afterHandler y 0x42011334 2 (.add 12 0 9) rfl ok
      (by decide +kernel) (by decide +kernel)]
    exact mv (b:=y) clean length rfl
  have arg1 : C3.step afterHandler k .run = some m := by
    rw [EmonStream.decoded afterHandler k 0x42011336 2 (.add 11 0 19) rfl ok
      (by decide +kernel) (by decide +kernel)]
    exact mv (b:=k) clean (show read k.cpu 19 = read c.cpu 19 from rfl) rfl
  have arg0 : C3.step afterHandler m .run = some p := by
    rw [EmonStream.decoded afterHandler m 0x42011338 2 (.add 10 0 8) rfl ok
      (by decide +kernel) (by decide +kernel)]
    exact mv (b:=m) clean (show read m.cpu 8 = obj from rfl) rfl
  have call : C3.step afterHandler p .run = some d := by
    rw [EmonStream.decoded afterHandler p 0x4201133a 4 (.jal 1 (-654)) rfl ok
      (by decide +kernel) (by decide +kernel)]
    simp only [C3.execute,C.execute,C.jumpTo,show p.cpu.pc = 0x4201133a from rfl,
      show unsigned (Int.ofNat 0x4201133a + (-654)) = 0x420110ac by decide +kernel,
      show (0x420110ac:Nat) % 2 = 0 by decide,ite_true,Option.map_some]
    rfl
  have restored : read z.cpu 2 = top := regRead (by decide) (by change top < 4294967296; omega)
  have pointer : read m.cpu 11 = read c.cpu 19 := regRead (by decide) (small c 19)
  refine ⟨d,⟨⟨x,y,jump,?_,?_⟩,⟨rfl,ok⟩,rfl,restored,rfl,rfl,pointer,rfl,rfl,rfl⟩,h.counter⟩
  · simp [C3.run,List.foldlM,ra,receiver,len,cursor,sp,ret]
  · simp [C3.run,List.foldlM,arg2,arg1,arg0,call]

theorem Handoff.resume {top c d e} (h : Handoff c d top) (tail : Resumes top d e) :
    Resumes top c e := by
  have same (p k : Nat) : C3.load d p k = C3.load c p k := by
    simp only [C3.load,C3.mapped,C3.byteAt,h.regions,h.writes]
  exact ⟨tail.site,tail.stack,tail.component,tail.regions.trans h.regions,
    fun p k lo hi => (tail.fields p k lo hi).trans (same p k),
    tail.cursor.trans (same _ _),tail.device.trans (same _ _),
    fun p k lo hi => (tail.constants p k lo hi).trans (same p k)⟩

open EmonStream EmonReceive
open EmonRestartLedger (digits decimal)
open EmonRestartPrefix (width)
open EmonTimer (Refresh)

/-- Use the shortened continuation in the full two-observation theorem. -/
theorem throughVersionCall {b : C3.Board} {top pending old : Nat} (env : Environment) (s : Stack top)
    (start : Poll b top pending) (quiet : C3.load b (obj+25) 1 = some 0)
    (previous : C3.load b (obj+28) 4 = some old)
    (j : Bool) (prior : List Nat) (batches : List (List Nat)) (last : List Nat)
    (word : ∀ xs ∈ batches, xs.length < modulus) (finalWord : last.length+1 < modulus)
    (valid : Eligible (batches.flatten ++ last))
    (text : payload (batches.flatten ++ last) = prefixBytes j ++ prior)
    (more : old < decimal (digits prior)) :
    ∃ d c v, Arrival env b batches last j d ∧ Path d c ∧ Stored b c top (decimal (digits prior)) ∧
      Handoff c v top ∧ C3.load v (obj+28) 4 = some (decimal (digits prior)) ∧
      ∀ e, Resumes top v e →
      ∀ (k : Bool) (bs : List Nat) (batches' : List (List Nat)) (last' : List Nat)
        (fits : width k + bs.length ≤ 1024),
        (∀ xs ∈ batches', xs.length < modulus) → last'.length+1 < modulus →
        Eligible (batches'.flatten ++ last') →
        payload (batches'.flatten ++ last') = prefixBytes k ++ bs →
        0 < decimal (digits bs) → decimal (digits bs) ≤ decimal (digits prior) →
        ∃ f, Arrival env e batches' last' k f ∧
          Refresh env.calls (layout s k bs fits) f uart (decimal (digits bs)) := by
  obtain ⟨d,c,arrive,path,stored,next⟩ := EmonContinuity.consecutive env s start quiet previous
    j prior batches last word finalWord valid text more
  obtain ⟨v,t,keep⟩ := handoff s stored
  exact ⟨d,c,v,arrive,path,stored,t,keep,fun e tail => next e (t.resume tail)⟩

#print axioms handoff
#print axioms throughVersionCall
end EmonResume
