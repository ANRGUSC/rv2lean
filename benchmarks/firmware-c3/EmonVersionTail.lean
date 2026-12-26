import EmonLoopFrame
import EmonDispatch

/-!
The rest of loop() after an increasing MSG count has been stored. The linked
handler returns, parse_version_line_ is called on the same line and rejects
it, the cursor passes the last received byte, and loop() restores its
caller's registers and returns. Lines of at most 12 bytes leave the version
parser at its length test. Longer lines fail the comparison with the version
prefix at the first byte. Both cases are proved from the assembled line.
-/
namespace EmonVersionTail
open RV2Lean Machine.RiscV EmonStreamWindows EmonRestartCPU EmonRestartCall EmonRestartDigits
open EmonLoopFrame EmonDispatch
open EmonBinary (obj uart line)
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option Elab.async false

local elab "kernel_refl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_,_,rhs) := (← g.getType).eq? | throwError "expected an equality"
  g.assign (← Lean.Meta.mkEqRefl rhs)
  Lean.Elab.Tactic.replaceMainGoal []

/-- Registers the calling convention preserves, except the return address. -/
def Callee (r : Reg) := r ∈ ([2,8,9,18,19,20,21,22,23,24,25,26,27] : List Reg)

/-- The first word of "  - Version:" in DROM. -/
def Prefix (b : C3.Board) := C3.load b 0x3c0c3028 4 = some 0x202d2020

private theorem lowByte (a b c d : Nat) (h : a < 256) :
    (a + (b*256 + (c*65536 + d*16777216)))%256 = a := by omega

private theorem narrow {b : C3.Board} {p : Nat} (map : C3.mapped b p 4 false = true) : C3.mapped b p 1 false = true := by
  simp only [C3.mapped,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at map ⊢
  obtain ⟨_,d,hd,⟨⟨lo,hi⟩,wrap⟩,w⟩ := map
  exact ⟨by simp [Nat.mod_one],d,hd,⟨⟨lo,by omega⟩,wrap⟩,w⟩
private theorem split4 {b : C3.Board} {p w : Nat} (whole : C3.load b p 4 = some w) :
  ∃ x0 x1 x2 x3 : Byte, C3.mapped b p 4 false = true ∧ C3.byteAt b p = some x0 ∧ w = x0.val + (x1.val*256 + (x2.val*65536+x3.val*16777216)) := by
  have h := whole
  simp only [C3.load,Option.bind_eq_bind,guard] at h
  split at h
  · rename_i map
    simp only [Option.pure_def,Option.bind_some,show List.range 4 = [0,1,2,3] from rfl,
      List.mapM_cons,List.mapM_nil,Nat.add_zero] at h
    cases e0 : C3.byteAt b p with
    | none => simp [e0] at h
    | some x0 =>
      cases e1 : C3.byteAt b (p+1) with
      | none => simp [e0,e1] at h
      | some x1 =>
        cases e2 : C3.byteAt b (p+2) with
        | none => simp [e0,e1,e2] at h
        | some x2 =>
          cases e3 : C3.byteAt b (p+3) with
          | none => simp [e0,e1,e2,e3] at h
          | some x3 =>
            refine ⟨x0,x1,x2,x3,map,rfl,?_⟩
            have same (x : Byte) : C3.tx x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
            have all := FirmwareBytes.four (w:=x0.val) (x:=x1.val) (y:=x2.val) (z:=x3.val) map (by
              intro i n hn
              match i with
              | 0 => obtain rfl := Option.some.inj hn; rw [same]; exact e0
              | 1 => obtain rfl := Option.some.inj hn; rw [same]; exact e1
              | 2 => obtain rfl := Option.some.inj hn; rw [same]; exact e2
              | 3 => obtain rfl := Option.some.inj hn; rw [same]; exact e3
              | i+4 => simp at hn)
            rw [Nat.mod_eq_of_lt x0.isLt,Nat.mod_eq_of_lt x1.isLt,Nat.mod_eq_of_lt x2.isLt,
              Nat.mod_eq_of_lt x3.isLt] at all
            exact Option.some.inj (whole.symm.trans all)
  · simp [failure] at h
/-- A mapped word also gives its first byte. -/
theorem firstByte {b : C3.Board} {p w : Nat} (h : C3.load b p 4 = some w) :
    C3.load b p 1 = some (w%256) := by
  obtain ⟨x0,x1,x2,x3,map,e0,rfl⟩ := split4 h
  rw [lowByte _ _ _ _ x0.isLt]
  simp [C3.load,narrow map,e0,guard,show List.range 1 = [0] from rfl]

private theorem opened {α : Type} {x : Option State} {f : State → α} {v : α}
    (h : x.map f = some v) : ∃ s, x = some s ∧ f s = v := by
  cases x with
  | none => simp at h
  | some s => exact ⟨s,rfl,Option.some.inj h⟩

private theorem twiceRead (s : State) (r : Reg) : mask (read s r) = read s r := by
  unfold Machine.RiscV.read; split
  · rfl
  · exact Nat.mod_mod _ _

/-- The arguments of the prefix comparison, with any other register file. -/
private def compare (r : Reg → Nat) (e : List Event) (mem : List (Fin 256)) : State :=
  {pc := 0x420110ce, memory := mem, events := e, regs := fun i =>
    if i = 10 then line else if i = 11 then 0x3c0c3028 else if i = 12 then 12 else r i}

def word (json : Bool) := if json then 0x534d227b else 0x3a47534d

private def facts (json : Bool) : EmonOracle.Facts :=
  [(line,4,word json),(line,1,word json % 256),(0x3c0c3028,4,0x202d2020),(0x3c0c3028,1,0x20)]

private def view (s : State) :=
  (s.pc,s.halted,s.trap,([2,19,20,21,22,23,24,25,26,27] : List Reg).map (read s))

/-- The call to strncmp, its word test, its byte test and the taken branch. -/
private theorem mismatch (r e mem json) :
    (EmonOracle.steps [versionLine,EmonWindows.strncmp] (facts json) 25 (compare r e mem)).map view =
      some (0x42011166,false,(none:Option Nat),
        ([2,19,20,21,22,23,24,25,26,27] : List Reg).map fun i => mask (r i)) := by
  cases json <;> kernel_refl

private def kept : Slots := [(1,60),(8,56),(9,52),(18,48)]

structure Returned (b c : C3.Board) (top ra : Nat) : Prop where
  site : Point c ra
  around : Around top b c
  kept : ∀ r, Callee r → read c.cpu r = read b.cpu r

/-- parse_version_line_ on any line that starts with a MSG prefix. It returns
to its caller with every callee-saved register intact. The only writes are
in its own frame below the caller's stack pointer, so the component, the
line and the counter are unchanged. -/
theorem parserReturns {b : C3.Board} {top n ra : Nat} (s : Stack top) (json : Bool)
    (at' : Point b 0x420110ac) (sp : read b.cpu 2 = top) (a0 : read b.cpu 10 = obj)
    (a1 : read b.cpu 11 = line) (a2 : read b.cpu 12 = n)
    (link : read b.cpu 1 = ra) (low : ra < 2147483648) (even : ra%2 = 0)
    (head : C3.load b line 4 = some (word json)) (pre : Prefix b)
    (room : ∀ k, k ≤ 60 → k%4 = 0 → C3.mapped b (top-64+k) 4 true = true) :
    ∃ c, Trace b c ∧ Returned b c top ra := by
  have hi := s.below
  have lo := s.above
  have ok := at'.ready
  have clean := at'.clean
  have u : uart = 0x3fc952d8 := rfl
  have ln : line = 0x3fc94eb8 := rfl
  let x1 := reg b 15 12 0x420110ae
  have p1 : Trace b x1 := go at' .version 2 (.addi 15 0 12) (by decide +kernel) (by decide +kernel)
    (li clean (by rw [at'.site]; rfl) (by decide))
  let x2 := atPC x1 (if 12 ≥ n then 0x420111b8 else 0x420110b2)
  have r12 : read x1.cpu 12 = n := a2
  have p2 : Trace x1 x2 := by
    apply go (b:=x1) (pc:=0x420110ae) ⟨rfl,ok⟩ .version 4 (.bgeu 15 12 266)
      (by decide +kernel) (by decide +kernel)
    simp only [C3.execute,C.execute,C.choose,show read x1.cpu 15 = 12 from rfl,r12,branch,C.fall]
    simp only [x2]
    split <;> rfl
  by_cases short : 12 ≥ n
  · have e2 : x2 = atPC x1 0x420111b8 := by simp only [x2,ite_eq_left short]
    have p3 : Trace x2 (atPC x2 ra) := by
      rw [e2]
      exact go (b:=atPC x1 0x420111b8) (pc:=0x420111b8) ⟨rfl,ok⟩ .version 2 (.jalr 0 1 0)
        (by decide +kernel) (by decide +kernel) (jumpBack link low even)
    refine ⟨atPC x2 ra,.seq p1 (.seq p2 p3),⟨rfl,ok⟩,.same rfl rfl,?_⟩
    intro r hr
    change read x1.cpu r = _
    exact regKeep (by rintro rfl; revert hr; unfold Callee; decide)
  · have e2 : x2 = atPC x1 0x420110b2 := by simp only [x2,ite_eq_right short]
    rw [e2] at p2
    let y0 := atPC x1 0x420110b2
    let y1 := reg y0 2 (top-64) 0x420110b4
    let y2 := put y1 (top-64+56) 4 (read b.cpu 8) 0x420110b6
    let y3 := reg y2 8 line 0x420110b8
    let y4 := reg y3 11 0x3c0c3000 0x420110bc
    let y5 := put y4 (top-64+52) 4 (read b.cpu 9) 0x420110be
    let y6 := put y5 (top-64+48) 4 (read b.cpu 18) 0x420110c0
    let y7 := reg y6 9 obj 0x420110c2
    let y8 := reg y7 18 n 0x420110c4
    let y9 := reg y8 11 0x3c0c3028 0x420110c8
    let ya := reg y9 12 12 0x420110ca
    let yb := reg ya 10 line 0x420110cc
    let yc := put yb (top-64+60) 4 ra 0x420110ce
    have r2 : read y1.cpu 2 = top-64 := regRead (by decide) (by change top-64 < 4294967296; omega)
    have cell (k : Nat) (hk : k ≤ 60) (four : k%4 = 0) := room k hk four
    have q1 : Trace y0 y1 := go (b:=y0) (pc:=0x420110b2) ⟨rfl,ok⟩ .version 2 (.addi 2 2 (-64))
      (by decide +kernel) (by decide +kernel)
      (inc (b:=y0) clean (EmonTimer.shiftAddr (b:=y0) sp (by omega) (by omega) (by omega)) rfl)
    have q2 : Trace y1 y2 := go (b:=y1) (pc:=0x420110b4) ⟨rfl,ok⟩ .version 2 (.sw 2 8 56)
      (by decide +kernel) (by decide +kernel)
      (storeFour (slot (k:=56) r2 (by omega)) rfl (by omega) (cell 56 (by decide) rfl) rfl)
    have q3 : Trace y2 y3 := go (b:=y2) (pc:=0x420110b6) ⟨rfl,ok⟩ .version 2 (.add 8 0 11)
      (by decide +kernel) (by decide +kernel) (mv (b:=y2) clean a1 rfl)
    have q4 : Trace y3 y4 := go (b:=y3) (pc:=0x420110b8) ⟨rfl,ok⟩ .version 4 (.lui 11 0x3c0c3)
      (by decide +kernel) (by decide +kernel) rfl
    have q5 : Trace y4 y5 := go (b:=y4) (pc:=0x420110bc) ⟨rfl,ok⟩ .version 2 (.sw 2 9 52)
      (by decide +kernel) (by decide +kernel)
      (storeFour (slot (k:=52) (b:=y4) r2 (by omega)) rfl (by omega) (cell 52 (by decide) rfl) rfl)
    have q6 : Trace y5 y6 := go (b:=y5) (pc:=0x420110be) ⟨rfl,ok⟩ .version 2 (.sw 2 18 48)
      (by decide +kernel) (by decide +kernel)
      (storeFour (slot (k:=48) (b:=y5) r2 (by omega)) rfl (by omega) (cell 48 (by decide) rfl) rfl)
    have q7 : Trace y6 y7 := go (b:=y6) (pc:=0x420110c0) ⟨rfl,ok⟩ .version 2 (.add 9 0 10)
      (by decide +kernel) (by decide +kernel) (mv (b:=y6) clean a0 rfl)
    have q8 : Trace y7 y8 := go (b:=y7) (pc:=0x420110c2) ⟨rfl,ok⟩ .version 2 (.add 18 0 12)
      (by decide +kernel) (by decide +kernel) (mv (b:=y7) clean a2 rfl)
    have q9 : Trace y8 y9 := go (b:=y8) (pc:=0x420110c4) ⟨rfl,ok⟩ .version 4 (.addi 11 11 40)
      (by decide +kernel) (by decide +kernel)
      (EmonTimer.plus (b:=y8) (EmonTimer.shiftAddr (b:=y8) (v:=0x3c0c3000) rfl
        (by decide) (by decide) (by decide)) rfl)
    have qa : Trace y9 ya := go (b:=y9) (pc:=0x420110c8) ⟨rfl,ok⟩ .version 2 (.add 12 0 15)
      (by decide +kernel) (by decide +kernel) (mv (b:=y9) clean rfl rfl)
    have qb : Trace ya yb := go (b:=ya) (pc:=0x420110ca) ⟨rfl,ok⟩ .version 2 (.add 10 0 8)
      (by decide +kernel) (by decide +kernel) (mv (b:=ya) clean rfl rfl)
    have qc : Trace yb yc := go (b:=yb) (pc:=0x420110cc) ⟨rfl,ok⟩ .version 2 (.sw 2 1 60)
      (by decide +kernel) (by decide +kernel)
      (storeFour (slot (k:=60) (b:=yb) r2 (by omega)) link (by omega) (cell 60 (by decide) rfl) rfl)
    have prologue := Trace.seq q1 (.seq q2 (.seq q3 (.seq q4 (.seq q5 (.seq q6 (.seq q7
      (.seq q8 (.seq q9 (.seq qa (.seq qb qc))))))))))
    -- The frame's four stores leave every other address alone.
    have s60 (q k : Nat) (h : q+k ≤ top-64+60 ∨ top-64+60+4 ≤ q) : C3.load yc q k = C3.load y6 q k :=
      away (b:=yb) h
    have s48 (q k : Nat) (h : q+k ≤ top-64+48 ∨ top-64+48+4 ≤ q) : C3.load y6 q k = C3.load y5 q k :=
      away (b:=y5) h
    have s52 (q k : Nat) (h : q+k ≤ top-64+52 ∨ top-64+52+4 ≤ q) : C3.load y5 q k = C3.load y2 q k :=
      away (b:=y4) h
    have s56 (q k : Nat) (h : q+k ≤ top-64+56 ∨ top-64+56+4 ≤ q) : C3.load y2 q k = C3.load b q k :=
      away (b:=y1) h
    have outside (q k : Nat) (h : q+k ≤ top-64 ∨ top ≤ q) : C3.load yc q k = C3.load b q k :=
      (s60 _ _ (by omega)).trans ((s48 _ _ (by omega)).trans
        ((s52 _ _ (by omega)).trans (s56 _ _ (by omega))))
    have readBack : ∀ x ∈ kept, read b.cpu x.1 < modulus ∧
        C3.load yc (top-64+x.2) 4 = some (read b.cpu x.1) := by
      intro x hx
      refine ⟨small b _,?_⟩
      simp only [kept,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · rw [link]
        exact EmonRestartCPU.word (b:=yb) (pc:=0x420110ce) (cell 60 (by decide) rfl)
          (by change _ < 4294967296; omega)
      · exact (s60 _ _ (by omega)).trans ((s48 _ _ (by omega)).trans ((s52 _ _ (by omega)).trans
          (EmonRestartCPU.word (b:=y1) (pc:=0x420110b6) (cell 56 (by decide) rfl) (small b 8))))
      · exact (s60 _ _ (by omega)).trans ((s48 _ _ (by omega)).trans
          (EmonRestartCPU.word (b:=y4) (pc:=0x420110be) (cell 52 (by decide) rfl) (small b 9)))
      · exact (s60 _ _ (by omega)).trans
          (EmonRestartCPU.word (b:=y5) (pc:=0x420110c0) (cell 48 (by decide) rfl) (small b 18))
    have known : EmonOracle.Holds yc (facts json) := by
      have l4 := (outside line 4 (by omega)).trans head
      have p4 := (outside 0x3c0c3028 4 (by omega)).trans pre
      intro p k v mem
      simp only [facts,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
      rcases mem with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · exact l4
      · exact firstByte l4
      · exact p4
      · exact firstByte p4
    have live : yc.cpu.halted = false ∧ yc.cpu.trap = none := by
      have : EmonRestartCPU.live yc := ok
      simpa [EmonRestartCPU.live] using this
    have start : EmonOracle.Agree yc.cpu
        (compare (fun i => read yc.cpu i) yc.cpu.events yc.cpu.memory) := by
      refine ⟨rfl,live.1,live.2,fun r => ?_⟩
      change _ = if r = 0 then 0 else mask (if r = 10 then line else if r = 11 then 0x3c0c3028 else
        if r = 12 then 12 else read yc.cpu r)
      by_cases e0 : r = 0
      · subst e0; rfl
      rw [ite_eq_right e0]
      by_cases e10 : r = 10
      · subst e10; rfl
      rw [ite_eq_right e10]
      by_cases e11 : r = 11
      · subst e11; rfl
      rw [ite_eq_right e11]
      by_cases e12 : r = 12
      · subst e12; rfl
      rw [ite_eq_right e12]
      exact (twiceRead _ _).symm
    obtain ⟨t,run,seen⟩ := opened
      (mismatch (fun i => read yc.cpu i) yc.cpu.events yc.cpu.memory json)
    obtain ⟨z,qz,after⟩ := steps_sound (fun im him => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at him
      rcases him with rfl|rfl
      · exact .version
      · exact .handler .cmp) start known run
    simp only [view,Prod.mk.injEq] at seen
    obtain ⟨pcz,haltz,trapz,regsz⟩ := seen
    have g := after.agree
    have same (r : Reg) (h : r ∈ ([2,19,20,21,22,23,24,25,26,27] : List Reg)) :
        read z.cpu r = read yc.cpu r :=
      (g.regs r).trans ((List.map_inj_left.mp regsz r h).trans (twiceRead _ _))
    have loads (q k : Nat) : C3.load z q k = C3.load yc q k :=
      EmonRestartReading.equalLoad after.regions after.writes q k
    have ptz : Point z 0x42011166 :=
      ⟨g.pc.trans pcz,by simp [EmonRestartCPU.live,g.halted,g.trap,haltz,trapz]⟩
    have spz : read z.cpu 2 = top-64 := (same 2 (by decide)).trans r2
    obtain ⟨v,qv,ptv,back⟩ := reload .version (p:=top-64) (fun r => read b.cpu r) kept
      (by decide +kernel) ptz spz (fun x hx => by
        have : x.2 ≤ 60 := by revert hx; revert x; decide
        omega)
      (fun x hx => ⟨(readBack x hx).1,(loads _ _).trans (readBack x hx).2⟩)
    have spv : read v.cpu 2 = top-64 := (back.others 2 (by decide)).trans spz
    let w := reg v 2 top 0x42011170
    have qw : Trace v w := go ptv .version 2 (.addi 2 2 64) (by decide +kernel) (by decide +kernel)
      (inc ptv.clean ((slot (k:=64) spv (by omega)).trans (by omega)) (by rw [ptv.site]; rfl))
    have linkw : read w.cpu 1 = ra :=
      (regKeep (by decide)).trans ((back.loaded (1,60) (by decide)).trans link)
    have qr : Trace w (atPC w ra) := go (b:=w) (pc:=0x42011170) ⟨rfl,ptv.ready⟩ .version 2
      (.jalr 0 1 0) (by decide +kernel) (by decide +kernel) (jumpBack linkw low even)
    refine ⟨atPC w ra,.seq p1 (.seq p2 (.seq prologue (.seq qz (.seq qv (.seq qw qr))))),
      ⟨rfl,ptv.ready⟩,⟨back.regions.trans after.regions,?_⟩,?_⟩
    · intro q k out
      exact (EmonRestartReading.equalLoad back.regions back.writes q k).trans
        ((loads q k).trans (outside q k (by omega)))
    · intro r hr
      by_cases e2 : r = 2
      · subst e2
        exact (regRead (by decide) (by change top < 4294967296; omega) : read w.cpu 2 = top).trans sp.symm
      · refine (regKeep (Ne.symm e2) : read w.cpu r = _).trans ?_
        by_cases saved : ∃ x ∈ kept, x.1 = r
        · obtain ⟨x,hx,rfl⟩ := saved
          exact back.loaded x hx
        · refine (back.others r (fun x hx eq => saved ⟨x,hx,eq⟩)).trans ?_
          have mem : r ∈ ([19,20,21,22,23,24,25,26,27] : List Reg) := by
            revert saved e2 hr; unfold Callee; revert r; decide
          refine (same r (List.mem_cons_of_mem _ mem)).trans ?_
          have : ∀ q ∈ ([19,20,21,22,23,24,25,26,27] : List Reg),
              q ≠ 15 ∧ q ≠ 2 ∧ q ≠ 8 ∧ q ≠ 11 ∧ q ≠ 9 ∧ q ≠ 18 ∧ q ≠ 12 ∧ q ≠ 10 := by decide
          obtain ⟨n15,n2,n8,n11,n9,n18,n12,n10⟩ := this r mem
          exact (regKeep (b:=ya) (pc:=0x420110cc) n10.symm).trans
            ((regKeep (b:=y9) (pc:=0x420110ca) n12.symm).trans
            ((regKeep (b:=y8) (pc:=0x420110c8) n11.symm).trans
            ((regKeep (b:=y7) (pc:=0x420110c4) n18.symm).trans
            ((regKeep (b:=y6) (pc:=0x420110c2) n9.symm).trans
            ((regKeep (b:=y3) (pc:=0x420110bc) n11.symm).trans
            ((regKeep (b:=y2) (pc:=0x420110b8) n8.symm).trans
            ((regKeep (b:=y0) (pc:=0x420110b4) n2.symm).trans
            (regKeep (b:=b) (pc:=0x420110ae) n15.symm))))))))

/-- The handler's successful store through its epilogue. Every register the
loop uses is the one it held at dispatch. -/
theorem handlerBack {d c : C3.Board} {top : Nat} (s : Stack top) (saved : Saved d c top)
    (at' : Point c 0x4201105e) (sp : read c.cpu 2 = top-32) :
    ∃ e, Trace c e ∧ Point e 0x42011334 ∧ e.regions = c.regions ∧ e.writes = c.writes ∧
      read e.cpu 2 = top ∧ read e.cpu 8 = read d.cpu 8 ∧ read e.cpu 9 = read d.cpu 9 ∧
      read e.cpu 18 = read d.cpu 18 ∧ ∀ r, Untouched r → read e.cpu r = read c.cpu r := by
  have hi := s.below
  have lo := s.above
  let x := atPC c 0x42011066
  have p1 : Trace c x := go at' .stored 2 (.jal 0 8) (by decide +kernel) (by decide +kernel) (by
    simp only [C3.execute,C.execute,C.jumpTo,at'.site,
      show unsigned (Int.ofNat 0x4201105e + 8) = 0x42011066 by decide +kernel,
      show (0x42011066:Nat) % 2 = 0 by decide,ite_true,Option.map_some]
    rfl)
  let val : Reg → Nat := fun r => if r = 1 then 0x42011334 else read d.cpu r
  obtain ⟨v,p2,ptv,back⟩ := reload .epilogue (p:=top-32) val [(1,28),(8,24),(9,20),(18,16)]
    (b:=x) (pc:=0x42011066) (by decide +kernel) ⟨rfl,at'.ready⟩ sp
    (fun x hx => by
      have : x.2 ≤ 28 := by revert hx; revert x; decide
      omega)
    (fun x hx => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · exact ⟨(by decide : 0x42011334 < modulus),saved.link⟩
      · exact ⟨small d 8,saved.component⟩
      · exact ⟨small d 9,saved.length⟩
      · exact ⟨small d 18,saved.cursor⟩)
  have spv : read v.cpu 2 = top-32 := (back.others 2 (by decide)).trans sp
  let w := reg v 2 top 0x42011070
  have p3 : Trace v w := go ptv .epilogue 2 (.addi 2 2 32) (by decide +kernel) (by decide +kernel)
    (inc ptv.clean ((slot (k:=32) spv (by omega)).trans (by omega)) (by rw [ptv.site]; rfl))
  have linkw : read w.cpu 1 = 0x42011334 := (regKeep (by decide)).trans (back.loaded (1,28) (by decide))
  have p4 : Trace w (atPC w 0x42011334) := go (b:=w) (pc:=0x42011070) ⟨rfl,ptv.ready⟩ .epilogue 2
    (.jalr 0 1 0) (by decide +kernel) (by decide +kernel) (jumpBack linkw (by decide) (by decide))
  refine ⟨atPC w 0x42011334,.seq p1 (.seq p2 (.seq p3 p4)),⟨rfl,ptv.ready⟩,back.regions,back.writes,
    (regRead (by decide) (by change top < 4294967296; omega) : read w.cpu 2 = top),
    (regKeep (by decide) : read w.cpu 8 = _).trans (back.loaded (8,24) (by decide)),
    (regKeep (by decide) : read w.cpu 9 = _).trans (back.loaded (9,20) (by decide)),
    (regKeep (by decide) : read w.cpu 18 = _).trans (back.loaded (18,16) (by decide)),?_⟩
  intro r hr
  have ne : ∀ r, Untouched r → (2:Reg) ≠ r ∧ ∀ x ∈ ([(1,28),(8,24),(9,20),(18,16)] : Slots), x.1 ≠ r := by
    unfold Untouched; decide
  exact (regKeep (ne r hr).1 : read w.cpu r = _).trans (back.others r (ne r hr).2)

/-- The three argument moves and the call to parse_version_line_. -/
theorem versionCall {b : C3.Board} {n : Nat} (at' : Point b 0x42011334) (base : read b.cpu 8 = obj)
    (len : read b.cpu 9 = n) (ptr : read b.cpu 19 = line) :
    ∃ c, Trace b c ∧ Point c 0x420110ac ∧ c.regions = b.regions ∧ c.writes = b.writes ∧
      read c.cpu 1 = 0x4201133e ∧ read c.cpu 10 = obj ∧ read c.cpu 11 = line ∧ read c.cpu 12 = n ∧
      ∀ r, Callee r → read c.cpu r = read b.cpu r := by
  have ok := at'.ready
  have clean := at'.clean
  have nsmall : n < modulus := len ▸ small b 9
  let k := reg b 12 n 0x42011336
  let m := reg k 11 line 0x42011338
  let p := reg m 10 obj 0x4201133a
  let d := reg p 1 0x4201133e 0x420110ac
  have p1 : Trace b k := go at' .after 2 (.add 12 0 9) (by decide +kernel) (by decide +kernel)
    (mv clean len (by rw [at'.site]; rfl))
  have p2 : Trace k m := go (b:=k) (pc:=0x42011336) ⟨rfl,ok⟩ .after 2 (.add 11 0 19)
    (by decide +kernel) (by decide +kernel) (mv (b:=k) clean ptr rfl)
  have p3 : Trace m p := go (b:=m) (pc:=0x42011338) ⟨rfl,ok⟩ .after 2 (.add 10 0 8)
    (by decide +kernel) (by decide +kernel) (mv (b:=m) clean base rfl)
  have p4 : Trace p d := go (b:=p) (pc:=0x4201133a) ⟨rfl,ok⟩ .after 4 (.jal 1 (-654))
    (by decide +kernel) (by decide +kernel) (by
      simp only [C3.execute,C.execute,C.jumpTo,show p.cpu.pc = 0x4201133a from rfl,
        show unsigned (Int.ofNat 0x4201133a + (-654)) = 0x420110ac by decide +kernel,
        show (0x420110ac:Nat) % 2 = 0 by decide,ite_true,Option.map_some]
      rfl)
  refine ⟨d,.seq p1 (.seq p2 (.seq p3 p4)),⟨rfl,ok⟩,rfl,rfl,rfl,rfl,rfl,
    (regRead (by decide) nsmall : read k.cpu 12 = n),?_⟩
  intro r hr
  have ne : ∀ r, Callee r → (12:Reg) ≠ r ∧ (11:Reg) ≠ r ∧ (10:Reg) ≠ r ∧ (1:Reg) ≠ r := by
    unfold Callee; decide
  obtain ⟨a,b',c,e⟩ := ne r hr
  exact (regKeep (b:=p) (pc:=0x420110ac) e).trans ((regKeep (b:=m) (pc:=0x4201133a) c).trans
    ((regKeep (b:=k) (pc:=0x42011338) b').trans (regKeep (b:=b) (pc:=0x42011336) a)))

private theorem increment {v : Nat} (h : v+1 < modulus) : unsigned (signed32 v + 1) = v+1 := by
  change v+1 < 4294967296 at h
  change (((if v%4294967296 < 2147483648 then ((v%4294967296 : Nat) : Int)
    else ((v%4294967296 : Nat) : Int) - 4294967296) + 1) % 4294967296).toNat = _
  split <;> omega

/-- The cursor passes the last byte of the last chunk. Both end tests are
taken and control reaches the loop's epilogue. -/
theorem lastByte {b : C3.Board} (at' : Point b 0x4201133e)
    (cursor : read b.cpu 18+1 = read b.cpu 21) (pending : read b.cpu 20 = 0) :
    ∃ c, Trace b c ∧ Point c 0x420111e2 ∧ c.regions = b.regions ∧ c.writes = b.writes ∧
      ∀ r, r ≠ 18 → read c.cpu r = read b.cpu r := by
  have ok := at'.ready
  have fits : read b.cpu 18+1 < modulus := cursor ▸ small b 21
  let x := reg b 18 (read b.cpu 18+1) 0x42011340
  let y := atPC x 0x42011298
  let z := atPC y 0x42011272
  let w := atPC z 0x420111e2
  have p1 : Trace b x := go at' .next 2 (.addi 18 18 1) (by decide +kernel) (by decide +kernel)
    (inc at'.clean (by unfold addr; exact increment fits) (by rw [at'.site]; rfl))
  have p2 : Trace x y := go (b:=x) (pc:=0x42011340) ⟨rfl,ok⟩ .next 2 (.jal 0 (-168))
    (by decide +kernel) (by decide +kernel) (by
      simp only [C3.execute,C.execute,C.jumpTo,show x.cpu.pc = 0x42011340 from rfl,
        show unsigned (Int.ofNat 0x42011340 + (-168)) = 0x42011298 by decide +kernel,
        show (0x42011298:Nat) % 2 = 0 by decide,ite_true,Option.map_some]
      rfl)
  have p3 : Trace y z := by
    apply go (b:=y) (pc:=0x42011298) ⟨rfl,ok⟩ .count 4 (.beq 18 21 (-38))
      (by decide +kernel) (by decide +kernel)
    have eq : read y.cpu 18 = read y.cpu 21 :=
      (regRead (b:=b) (pc:=0x42011340) (by decide) fits).trans
        (cursor.trans (regKeep (d:=18) (by decide) : read x.cpu 21 = _).symm)
    simp only [C3.execute,C.execute,C.choose,ite_eq_left eq,branch,Option.map_some,
      show y.cpu.pc = 0x42011298 from rfl,
      show unsigned (Int.ofNat 0x42011298 + (-38)) = 0x42011272 by decide +kernel]
    rfl
  have p4 : Trace z w := by
    apply go (b:=z) (pc:=0x42011272) ⟨rfl,ok⟩ .count 4 (.beq 20 0 (-144))
      (by decide +kernel) (by decide +kernel)
    have eq : read z.cpu 20 = read z.cpu 0 := ((regKeep (d:=18) (by decide) : read x.cpu 20 = _).trans pending).trans rfl
    simp only [C3.execute,C.execute,C.choose,ite_eq_left eq,branch,Option.map_some,
      show z.cpu.pc = 0x42011272 from rfl,
      show unsigned (Int.ofNat 0x42011272 + (-144)) = 0x420111e2 by decide +kernel]
    rfl
  exact ⟨w,.seq p1 (.seq p2 (.seq p3 p4)),⟨rfl,ok⟩,rfl,rfl,
    fun r hr => regKeep (b:=b) (pc:=0x42011340) (Ne.symm hr)⟩

/-- The twelve registers saved by loop(), at their offsets above its 64-byte
read array. The caller's stack pointer is top+112. -/
def loopSlots : Slots := [(1,108),(8,104),(9,100),(18,96),(19,92),(20,88),(21,84),(22,80),(23,76),
  (24,72),(25,68),(26,64)]

/-- The saved words, for any caller's register values. -/
def Held (b : C3.Board) (top : Nat) (val : Reg → Nat) : Prop :=
  ∀ x ∈ loopSlots, val x.1 < modulus ∧ C3.load b (top+x.2) 4 = some (val x.1)

/-- The loop's epilogue returns to its caller. -/
theorem leave {b : C3.Board} {top : Nat} (val : Reg → Nat) (high : top+112 < 0x60000000)
    (at' : Point b 0x420111e2) (sp : read b.cpu 2 = top) (held : Held b top val)
    (low : val 1 < 2147483648) (even : val 1%2 = 0) :
    ∃ c, Trace b c ∧ Point c (val 1) ∧ c.regions = b.regions ∧ c.writes = b.writes ∧
      read c.cpu 2 = top+112 ∧ read c.cpu 27 = read b.cpu 27 ∧
      ∀ x ∈ loopSlots, read c.cpu x.1 = val x.1 := by
  obtain ⟨v,p2,ptv,back⟩ := reload .body (p:=top) val loopSlots (by decide +kernel) at' sp
    (fun x hx => by
      have : x.2 ≤ 108 := by revert hx; revert x; decide
      omega) held
  have spv : read v.cpu 2 = top := (back.others 2 (by decide)).trans sp
  let w := reg v 2 (top+112) 0x420111fc
  have p3 : Trace v w := go ptv .body 2 (.addi 2 2 112) (by decide +kernel) (by decide +kernel)
    (inc ptv.clean (slot (k:=112) spv (by omega)) (by rw [ptv.site]; rfl))
  have linkw : read w.cpu 1 = val 1 := (regKeep (by decide)).trans (back.loaded (1,108) (by decide))
  have p4 : Trace w (atPC w (val 1)) := go (b:=w) (pc:=0x420111fc) ⟨rfl,ptv.ready⟩ .body 2
    (.jalr 0 1 0) (by decide +kernel) (by decide +kernel) (jumpBack linkw low even)
  refine ⟨atPC w (val 1),.seq p2 (.seq p3 p4),⟨rfl,ptv.ready⟩,back.regions,back.writes,
    (regRead (by decide) (by change top+112 < 4294967296; omega) : read w.cpu 2 = top+112),
    (regKeep (by decide) : read w.cpu 27 = _).trans (back.others 27 (by decide)),?_⟩
  intro x hx
  have ne : ∀ x ∈ loopSlots, (2:Reg) ≠ x.1 := by decide
  exact (regKeep (ne x hx) : read w.cpu x.1 = _).trans (back.loaded x hx)

/-- From the counter store to the loop's epilogue. The board d is the one at
dispatch, where the assembled line has n bytes and x18 points at its LF in
the last chunk of the report. Only handler scratch below top is written. -/
theorem throughTail {d c : C3.Board} {top n : Nat} (s : Stack top) (json : Bool)
    (saved : Saved d c top) (at' : Point c 0x4201105e) (sp : read c.cpu 2 = top-32)
    (keep : ∀ r, Untouched r → read c.cpu r = read d.cpu r)
    (base : read d.cpu 8 = obj) (len : read d.cpu 9 = n) (ptr : read d.cpu 19 = line)
    (cursor : read d.cpu 18+1 = read d.cpu 21) (pending : read d.cpu 20 = 0)
    (head : C3.load c line 4 = some (word json)) (pre : Prefix c)
    (room : ∀ k, k ≤ 60 → k%4 = 0 → C3.mapped c (top-64+k) 4 true = true) :
    ∃ e, Trace c e ∧ Point e 0x420111e2 ∧ Around top c e ∧ read e.cpu 2 = top ∧
      read e.cpu 27 = read d.cpu 27 := by
  obtain ⟨x,p1,ptx,rx,wx,x2,x8,x9,x18,xk⟩ := handlerBack s saved at' sp
  have same (r : Reg) (h : Untouched r) : read x.cpu r = read d.cpu r := (xk r h).trans (keep r h)
  obtain ⟨y,p2,pty,ry,wy,y1,y10,y11,y12,yk⟩ := versionCall ptx (x8.trans base) (x9.trans len)
    ((same 19 (by unfold Untouched; decide)).trans ptr)
  have rcy : y.regions = c.regions := ry.trans rx
  have loads (q k : Nat) : C3.load y q k = C3.load c q k :=
    EmonRestartReading.equalLoad rcy (wy.trans wx) q k
  obtain ⟨z,p3,back⟩ := parserReturns s json pty ((yk 2 (by unfold Callee; decide)).trans x2) y10 y11 y12
    y1 (by decide) (by decide) ((loads _ _).trans head) ((loads _ _).trans pre)
    (fun k hk four => (mappedSame rcy _ _ _).trans (room k hk four))
  have zx (r : Reg) (h : Callee r) : read z.cpu r = read x.cpu r := (back.kept r h).trans (yk r h)
  have z18 : read z.cpu 18 = read d.cpu 18 := (zx 18 (by unfold Callee; decide)).trans x18
  have z20 : read z.cpu 20 = 0 := (zx 20 (by unfold Callee; decide)).trans
    ((same 20 (by unfold Untouched; decide)).trans pending)
  have z21 : read z.cpu 21 = read d.cpu 21 := (zx 21 (by unfold Callee; decide)).trans
    (same 21 (by unfold Untouched; decide))
  obtain ⟨w,p4,ptw,rw',ww,wk⟩ := lastByte back.site (by rw [z18,z21]; exact cursor) z20
  refine ⟨w,.seq p1 (.seq p2 (.seq p3 p4)),ptw,
    (Around.same rcy (wy.trans wx)).trans (back.around.trans (.same rw' ww)),?_,?_⟩
  · exact (wk 2 (by decide)).trans ((zx 2 (by unfold Callee; decide)).trans x2)
  · exact (wk 27 (by decide)).trans ((zx 27 (by unfold Callee; decide)).trans
      (same 27 (by unfold Untouched; decide)))

#print axioms parserReturns
#print axioms throughTail
#print axioms leave
end EmonVersionTail
