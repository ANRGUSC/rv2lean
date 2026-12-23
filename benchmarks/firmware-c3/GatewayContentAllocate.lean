import GatewayContentHeap

/-!
Entry to _M_create from the heap arm of the string copy constructor.
The live call has old capacity zero, a pointer to the stack word holding
the requested size, and a concrete link to the constructor. The result
is a call of operator new, with the capacity plus one in a0. Allocation
and the ownership of the returned buffer are beyond this window.
-/
namespace GatewayContentAllocate
open Machine.RiscV RV2Lean GatewayQueueLocal GatewayContent.Steps GatewayContentHeap
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private theorem signed (n : Nat) (h : n < 2147483648) : signed32 n = n := by
  change (if n % 4294967296 < 2147483648 then ((n % 4294967296 : Nat) : Int)
    else ((n % 4294967296 : Nat) : Int) - 4294967296) = _
  rw [Nat.mod_eq_of_lt (show n < 4294967296 by omega), ite_eq_left h]

private theorem up (b : C3.Board) (pc : Nat) (d : Int) (toPC : Nat) (i : Reg)
    (index : 0 ≤ signed32 (read b.cpu i)) (site : b.cpu.pc = pc)
    (target : unsigned (Int.ofNat pc + d) = toPC) :
    C3.execute b 4 (.bge i 0 d) = some {b with cpu := {b.cpu with pc := toPC}} := by
  have taken : signed32 (read b.cpu i) ≥ signed32 (read b.cpu 0) := index
  simp only [C3.execute, C.execute, C.choose, taken, ↓reduceIte, branch, site, target,
    Option.map_some]

private theorem down (b : C3.Board) (p pc : Nat)
    (live : GatewayFIFO.ready b) (stack : read b.cpu 2 = p+16)
    (bound : p+16 < 2147483648) (advance : mask (b.cpu.pc+2) = pc) :
    C3.execute b 2 (.addi 2 2 (-16)) = some (wr b 2 p pc) := by
  refine addI _ _ _ _ _ _ live ?_ advance
  unfold addr
  rw [stack,signed _ bound]
  change (((((p+16 : Nat) : Int) + (-16)) % 4294967296).toNat : Nat) = p
  omega

structure Entry (b : C3.Board) (sp len : Nat) : Prop where
  ready : GatewayFIFO.ready b
  pc : b.cpu.pc = create.entry
  stack : read b.cpu 2 = sp+16
  link : read b.cpu 1 = 0x420371f6
  size : read b.cpu 10 = sp+44
  word : C3.load b (sp+44) 4 = some len
  old : read b.cpu 11 = 0
  writable : C3.mapped b (sp+12) 4 true = true
  ram : sp+48 ≤ 0x60000000
  heapSize : 15 < len
  fits : len+1 < 2147483648

/-- The receiver and its source data pointer are callee-saved. -/
def Stable (b out : C3.Board) :=
  read out.cpu 8 = read b.cpu 8 ∧ read out.cpu 18 = read b.cpu 18

theorem Stable.trans {b m e} (h : Stable b m) (g : Stable m e) : Stable b e :=
  ⟨g.1.trans h.1,g.2.trans h.2⟩

private theorem capacity {b : C3.Board} {sp len : Nat} (e : Entry b sp len) :
    ∃ out, C3Segments.run [create] b (List.replicate 7 .run) = some out ∧
      out.cpu.pc = 0x420367c6 ∧ GatewayFIFO.ready out ∧
      read out.cpu 2 = sp ∧ read out.cpu 15 = len ∧
      C3.load out (sp+12) 4 = some 0x420371f6 ∧
      Stable b out ∧
      (∀ a n, a+n ≤ sp+12 ∨ sp+16 ≤ a → C3.load out a n = C3.load b a n) := by
  have room := e.ram
  have small := e.fits
  have stackBound : sp+44 < modulus := by change sp+44 < 4294967296; omega
  have lenBound : len < modulus := by change len < 4294967296; omega
  let b1 := ld b 15 len (sp+44) 0x4203678a
  have s1 : C3Segments.step [create] b .run = some b1 := by
    rw [stepAt create b 0x42036788 2 (.lw 15 10 0) e.pc e.ready
      (by decide +kernel) (by decide +kernel)]
    exact loadStep b 15 10 0 len (sp+44) _ (address 0 e.size stackBound) e.word
      (by rw [e.pc]; decide +kernel)
  let b2 := wr b1 2 sp 0x4203678c
  have s2 : C3Segments.step [create] b1 .run = some b2 := by
    rw [stepAt create b1 0x4203678a 2 (.addi 2 2 (-16)) rfl e.ready
      (by decide +kernel) (by decide +kernel)]
    exact down b1 sp _ e.ready e.stack (by omega) rfl
  have spReg : read b2.cpu 2 = sp := twice (by omega)
  let b3 := st b2 (sp+12) 4 0x420371f6 0x4203678e
  have s3 : C3Segments.step [create] b2 .run = some b3 := by
    rw [stepAt create b2 0x4203678c 2 (.sw 2 1 12) rfl e.ready
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b2 2 1 12 0x420371f6 (sp+12) _ 4 2
      (address 12 spReg (by omega)) e.link (by omega) e.writable rfl
  have size : read b3.cpu 15 = len := twice lenBound
  let b4 := {b3 with cpu := {b3.cpu with pc := 0x4203679e}}
  have s4 : C3Segments.step [create] b3 .run = some b4 := by
    rw [stepAt create b3 0x4203678e 4 (.bge 15 0 16) rfl e.ready
      (by decide +kernel) (by decide +kernel)]
    exact up b3 0x4203678e 16 _ 15
      (by rw [size,signed len (by omega)]; omega) rfl (by decide +kernel)
  let b5 := {b4 with cpu := {b4.cpu with pc := 0x420367a2}}
  have s5 : C3Segments.step [create] b4 .run = some b5 := by
    rw [stepAt create b4 0x4203679e 4 (.bgeu 11 15 40) rfl e.ready
      (by decide +kernel) (by decide +kernel)]
    have nt : ¬ read b4.cpu 11 ≥ read b4.cpu 15 := by
      have a : read b4.cpu 11 = 0 := e.old
      have d : read b4.cpu 15 = len := size
      have := e.heapSize
      rw [a,d]
      change ¬ len ≤ (0 : Nat)
      omega
    simp only [C3.execute,C.execute,C.choose,ite_eq_right nt]
    rfl
  let b6 := wr b5 11 0 0x420367a4
  have s6 : C3Segments.step [create] b5 .run = some b6 := by
    rw [stepAt create b5 0x420367a2 2 (.slli 11 11 1) rfl e.ready
      (by decide +kernel) (by decide +kernel)]
    have a : read b5.cpu 11 = 0 := e.old
    have tr : b5.cpu.trap = none := clean e.ready
    simp only [C3.execute,C.execute,Machine.RiscV.exec,a,C.data,Machine.RiscV.next]
    change (some (if b5.cpu.trap.isSome then _ else _)).map _ = _
    rw [tr]
    rfl
  let out := {b6 with cpu := {b6.cpu with pc := 0x420367c6}}
  have s7 : C3Segments.step [create] b6 .run = some out := by
    rw [stepAt create b6 0x420367a4 4 (.bgeu 15 11 34) rfl e.ready
      (by decide +kernel) (by decide +kernel)]
    have ge : read b6.cpu 15 ≥ read b6.cpu 11 := Nat.zero_le _
    simp only [C3.execute,C.execute,C.choose,ite_eq_left ge]
    rfl
  have reload : C3.load b3 (sp+12) 4 = some 0x420371f6 :=
    GatewayPopCommit.loadWord (b := b2) (out := b3) rfl rfl e.writable (by decide)
  refine ⟨out,?_,rfl,e.ready,spReg,size,reload,⟨rfl,rfl⟩,?_⟩
  · change C3Segments.run [create] b [.run,.run,.run,.run,.run,.run,.run] = _
    simp only [C3Segments.run, Option.bind_eq_bind, Option.bind_some,s1,s2,s3,s4,s5,s6,s7]
  · intro a n sep
    exact away b2 (sp+12) 4 0x420371f6 0x4203678e a n (by omega)

private theorem invoke {b : C3.Board} {sp len : Nat}
    (site : b.cpu.pc = 0x420367c6) (live : GatewayFIFO.ready b)
    (stack : read b.cpu 2 = sp) (size : read b.cpu 15 = len)
    (link : C3.load b (sp+12) 4 = some 0x420371f6)
    (bound : sp+48 < modulus) (small : len+1 < 2147483648) :
    ∃ out, C3Segments.run [create] b (List.replicate 5 .run) = some out ∧
      allocatorABI out = (0x42133694,len+1,0x420371f6,sp+16) ∧
      Stable b out ∧
      (∀ a n, C3.load out a n = C3.load b a n) := by
  have fit : len+1 < modulus := by change len+1 < 4294967296; omega
  let b1 := wr b 10 (len+1) 0x420367ca
  have s1 : C3Segments.step [create] b .run = some b1 := by
    rw [stepAt create b 0x420367c6 4 (.addi 10 15 1) site live
      (by decide +kernel) (by decide +kernel)]
    have inc : unsigned (signed32 len + 1) = len+1 := unsignedAdd len 1 fit
    simp only [C3.execute,C.execute,Machine.RiscV.exec,size,inc]
    change some (wr b 10 (len+1) (mask (b.cpu.pc+4))) = _
    rw [site]
    rfl
  let b2 := {b1 with cpu := {b1.cpu with pc := 0x420367b2}}
  have s2 : C3Segments.step [create] b1 .run = some b2 := by
    rw [stepAt create b1 0x420367ca 4 (.bge 10 0 (-24)) rfl live
      (by decide +kernel) (by decide +kernel)]
    have a : read b1.cpu 10 = len+1 := twice fit
    exact up b1 0x420367ca (-24) _ 10
      (by rw [a,signed _ small]; omega) rfl (by decide +kernel)
  let b3 := ld b2 1 0x420371f6 (sp+12) 0x420367b4
  have s3 : C3Segments.step [create] b2 .run = some b3 := by
    rw [stepAt create b2 0x420367b2 2 (.lw 1 2 12) rfl live
      (by decide +kernel) (by decide +kernel)]
    exact loadStep b2 1 2 12 0x420371f6 (sp+12) _ (address 12 stack (by omega)) link rfl
  let b4 := wr b3 2 (sp+16) 0x420367b6
  have s4 : C3Segments.step [create] b3 .run = some b4 := by
    rw [stepAt create b3 0x420367b4 2 (.addi 2 2 16) rfl live
      (by decide +kernel) (by decide +kernel)]
    exact addI b3 2 2 16 (sp+16) _ live (address 16 stack (by omega)) rfl
  let out := {b4 with cpu := {b4.cpu with pc := 0x42133694}}
  have s5 : C3Segments.step [create] b4 .run = some out := by
    rw [stepAt create b4 0x420367b6 4 (.jal 0 1035998) rfl live
      (by decide +kernel) (by decide +kernel)]
    have target : unsigned (Int.ofNat b4.cpu.pc + 1035998) = 0x42133694 := by
      change unsigned (Int.ofNat 0x420367b6 + 1035998) = _
      decide +kernel
    simp only [C3.execute,C.execute,C.jumpTo,target]
    rfl
  refine ⟨out,?_,?_,⟨rfl,rfl⟩,fun _ _ => rfl⟩
  · change C3Segments.run [create] b [.run,.run,.run,.run,.run] = _
    simp only [C3Segments.run, Option.bind_eq_bind, Option.bind_some,s1,s2,s3,s4,s5]
  · have bytes : read out.cpu 10 = len+1 := twice fit
    have spAfter : read out.cpu 2 = sp+16 := twice (by omega)
    unfold allocatorABI
    rw [bytes, spAfter]
    rfl

/-- Allocation size and return link for any addressable positive heap
record after the constructor selects the allocating arm. -/
theorem sizeAndLink {b : C3.Board} {sp len : Nat} (e : Entry b sp len) :
    ∃ out, C3Segments.run [create] b (List.replicate 12 .run) = some out ∧
      allocatorABI out = (0x42133694,len+1,0x420371f6,sp+16) ∧
      C3.load out (sp+44) 4 = some len ∧
      Stable b out ∧
      (∀ a n, a+n ≤ sp+12 ∨ sp+16 ≤ a → C3.load out a n = C3.load b a n) := by
  obtain ⟨mid,r,pc,live,stk,size,link,left,frame⟩ := capacity e
  have bound : sp+48 < modulus := by
    have := e.ram
    change sp+48 < 4294967296
    omega
  obtain ⟨out,r',abi,right,pureStep⟩ := invoke pc live stk size link bound e.fits
  have same (a n : Nat) (away : a+n ≤ sp+12 ∨ sp+16 ≤ a) :
      C3.load out a n = C3.load b a n := (pureStep a n).trans (frame a n away)
  exact ⟨out,C3Segments.sequence _ _ _ _ _ _ r r',abi,
    (same (sp+44) 4 (by omega)).trans e.word,left.trans right,same⟩

/-- The compiled choice between inline bytes and an allocator call.
The argument is the length read from the source object, in a2. -/
theorem branchChoice {b : C3.Board} {len : Nat}
    (pc : b.cpu.pc = 0x420371e8) (live : GatewayFIFO.ready b)
    (threshold : read b.cpu 15 = 15) (length : read b.cpu 12 = len) :
    C3Segments.step [copyCtor] b .run =
      some {b with cpu := {b.cpu with pc := if len ≤ 15 then 0x420371fe else 0x420371ec}} := by
  rw [stepAt copyCtor b 0x420371e8 4 (.bgeu 15 12 22) pc live
    (by decide +kernel) (by decide +kernel)]
  simp only [C3.execute,C.execute,C.choose,threshold,length]
  change (some (if len ≤ 15 then branch b.cpu 22 else C.fall 4 b.cpu)).map _ = _
  split <;> simp only [branch,C.fall,pc,Option.map_some] <;> rfl

structure Constructor (b : C3.Board) (sp len : Nat) : Prop where
  ready : GatewayFIFO.ready b
  pc : b.cpu.pc = 0x420371e8
  stack : read b.cpu 2 = sp+16
  length : read b.cpu 12 = len
  threshold : read b.cpu 15 = 15
  word : C3.load b (sp+44) 4 = some len
  localWrite : C3.mapped b (sp+28) 4 true = true
  linkWrite : C3.mapped b (sp+12) 4 true = true
  ram : sp+48 ≤ 0x60000000
  fits : len+1 < 2147483648

private theorem createEntry {b : C3.Board} {sp len : Nat}
    (h : Constructor b sp len) (large : 15 < len) :
    ∃ mid, C3Segments.run [copyCtor] b (List.replicate 5 .run) = some mid ∧
      Entry mid sp len ∧ C3.load mid (sp+28) 4 = some len ∧
      Stable b mid ∧
      (∀ a n, a+n ≤ sp+28 ∨ sp+32 ≤ a → C3.load mid a n = C3.load b a n) := by
  have limit := h.ram
  have small := h.fits
  have bound : sp+44 < modulus := by change sp+44 < 4294967296; omega
  have lenBound : len < modulus := by change len < 4294967296; omega
  let b1 := {b with cpu := {b.cpu with pc := 0x420371ec}}
  have s1 : C3Segments.step [copyCtor] b .run = some b1 := by
    rw [branchChoice h.pc h.ready h.threshold h.length,ite_eq_right (Nat.not_le.mpr large)]
  let b2 := wr b1 11 0 0x420371ee
  have s2 : C3Segments.step [copyCtor] b1 .run = some b2 := by
    rw [stepAt copyCtor b1 0x420371ec 2 (.addi 11 0 0) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    exact addI b1 11 0 0 0 _ h.ready rfl rfl
  let b3 := wr b2 10 (sp+44) 0x420371f0
  have s3 : C3Segments.step [copyCtor] b2 .run = some b3 := by
    rw [stepAt copyCtor b2 0x420371ee 2 (.addi 10 2 28) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    exact addI b2 10 2 28 (sp+44) _ h.ready (address 28 h.stack bound) rfl
  let b4 := st b3 (sp+28) 4 len 0x420371f2
  have s4 : C3Segments.step [copyCtor] b3 .run = some b4 := by
    rw [stepAt copyCtor b3 0x420371f0 2 (.sw 2 12 12) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b3 2 12 12 len (sp+28) _ 4 2
      (address 12 h.stack (by omega)) h.length (by omega) h.localWrite rfl
  let mid := wr b4 1 0x420371f6 create.entry
  have s5 : C3Segments.step [copyCtor] b4 .run = some mid := by
    rw [stepAt copyCtor b4 0x420371f2 4 (.jal 1 (-2666)) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    have target : unsigned (Int.ofNat b4.cpu.pc + (-2666)) = create.entry := by
      change unsigned (Int.ofNat 0x420371f2 + (-2666)) = _
      decide +kernel
    have aligned : create.entry % 2 = 0 := by decide
    simp only [C3.execute,C.execute,C.jumpTo,target,aligned,↓reduceIte,Option.map_some]
    rfl
  have frame (a n : Nat) (away : a+n ≤ sp+28 ∨ sp+32 ≤ a) :
      C3.load mid a n = C3.load b a n :=
    GatewayContent.Steps.away b3 (sp+28) 4 len 0x420371f2 a n away
  refine ⟨mid,?_,⟨h.ready,rfl,h.stack,rfl,twice bound,
    (frame _ _ (by omega)).trans h.word,rfl,h.linkWrite,h.ram,large,h.fits⟩,
    GatewayPopCommit.loadWord (b := b3) (out := b4) rfl rfl h.localWrite lenBound,⟨rfl,rfl⟩,frame⟩
  change C3Segments.run [copyCtor] b [.run,.run,.run,.run,.run] = _
  simp only [C3Segments.run, Option.bind_eq_bind, Option.bind_some,s1,s2,s3,s4,s5]

/-- On the allocating arm the constructor reaches the allocator with the
exact requested size. Both stack words later reloaded by the constructor
still contain the original length. -/
theorem heapRequest {b : C3.Board} {sp len : Nat}
    (h : Constructor b sp len) (large : 15 < len) :
    ∃ mid out, C3Segments.run [copyCtor] b (List.replicate 5 .run) = some mid ∧
      C3Segments.run [create] mid (List.replicate 12 .run) = some out ∧
      allocatorABI out = (0x42133694,len+1,0x420371f6,sp+16) ∧
      C3.load out (sp+28) 4 = some len ∧ C3.load out (sp+44) 4 = some len ∧
      Stable b out ∧
      (∀ a n, a+n ≤ sp+12 ∨ sp+32 ≤ a → C3.load out a n = C3.load b a n) := by
  obtain ⟨mid,run,pre,saved,left,before⟩ := createEntry h large
  obtain ⟨out,done,args,word,right,after⟩ := sizeAndLink pre
  exact ⟨mid,out,run,done,args,(after _ _ (by omega)).trans saved,word,left.trans right,
    fun a n sep => (after a n (by omega)).trans (before a n (by omega))⟩

#print axioms sizeAndLink
#print axioms heapRequest
end GatewayContentAllocate
