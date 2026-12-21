import GatewayContentAllocate

/-!
Transfer from allocator return to linked _S_copy. The allocator supplies
a fresh buffer and must restore the stack and callee-saved registers.
The same two length words identified at the call site are read here.
-/
namespace GatewayContentHandoff
open Machine.RiscV RV2Lean GatewayQueueLocal GatewayContent.Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

structure Returned (b : C3.Board) (sp slot ptr source len : Nat) : Prop where
  pc : b.cpu.pc = 0x420371f6
  live : GatewayFIFO.ready b
  stack : read b.cpu 2 = sp+16
  receiver : read b.cpu 8 = slot
  data : read b.cpu 18 = source
  heap : read b.cpu 10 = ptr
  size : C3.load b (sp+28) 4 = some len
  capacity : C3.load b (sp+44) 4 = some len
  firstWrite : C3.mapped b slot 4 true = true
  capacityWrite : C3.mapped b (slot+8) 4 true = true
  stackBound : sp+44 < modulus
  slotBound : slot+12 ≤ 0x60000000
  addressable : ptr+len+1 ≤ modulus
  sourceBound : source+len < modulus
  fresh : source+len ≤ slot ∨ slot+12 ≤ source
  heapSize : 15 < len

/-- Install the heap pointer and capacity, then enter the real transfer
routine with the destination address, original source address and size.
All source bytes remain unchanged across these stores. -/
theorem enterCopy {b : C3.Board} {sp slot ptr source len : Nat}
    (h : Returned b sp slot ptr source len) :
    ∃ out, C3Segments.run [copyCtor] b (List.replicate 6 .run) = some out ∧
      out.cpu.pc = copyOne.entry ∧ read out.cpu 1 = 0x42037204 ∧
      read out.cpu 10 = ptr ∧ read out.cpu 11 = source ∧ read out.cpu 12 = len ∧
      read out.cpu 9 = len ∧ C3.load out slot 4 = some ptr ∧
      C3.load out (slot+8) 4 = some len ∧
      GatewayPayload.readBytes out source len = GatewayPayload.readBytes b source len ∧
      (∀ a n, a+n ≤ slot ∨ slot+12 ≤ a → C3.load out a n = C3.load b a n) := by
  have spBound := h.stackBound
  have srcBound := h.sourceBound
  have ptrBound := h.addressable
  have limit := h.slotBound
  have room : slot+12 < modulus := by change slot+12 < 4294967296; omega
  have lenBound : len < modulus := by omega
  let b1 := ld b 9 len (sp+44) 0x420371f8
  have s1 : C3Segments.step [copyCtor] b .run = some b1 := by
    rw [stepAt copyCtor b 0x420371f6 2 (.lw 9 2 28) h.pc h.live
      (by decide +kernel) (by decide +kernel)]
    exact loadStep b 9 2 28 len (sp+44) _ (address 28 h.stack spBound) h.capacity
      (by rw [h.pc]; decide +kernel)
  let b2 := ld b1 12 len (sp+28) 0x420371fa
  have s2 : C3Segments.step [copyCtor] b1 .run = some b2 := by
    rw [stepAt copyCtor b1 0x420371f8 2 (.lw 12 2 12) rfl h.live
      (by decide +kernel) (by decide +kernel)]
    exact loadStep b1 12 2 12 len (sp+28) _ (address 12 h.stack (by omega)) h.size rfl
  let b3 := st b2 slot 4 ptr 0x420371fc
  have s3 : C3Segments.step [copyCtor] b2 .run = some b3 := by
    rw [stepAt copyCtor b2 0x420371fa 2 (.sw 8 10 0) rfl h.live
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b2 8 10 0 ptr slot _ 4 2 (address 0 h.receiver (by omega))
      h.heap (by omega) h.firstWrite rfl
  let b4 := st b3 (slot+8) 4 len 0x420371fe
  have s4 : C3Segments.step [copyCtor] b3 .run = some b4 := by
    rw [stepAt copyCtor b3 0x420371fc 2 (.sw 8 9 8) rfl h.live
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b3 8 9 8 len (slot+8) _ 4 2 (address 8 h.receiver (by omega))
      (twice lenBound) (by omega) h.capacityWrite rfl
  let b5 := wr b4 11 source 0x42037200
  have s5 : C3Segments.step [copyCtor] b4 .run = some b5 := by
    rw [stepAt copyCtor b4 0x420371fe 2 (.add 11 0 18) rfl h.live
      (by decide +kernel) (by decide +kernel)]
    have src : read b4.cpu 18 = source := h.data
    exact addR b4 11 0 18 source _ h.live (by rw [src]; exact Nat.zero_add _) rfl
  let out := wr b5 1 0x42037204 copyOne.entry
  have s6 : C3Segments.step [copyCtor] b5 .run = some out := by
    rw [stepAt copyCtor b5 0x42037200 4 (.jal 1 (-111080)) rfl h.live
      (by decide +kernel) (by decide +kernel)]
    have target : unsigned (Int.ofNat b5.cpu.pc + (-111080)) = copyOne.entry := by
      change unsigned (Int.ofNat 0x42037200 + (-111080)) = _
      decide +kernel
    have aligned : copyOne.entry % 2 = 0 := by decide
    simp only [C3.execute,C.execute,C.jumpTo,target,aligned,↓reduceIte,Option.map_some]
    rfl
  have hold (a n : Nat) (sep : a+n ≤ slot ∨ slot+12 ≤ a) :
      C3.load out a n = C3.load b a n := by
    change C3.load b4 a n = _
    unfold b4
    rw [away _ _ _ _ _ _ _ (by omega)]
    unfold b3
    rw [away _ _ _ _ _ _ _ (by omega)]
    rfl
  have hp : C3.load out slot 4 = some ptr := by
    change C3.load b4 slot 4 = _
    unfold b4
    rw [away _ _ _ _ _ _ _ (by omega)]
    exact GatewayPopCommit.loadWord (b := b2) (out := b3) rfl rfl h.firstWrite (by omega)
  have hl : C3.load out (slot+8) 4 = some len :=
    GatewayPopCommit.loadWord (b := b3) (out := b4) rfl rfl h.capacityWrite lenBound
  refine ⟨out,?_,rfl,rfl,h.heap,twice (v := source) (by omega),twice lenBound,twice lenBound,
    hp,hl,?_,hold⟩
  · change C3Segments.run [copyCtor] b [.run,.run,.run,.run,.run,.run] = _
    simp only [C3Segments.run,Option.bind_eq_bind,Option.bind_some,s1,s2,s3,s4,s5,s6]
  · apply sameMap
    intro i mem
    have idx := List.mem_range.mp mem
    have sep := h.fresh
    exact hold (source+i) 1 (by omega)

/-- Explicit interface for an allocator returning to its own link. It
may mutate unrelated memory. The two still-live stack words and source
bytes must survive. The allocation must be fresh and addressable. -/
structure Allocation (call ret : C3.Board) (sp slot ptr source len : Nat) : Prop where
  pc : ret.cpu.pc = read call.cpu 1
  live : GatewayFIFO.ready ret
  stack : read ret.cpu 2 = read call.cpu 2
  saved : GatewayContentAllocate.Stable call ret
  value : read ret.cpu 10 = ptr
  size : C3.load ret (sp+28) 4 = C3.load call (sp+28) 4
  capacity : C3.load ret (sp+44) 4 = C3.load call (sp+44) 4
  data : ∀ i, i < len → C3.load ret (source+i) 1 = C3.load call (source+i) 1
  firstWrite : C3.mapped ret slot 4 true = true
  capacityWrite : C3.mapped ret (slot+8) 4 true = true
  addressable : ptr+len+1 ≤ modulus
  freshSlot : ptr+len < slot ∨ slot+24 ≤ ptr
  freshSource : ptr+len < source ∨ source+len ≤ ptr
  writable : ∀ i, i ≤ len → C3.mapped ret (ptr+i) 1 true = true

/-- The allocator ABI follows from the constructor's compiled decision.
For every conforming return, the linked transfer receives the same source
and length, the returned destination and its matching pointer/capacity.
No buffer contents or restored size words are prescribed as postconditions
of the constructor itself. This theorem ends at the _S_copy entry. -/
theorem heapTransfer {b : C3.Board} {sp slot source len : Nat}
    (h : GatewayContentAllocate.Constructor b sp len) (large : 15 < len)
    (receiver : read b.cpu 8 = slot) (src : read b.cpu 18 = source)
    (slotRAM : slot+12 ≤ 0x60000000) (srcRoom : source+len < modulus)
    (slotSeparate : source+len ≤ slot ∨ slot+12 ≤ source)
    (stackSeparate : source+len ≤ sp+12 ∨ sp+32 ≤ source) :
    ∃ mid call, C3Segments.run [copyCtor] b (List.replicate 5 .run) = some mid ∧
      C3Segments.run [GatewayContentHeap.create] mid (List.replicate 12 .run) = some call ∧
      GatewayContentHeap.allocatorABI call = (0x42133694,len+1,0x420371f6,sp+16) ∧
      ∀ ret ptr, Allocation call ret sp slot ptr source len →
        ∃ out, C3Segments.run [copyCtor] ret (List.replicate 6 .run) = some out ∧
          out.cpu.pc = copyOne.entry ∧ read out.cpu 1 = 0x42037204 ∧
          read out.cpu 10 = ptr ∧ read out.cpu 11 = source ∧ read out.cpu 12 = len ∧
          read out.cpu 9 = len ∧ C3.load out slot 4 = some ptr ∧
          C3.load out (slot+8) 4 = some len ∧
          GatewayPayload.readBytes out source len = GatewayPayload.readBytes b source len := by
  obtain ⟨mid,call,first,next,abi,size,cap,stable,frame⟩ :=
    GatewayContentAllocate.heapRequest h large
  refine ⟨mid,call,first,next,abi,?_⟩
  intro ret ptr alloc
  simp only [GatewayContentHeap.allocatorABI,Prod.mk.injEq] at abi
  have bound : sp+44 < modulus := by
    have := h.ram
    change sp+44 < 4294967296
    omega
  have pre : Returned ret sp slot ptr source len :=
    ⟨alloc.pc.trans abi.2.2.1,alloc.live,alloc.stack.trans abi.2.2.2,
      alloc.saved.1.trans (stable.1.trans receiver),
      alloc.saved.2.trans (stable.2.trans src),alloc.value,alloc.size.trans size,
      alloc.capacity.trans cap,alloc.firstWrite,alloc.capacityWrite,bound,slotRAM,
      alloc.addressable,srcRoom,slotSeparate,large⟩
  obtain ⟨out,run,pc,link,d,s,n,c,p,k,data,_⟩ := enterCopy pre
  refine ⟨out,run,pc,link,d,s,n,c,p,k,data.trans ?_⟩
  apply sameMap
  intro i hi
  have idx := List.mem_range.mp hi
  exact (alloc.data i idx).trans (frame (source+i) 1 (by omega))

#print axioms enterCopy
#print axioms heapTransfer
end GatewayContentHandoff
