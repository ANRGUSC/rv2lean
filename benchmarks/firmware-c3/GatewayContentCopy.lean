import GatewayContent

/-!
Exact linked string constructor windows. After the byte transfer has returned
the constructor stores the length, appends the null terminator, restores the
saved registers and returns to one of two queue commit sites. The length is
not restricted to inline capacity. The same proof applies after heap allocation.
-/
namespace GatewayContentCopy
open Machine.RiscV RV2Lean GatewayQueueLocal GatewayContent.Steps
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- Contract at return from _S_copy. This states no relationship between
bytes in the destination and an earlier producer input. -/
structure Copied (b : C3.Board) (slot ptr len : Nat) : Prop where
  site : b.cpu.pc = 0x42037204
  ready : GatewayFIFO.ready b
  dest : read b.cpu 8 = slot
  size : read b.cpu 9 = len
  pointer : C3.load b slot 4 = some ptr
  metadata : C3.mapped b (slot+4) 4 true = true
  writable : C3.mapped b (ptr+len) 1 true = true
  ramSlot : slot+8 ≤ 0x60000000
  ramData : ptr+len < 0x60000000
  apart : slot+8 ≤ ptr ∨ ptr+len < slot

def Outside (slot ptr len a n : Nat) :=
  (a+n ≤ slot+4 ∨ slot+8 ≤ a) ∧ (a+n ≤ ptr+len ∨ ptr+len+1 ≤ a)

private theorem terminator (b : C3.Board) (p pc : Nat)
    (ok : C3.mapped b p 1 true = true) :
    C3.load (st b p 1 0 pc) p 1 = some 0 := by
  have mapped : C3.mapped (st b p 1 0 pc) p 1 false = true := by
    simp [C3.mapped, st, List.any_eq_true] at ok ⊢
    obtain ⟨aligned,d,hd,hs,_⟩ := ok
    exact ⟨aligned,d,hd,hs⟩
  have byte : C3.byteAt (st b p 1 0 pc) p = some (C3.tx 0) := by
    simp [C3.byteAt, st, show List.range 1 = [0] from rfl]
  simp [C3.load, mapped, guard, show List.range 1 = [0] from rfl, byte, C3.tx]

theorem finish {b : C3.Board} {slot ptr len : Nat} (h : Copied b slot ptr len) :
    ∃ out, C3Segments.run [copyCtor] b (List.replicate 4 .run) = some out ∧
      out.cpu.pc = 0x4203720e ∧ GatewayFIFO.ready out ∧
      read out.cpu 2 = read b.cpu 2 ∧ out.regions = b.regions ∧
      C3.load out slot 4 = some ptr ∧ C3.load out (slot+4) 4 = some len ∧
      C3.load out (ptr+len) 1 = some 0 ∧
      GatewayPayload.payload out slot = GatewayPayload.readBytes b ptr len ∧
      (∀ a n, Outside slot ptr len a n → C3.load out a n = C3.load b a n) := by
  have data := h.ramData
  have dest := h.ramSlot
  have disjoint := h.apart
  have slotBound : slot+4 < modulus := by change slot+4 < 4294967296; omega
  have bound : ptr+len < modulus := by change ptr+len < 4294967296; omega
  let b1 := ld b 15 ptr slot 0x42037206
  have s1 : C3Segments.step [copyCtor] b .run = some b1 := by
    rw [stepAt copyCtor b 0x42037204 2 (.lw 15 8 0) h.site h.ready
      (by decide +kernel) (by decide +kernel)]
    exact loadStep b 15 8 0 ptr slot _ (address 0 h.dest (by omega)) h.pointer
      (by rw [h.site]; decide +kernel)
  let b2 := st b1 (slot+4) 4 len 0x42037208
  have s2 : C3Segments.step [copyCtor] b1 .run = some b2 := by
    rw [stepAt copyCtor b1 0x42037206 2 (.sw 8 9 4) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b1 8 9 4 len (slot+4) _ 4 2
      (address 4 h.dest slotBound) h.size (by omega) h.metadata rfl
  let b3 := wr b2 15 (ptr+len) 0x4203720a
  have s3 : C3Segments.step [copyCtor] b2 .run = some b3 := by
    rw [stepAt copyCtor b2 0x42037208 2 (.add 15 15 9) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    have a : read b2.cpu 15 = ptr := twice (by omega)
    have d : read b2.cpu 9 = len := h.size
    exact addR b2 15 15 9 (ptr+len) _ h.ready (by rw [a,d]) rfl
  let b4 := st b3 (ptr+len) 1 0 0x4203720e
  have s4 : C3Segments.step [copyCtor] b3 .run = some b4 := by
    rw [stepAt copyCtor b3 0x4203720a 4 (.sb 15 0 0) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    have a : read b3.cpu 15 = ptr+len := twice bound
    exact storeStep b3 15 0 0 0 (ptr+len) _ 1 4
      (address 0 a bound) rfl data h.writable rfl
  have run : C3Segments.run [copyCtor] b [.run,.run,.run,.run] = some b4 := by
    simp only [C3Segments.run, Option.bind_eq_bind, Option.bind_some, s1,s2,s3,s4]
  have hold (a n : Nat) (sep : Outside slot ptr len a n) :
      C3.load b4 a n = C3.load b a n := by
    unfold b4
    rw [away _ _ _ _ _ _ _ sep.2]
    change C3.load b2 _ _ = _
    unfold b2
    rw [away _ _ _ _ _ _ _ (by have := sep.1; omega)]
    rfl
  have hp : C3.load b4 slot 4 = some ptr :=
    (hold slot 4 (by unfold Outside; omega)).trans h.pointer
  have hl : C3.load b4 (slot+4) 4 = some len := by
    unfold b4
    rw [away _ _ _ _ _ _ _ (by omega)]
    exact GatewayPopCommit.loadWord (b := b1) (out := b2) rfl rfl h.metadata (by omega)
  have bytes : GatewayPayload.readBytes b4 ptr len = GatewayPayload.readBytes b ptr len := by
    apply sameMap
    intro i mem
    have := List.mem_range.mp mem
    exact hold (ptr+i) 1 (by unfold Outside; omega)
  refine ⟨b4,run,rfl,h.ready,rfl,rfl,hp,hl,terminator _ _ _ h.writable,?_,hold⟩
  simp [GatewayPayload.payload,hp,hl,bytes]

/-- The two return links correspond to the non-edge and block-edge calls. -/
structure Saved (b : C3.Board) (sp ra r8 r9 r18 : Nat) : Prop where
  stack : read b.cpu 2 = sp
  room : sp+48 < modulus
  link : ra = 0x4205555c ∨ ra = 0x4205278a
  raWord : C3.load b (sp+44) 4 = some ra
  r8Word : C3.load b (sp+40) 4 = some r8
  r9Word : C3.load b (sp+36) 4 = some r9
  r18Word : C3.load b (sp+32) 4 = some r18
  bounded : r8 < modulus ∧ r9 < modulus ∧ r18 < modulus

private theorem onward (b : C3.Board) (ra : Nat)
    (arg : read b.cpu 1 = ra) (link : ra = 0x4205555c ∨ ra = 0x4205278a) :
    C3.execute b 2 (.jalr 0 1 0) = some {b with cpu := {b.cpu with pc := ra}} := by
  have target : addr b.cpu 1 0 &&& 0xfffffffe = ra := by
    unfold addr
    rw [arg]
    rcases link with rfl | rfl <;> decide +kernel
  have aligned : ra % 2 = 0 := by rcases link with rfl | rfl <;> decide
  simp only [C3.execute,C.execute,C.jumpTo,target,aligned,↓reduceIte,Option.map_some]
  rfl

theorem restore {b : C3.Board} {sp ra r8 r9 r18 : Nat} (h : Saved b sp ra r8 r9 r18)
    (site : b.cpu.pc = 0x4203720e) (live : GatewayFIFO.ready b) :
    ∃ out, C3Segments.run [copyCtor] b (List.replicate 6 .run) = some out ∧
      out.cpu.pc = ra ∧ read out.cpu 2 = sp+48 ∧ read out.cpu 8 = r8 ∧
      read out.cpu 9 = r9 ∧ read out.cpu 18 = r18 ∧ GatewayFIFO.ready out ∧
      out.regions = b.regions ∧ out.writes = b.writes := by
  have bound := h.room
  have linkBound : ra < modulus := by rcases h.link with rfl|rfl <;> decide
  let b1 := ld b 1 ra (sp+44) 0x42037210
  have s1 : C3Segments.step [copyCtor] b .run = some b1 := by
    rw [stepAt copyCtor b 0x4203720e 2 (.lw 1 2 44) site live
      (by decide +kernel) (by decide +kernel)]
    exact loadStep b 1 2 44 ra (sp+44) _ (address 44 h.stack (by omega)) h.raWord
      (by rw [site]; decide +kernel)
  let b2 := ld b1 8 r8 (sp+40) 0x42037212
  have s2 : C3Segments.step [copyCtor] b1 .run = some b2 := by
    rw [stepAt copyCtor b1 0x42037210 2 (.lw 8 2 40) rfl live
      (by decide +kernel) (by decide +kernel)]
    exact loadStep b1 8 2 40 r8 (sp+40) _ (address 40 h.stack (by omega)) h.r8Word rfl
  let b3 := ld b2 9 r9 (sp+36) 0x42037214
  have s3 : C3Segments.step [copyCtor] b2 .run = some b3 := by
    rw [stepAt copyCtor b2 0x42037212 2 (.lw 9 2 36) rfl live
      (by decide +kernel) (by decide +kernel)]
    exact loadStep b2 9 2 36 r9 (sp+36) _ (address 36 h.stack (by omega)) h.r9Word rfl
  let b4 := ld b3 18 r18 (sp+32) 0x42037216
  have s4 : C3Segments.step [copyCtor] b3 .run = some b4 := by
    rw [stepAt copyCtor b3 0x42037214 2 (.lw 18 2 32) rfl live
      (by decide +kernel) (by decide +kernel)]
    exact loadStep b3 18 2 32 r18 (sp+32) _ (address 32 h.stack (by omega)) h.r18Word rfl
  let b5 := wr b4 2 (sp+48) 0x42037218
  have s5 : C3Segments.step [copyCtor] b4 .run = some b5 := by
    rw [stepAt copyCtor b4 0x42037216 2 (.addi 2 2 48) rfl live
      (by decide +kernel) (by decide +kernel)]
    exact addI b4 2 2 48 (sp+48) _ live (address 48 h.stack bound) rfl
  let out := {b5 with cpu := {b5.cpu with pc := ra}}
  have s6 : C3Segments.step [copyCtor] b5 .run = some out := by
    rw [stepAt copyCtor b5 0x42037218 2 (.jalr 0 1 0) rfl live
      (by decide +kernel) (by decide +kernel)]
    exact onward b5 ra (twice linkBound) h.link
  refine ⟨out,?_,rfl,twice bound,twice h.bounded.1,twice h.bounded.2.1,twice h.bounded.2.2,
    live,rfl,rfl⟩
  change C3Segments.run [copyCtor] b [.run,.run,.run,.run,.run,.run] = _
  simp only [C3Segments.run, Option.bind_eq_bind, Option.bind_some, s1,s2,s3,s4,s5,s6]

private theorem same {b out : C3.Board} (regions : out.regions = b.regions)
    (writes : out.writes = b.writes) (p n : Nat) :
    C3.load out p n = C3.load b p n := by
  simp only [C3.load,C3.mapped,C3.byteAt,regions,writes]
  rfl

/-- The constructor produces the actual length-delimited byte sequence at
either commit site. No post-call data, cursor or stack state is assumed. -/
theorem constructorReturn {b : C3.Board} {slot ptr len sp ra r8 r9 r18 : Nat}
    (h : Copied b slot ptr len) (sav : Saved b sp ra r8 r9 r18)
    (stack : ∀ a, sp+32 ≤ a → a+4 ≤ sp+48 → Outside slot ptr len a 4) :
    ∃ out, C3Segments.run [copyCtor] b (List.replicate 10 .run) = some out ∧
      out.cpu.pc = ra ∧ GatewayFIFO.ready out ∧ read out.cpu 2 = sp+48 ∧
      read out.cpu 8 = r8 ∧ read out.cpu 9 = r9 ∧ read out.cpu 18 = r18 ∧
      out.regions = b.regions ∧ C3.load out slot 4 = some ptr ∧
      C3.load out (slot+4) 4 = some len ∧ C3.load out (ptr+len) 1 = some 0 ∧
      GatewayPayload.payload out slot = GatewayPayload.readBytes b ptr len ∧
      (∀ a n, Outside slot ptr len a n → C3.load out a n = C3.load b a n) := by
  obtain ⟨mid,run,pc,live,sameSp,reg,hp,hl,hz,bytes,frame⟩ := finish h
  have saved : Saved mid sp ra r8 r9 r18 :=
    ⟨sameSp.trans sav.stack, sav.room, sav.link,
      (frame (sp+44) 4 (stack _ (by omega) (by omega))).trans sav.raWord,
      (frame (sp+40) 4 (stack _ (by omega) (by omega))).trans sav.r8Word,
      (frame (sp+36) 4 (stack _ (by omega) (by omega))).trans sav.r9Word,
      (frame (sp+32) 4 (stack _ (by omega) (by omega))).trans sav.r18Word, sav.bounded⟩
  obtain ⟨out,done,link,s,x,y,z,rdy,regions,writes⟩ := restore saved pc live
  refine ⟨out,C3Segments.sequence _ _ _ _ _ _ run done,link,rdy,s,x,y,z,regions.trans reg,
    (same regions writes _ _).trans hp,(same regions writes _ _).trans hl,
    (same regions writes _ _).trans hz,?_,fun a n sep =>
      (same regions writes a n).trans (frame a n sep)⟩
  rw [← bytes]
  simp only [GatewayPayload.payload,GatewayPayload.readBytes,same regions writes]

#print axioms constructorReturn
end GatewayContentCopy
