import GatewayContentLoops
import GatewayContentCopy

/-!
Lift IRAM scalar copies to full byte sequences at the gateway parser.
The aligned path decodes each successful little-endian word access into
four successful byte accesses, including the mapping and alignment checks.
-/
namespace GatewayContentBytes
open Machine.RiscV RV2Lean GatewayContent.Steps GatewayContentLoops GatewayContentCopy
open GatewayQueueLocal GatewayQueueScenario
set_option maxRecDepth 1024
set_option maxHeartbeats 2000000

private theorem mappedByte {b p i} (h : C3.mapped b p 4 false = true) (lt : i < 4) :
    C3.mapped b (p+i) 1 false = true := by
  simp [C3.mapped,List.any_eq_true] at h ⊢
  obtain ⟨_,d,mem,⟨before,after⟩,small⟩ := h
  exact ⟨by omega,d,mem,⟨by omega,by omega⟩,small⟩

private theorem getByte {b p i x} (h : C3.mapped b p 4 false = true) (lt : i < 4)
    (mem : C3.byteAt b (p+i) = some x) : C3.load b (p+i) 1 = some x.val := by
  simp [C3.load,mappedByte h lt,guard,show List.range 1 = [0] from rfl,mem]

private theorem parts {b p v} (load : C3.load b p 4 = some v) :
    ∃ a c d e : Byte, v = a.val + c.val*256 + d.val*65536 + e.val*16777216 ∧
      C3.load b p 1 = some a.val ∧ C3.load b (p+1) 1 = some c.val ∧
      C3.load b (p+2) 1 = some d.val ∧ C3.load b (p+3) 1 = some e.val := by
  cases h : C3.mapped b p 4 false with
  | false =>
    unfold C3.load at load
    rw [h] at load
    contradiction
  | true =>
    unfold C3.load at load
    rw [h] at load
    simp only [guard, show List.range 4 = [0,1,2,3] from rfl, List.mapM_cons, List.mapM_nil,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, ↓reduceIte, Option.bind_map,
      Option.bind_assoc, Function.comp_apply, Option.bind_eq_some_iff, Option.some.injEq] at load
    obtain ⟨a,ha,c,hc,d,hd,e,he,eq⟩ := load
    have sum4 (a b c d : Nat) : [a,b,c,d].sum = a+(b+(c+d)) := by simp
    rw [sum4] at eq
    change a.val*1 + (c.val*256 + (d.val*65536 + e.val*16777216)) = v at eq
    exact ⟨a,c,d,e,by simpa only [Nat.add_assoc,Nat.mul_one] using eq.symm,
      getByte (i:=0) h (by decide) ha,getByte h (by decide) hc,
      getByte h (by decide) hd,getByte h (by decide) he⟩

theorem wordBytes {b p out dst v} (load : C3.load b p 4 = some v)
    (same : C3.load out dst 4 = some v) (i : Nat) (hi : i < 4) :
    ∃ x, C3.load b (p+i) 1 = some x ∧ C3.load out (dst+i) 1 = some x := by
  obtain ⟨a,c,d,e,v1,a1,c1,d1,e1⟩ := parts load
  obtain ⟨f,g,h,j,v2,f1,g1,h1,j1⟩ := parts same
  have small := And.intro a.isLt (And.intro c.isLt (And.intro d.isLt e.isLt))
  have other := And.intro f.isLt (And.intro g.isLt (And.intro h.isLt j.isLt))
  change a.val < 256 ∧ c.val < 256 ∧ d.val < 256 ∧ e.val < 256 at small
  change f.val < 256 ∧ g.val < 256 ∧ h.val < 256 ∧ j.val < 256 at other
  have fourth : e.val = j.val := by omega
  have third : d.val = h.val := by omega
  have second : c.val = g.val := by omega
  have first : a.val = f.val := by omega
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl|rfl|rfl|rfl
  · exact ⟨_,a1,by rw [first]; exact f1⟩
  · exact ⟨_,c1,by rw [second]; exact g1⟩
  · exact ⟨_,d1,by rw [third]; exact h1⟩
  · exact ⟨_,e1,by rw [fourth]; exact j1⟩

private theorem sequence {f g : Nat → Option Nat} {l : List Nat}
    (h : ∀ i ∈ l, ∃ v, f i = some v ∧ g i = some v) :
    ∃ xs, l.mapM f = some xs ∧ l.mapM g = some xs ∧ xs.length = l.length := by
  induction l with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons i is ih =>
    obtain ⟨x,hf,hg⟩ := h i (by simp)
    obtain ⟨xs,f',g',size⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    refine ⟨x::xs,?_,?_,by simp [size]⟩
    · rw [List.mapM_cons,hf,f']
      rfl
    · rw [List.mapM_cons,hg,g']
      rfl

/-- Successful mapped word and byte transfers yield the same concrete
byte string at both addresses. Absence of data cannot satisfy this result. -/
theorem bytes {k b out src dst stop n} (kind : k = words ∨ k = tail)
    (mem : Memory k b src dst stop n) (effect : Effect k b out src dst stop n) :
    ∃ xs, GatewayPayload.readBytes b src (n*k.stride) = some xs ∧
      GatewayPayload.readBytes out dst (n*k.stride) = some xs ∧ xs.length = n*k.stride := by
  obtain ⟨_,_,_,_,_,_,same,_⟩ := effect
  unfold GatewayPayload.readBytes
  suffices ∃ xs, (List.range (n*k.stride)).mapM (fun i => C3.load b (src+i) 1) = some xs ∧
      (List.range (n*k.stride)).mapM (fun i => C3.load out (dst+i) 1) = some xs ∧
      xs.length = (List.range (n*k.stride)).length by simpa using this
  apply sequence
  intro i hi
  rw [List.mem_range] at hi
  rcases kind with rfl | rfl
  · change i < n*4 at hi
    have lt : i/4 < n := by omega
    obtain ⟨v,_,read⟩ := mem.loads (i/4) lt
    have write := (same (i/4) lt).trans read
    have eq : i = i/4*4 + i%4 := by omega
    rw [eq,← Nat.add_assoc,← Nat.add_assoc]
    exact wordBytes read write (i%4) (by omega)
  · change i < n*1 at hi
    obtain ⟨v,_,read⟩ := mem.loads i (by omega)
    have write := (same i (by omega)).trans read
    exact ⟨v,by simpa [tail] using read,by simpa [tail] using write⟩

set_option maxRecDepth 16384
private theorem pushStep (b : C3.Board) (pc : Nat) (i : Instr)
    (ready : GatewayFIFO.ready b) (site : b.cpu.pc = pc)
    (bounds : (pushPostCopy.base ≤ pc && pc < modulus && pc % 2 == 0) = true)
    (fetch : C3.fetch pushPostCopy.text (pc - pushPostCopy.base) = some (2,i)) :
    C3.step pushPostCopy b .run = C3.execute b 2 i :=
  C3Segments.step_from_fetch pushPostCopy b 2 i ready (by rw [site]; exact bounds)
    (by rw [site]; exact fetch)

private theorem push {b : C3.Board} {slot : Nat}
    (site : b.cpu.pc = 0x4205555c) (live : GatewayFIFO.ready b) (r8 : read b.cpu 8 = q)
    (atSlot : C3.load b (q+24) 4 = some slot) (room : slot+24 < modulus)
    (write : C3.mapped b (q+24) 4 true = true) :
    ∃ out, C3.run pushPostCopy b [.run,.run,.run] = some out ∧
      GatewayFIFO.ready out ∧ out.regions = b.regions ∧
      C3.load out (q+24) 4 = some (slot+24) ∧
      (∀ a n, a+n ≤ q+24 ∨ q+28 ≤ a → C3.load out a n = C3.load b a n) := by
  have base : addr b.cpu 8 24 = q+24 := address 24 r8 (by decide)
  let b1 := ld b 15 slot (q+24) 0x4205555e
  have s1 : C3.step pushPostCopy b .run = some b1 := by
    rw [pushStep b 0x4205555c (.lw 15 8 24) live site (by decide +kernel) (by decide +kernel)]
    exact loadStep b 15 8 24 slot (q+24) _ base atSlot (by rw [site]; decide +kernel)
  let b2 := wr b1 15 (slot+24) 0x42055560
  have r : read b1.cpu 15 = slot := twice (by omega)
  have s2 : C3.step pushPostCopy b1 .run = some b2 := by
    rw [pushStep b1 0x4205555e (.addi 15 15 24) live rfl (by decide +kernel) (by decide +kernel)]
    exact addI b1 15 15 24 (slot+24) _ live (address 24 r room) rfl
  let out := st b2 (q+24) 4 (slot+24) 0x42055562
  have s3 : C3.step pushPostCopy b2 .run = some out := by
    rw [pushStep b2 0x42055560 (.sw 8 15 24) live rfl (by decide +kernel) (by decide +kernel)]
    exact storeStep b2 8 15 24 (slot+24) (q+24) _ 4 2 base (twice room) (by decide) write rfl
  refine ⟨out,?_,live,rfl,GatewayPopCommit.loadWord (b:=b) rfl rfl write room,
    away b2 (q+24) 4 (slot+24) _⟩
  simp [C3.run,List.foldlM,s1,s2,s3]

/-- Words needed on the constructor and parser stacks must not alias the
length store, destination (including its terminator), or queue commit. -/
def Clear (slot ptr len a : Nat) :=
  (a+4 ≤ slot+4 ∨ slot+8 ≤ a) ∧ (a+4 ≤ ptr ∨ ptr+len+1 ≤ a) ∧
  (a+4 ≤ q+24 ∨ q+28 ≤ a)

/-- Before the copy the finish cursor and front both select this slot.
The source contents, old length and destination contents are unconstrained. -/
structure Frame (b : C3.Board) (slot ptr len sp caller r9 r18 : Nat) : Prop where
  front : C3.load b (q+8) 4 = some slot
  finish : C3.load b (q+24) 4 = some slot
  cursor : C3.mapped b (q+24) 4 true = true
  slotRam : slot+24 < 0x60000000
  separate : slot+8 ≤ ptr ∨ ptr+len < slot
  slotQueue : slot+8 ≤ q+8 ∨ q+28 ≤ slot
  dataQueue : ptr+len < q+8 ∨ q+28 ≤ ptr
  pointer : C3.load b slot 4 = some ptr
  metadata : C3.mapped b (slot+4) 4 true = true
  writable : C3.mapped b (ptr+len) 1 true = true
  saved : Saved b sp 0x4205555c q r9 r18
  stackClear : ∀ a, sp+32 ≤ a → a+4 ≤ sp+48 → Clear slot ptr len a
  room : caller+188 ≤ 0x60000000
  stack40 : ∃ u, C3.load b (caller+40) 4 = some u
  stack52 : ∃ v, C3.load b (caller+52) 4 = some v
  safe40 : Clear slot ptr len (caller+40)
  safe52 : Clear slot ptr len (caller+52)
  stackWrite : ∀ d n, (d,n) ∈ GatewayContent.writes → C3.mapped b (caller+d) n true = true
  dataStack : ptr+len ≤ caller+44 ∨ caller+188 ≤ ptr

/-- ABI boundary at the constructor return from _S_copy. This resets
registers only. The very same memory continues into the constructor. -/
def returned (b : C3.Board) (slot len sp : Nat) :=
  setRegs b 0x42037204 fun r =>
    if r = 2 then sp else if r = 8 then slot else if r = 9 then len else 0

private theorem construct {b slot ptr len sp caller r9 r18 mid}
    (h : Frame b slot ptr len sp caller r9 r18) (ram : ptr+len < 0x60000000)
    (live : GatewayFIFO.ready mid) (regions : mid.regions = b.regions)
    (other : ∀ a n, a+n ≤ ptr ∨ ptr+len ≤ a → C3.load mid a n = C3.load b a n) :
    ∃ c, C3Segments.run [copyCtor] (returned mid slot len sp) (List.replicate 10 .run) = some c ∧
      c.cpu.pc = 0x4205555c ∧ GatewayFIFO.ready c ∧ read c.cpu 8 = q ∧ c.regions = b.regions ∧
      C3.load c slot 4 = some ptr ∧ C3.load c (slot+4) 4 = some len ∧
      GatewayPayload.payload c slot = GatewayPayload.readBytes mid ptr len ∧
      (∀ a, (a+4 ≤ slot+4 ∨ slot+8 ≤ a) → (a+4 ≤ ptr ∨ ptr+len+1 ≤ a) →
        C3.load c a 4 = C3.load b a 4) := by
  let ret := returned mid slot len sp
  have enough := h.slotRam
  have sep := h.separate
  have saved := h.saved
  have bounded : slot < modulus ∧ len < modulus := by change slot < 4294967296 ∧ len < 4294967296; omega
  have region : ret.regions = b.regions := regions
  have copy : Copied ret slot ptr len :=
    ⟨rfl,live,Nat.mod_eq_of_lt bounded.1,Nat.mod_eq_of_lt bounded.2,
      (other _ _ (by omega)).trans h.pointer,
      by simpa only [C3.mapped,region] using h.metadata,
      by simpa only [C3.mapped,region] using h.writable,by omega,ram,sep⟩
  have hold (a : Nat) (lo : sp+32 ≤ a) (hi : a+4 ≤ sp+48) :
      C3.load ret a 4 = C3.load b a 4 := by
    have safe := (h.stackClear a lo hi).2.1
    exact other a 4 (by omega)
  have valid := saved.room
  have stack : Saved ret sp 0x4205555c q r9 r18 :=
    ⟨Nat.mod_eq_of_lt (show sp < modulus by omega),valid,saved.link,
     (hold _ (by omega) (by omega)).trans saved.raWord,
     (hold _ (by omega) (by omega)).trans saved.r8Word,
     (hold _ (by omega) (by omega)).trans saved.r9Word,
     (hold _ (by omega) (by omega)).trans saved.r18Word,saved.bounded⟩
  have protect (a : Nat) (lo : sp+32 ≤ a) (hi : a+4 ≤ sp+48) : Outside slot ptr len a 4 := by
    obtain ⟨x,y,_⟩ := h.stackClear a lo hi
    exact ⟨x,by omega⟩
  obtain ⟨c,run,site,rdy,_,base,_,_,reg,hp,hl,_,bytes,frame⟩ := constructorReturn copy stack protect
  refine ⟨c,run,site,rdy,base,reg.trans region,hp,hl,bytes,?_⟩
  intro a header data
  exact (frame a 4 ⟨header,by omega⟩).trans (other a 4 (by omega))

def Enqueued (b mid c out parser : C3.Board) (slot ptr len sp caller : Nat) :=
  C3Segments.run [copyCtor] (returned mid slot len sp) (List.replicate 10 .run) = some c ∧
  C3.run pushPostCopy c [.run,.run,.run] = some out ∧
  GatewayFIFO.Action b none (.push slot) out none ∧
  C3.load out (q+24) 4 = some (slot+24) ∧
  GatewayPayload.ReaderAt out parser slot caller ptr len ∧
  GatewayPayload.payload out slot = GatewayPayload.readBytes mid ptr len

private theorem toReader {b slot ptr len sp caller r9 r18 mid}
    (h : Frame b slot ptr len sp caller r9 r18) (ram : ptr+len < 0x60000000)
    (positive : 0 < len) (live : GatewayFIFO.ready mid) (regions : mid.regions = b.regions)
    (other : ∀ a n, a+n ≤ ptr ∨ ptr+len ≤ a → C3.load mid a n = C3.load b a n) :
    ∃ c out parser, Enqueued b mid c out parser slot ptr len sp caller := by
  obtain ⟨c,run,site,rdy,base,reg,hp,hl,content,hold⟩ := construct h ram live regions other
  have data := h.dataQueue
  have header := h.slotQueue
  have slotRam := h.slotRam
  have room : slot+24 < modulus := by change slot+24 < 4294967296; omega
  have valid : ptr+len < modulus := by change ptr+len < 4294967296; omega
  have first := hold (q+8) (by omega) (by omega)
  have last := hold (q+24) (by omega) (by omega)
  have dest := last.trans h.finish
  have ok : C3.mapped c (q+24) 4 true = true := by simpa only [C3.mapped,reg] using h.cursor
  obtain ⟨out,commit,ready,regs,advanced,frame⟩ := push site rdy base dest room ok
  have action : GatewayFIFO.Action b none (.push slot) out none :=
    .push ⟨first,last⟩ site rdy (address 24 base (by decide)) dest ok room commit
  have keep (a : Nat) (safe : Clear slot ptr len a) : C3.load out a 4 = C3.load b a 4 :=
    (frame a 4 safe.2.2).trans (hold a safe.1 safe.2.1)
  obtain ⟨u,hu⟩ := h.stack40
  obtain ⟨v,hv⟩ := h.stack52
  have pointer := (frame slot 4 (by omega)).trans hp
  have length := (frame (slot+4) 4 (by omega)).trans hl
  have entry : GatewayContent.Entry out caller slot ptr len :=
    ⟨ready,h.room,⟨u,(keep _ h.safe40).trans hu⟩,⟨v,(keep _ h.safe52).trans hv⟩,
      fun d n hd => by simpa only [C3.mapped,regs,reg] using h.stackWrite d n hd,
      (frame _ _ (by omega)).trans (first.trans h.front),by omega,pointer,length,
      positive,valid,h.dataStack⟩
  obtain ⟨parser,proof⟩ := GatewayContent.atReader entry
  refine ⟨c,out,parser,run,commit,action,advanced,proof,?_⟩
  have copied : GatewayPayload.readBytes out ptr len = GatewayPayload.readBytes c ptr len := by
    apply sameMap
    intro i hi
    have := List.mem_range.mp hi
    exact frame _ _ (by omega)
  simp [GatewayPayload.payload,pointer,length,hp,hl,copied] at content ⊢
  exact content

/-- An empty, non-edge queue with a prepared string object. From either
scalar loop header, execute the transfer, resume the constructor at its ABI
return, run the finish commit, then enter the parser using its caller ABI.
Both ABI resets affect registers only. No equality of payloads is assumed. -/
theorem loopToReader {k b src ptr stop n slot sp caller r9 r18}
    (kind : k = words ∨ k = tail) (live : Live k b src ptr stop)
    (mem : Memory k b src ptr stop (n+1))
    (h : Frame b slot ptr ((n+1)*k.stride) sp caller r9 r18) :
    ∃ mid c out parser xs, Effect k b mid src ptr stop (n+1) ∧
      Enqueued b mid c out parser slot ptr ((n+1)*k.stride) sp caller ∧
      GatewayPayload.readBytes b src ((n+1)*k.stride) = some xs ∧
      GatewayPayload.payload out slot = some xs ∧ GatewayPayload.reader parser caller = some xs ∧
      xs.length = (n+1)*k.stride ∧ xs ≠ [] := by
  obtain ⟨mid,eff⟩ := transfer kind live mem
  obtain ⟨xs,input,copied,size⟩ := bytes kind mem eff
  have pos : 0 < (n+1)*k.stride :=
    Nat.mul_pos (by omega) (by rcases kind with rfl|rfl <;> decide)
  have facts := eff
  obtain ⟨_,_,_,_,ready,regions,_,other⟩ := facts
  have ram := mem.ram
  rw [mem.extent] at ram other
  obtain ⟨c,out,parser,bridge⟩ := toReader h ram pos ready regions other
  have check := bridge
  obtain ⟨_,_,_,_,read,hp⟩ := check
  have payload := hp.trans copied
  refine ⟨mid,c,out,parser,xs,eff,bridge,input,payload,read.exact.trans payload,size,?_⟩
  intro empty
  rw [empty,List.length_nil] at size
  omega

#print axioms bytes
#print axioms loopToReader
end GatewayContentBytes
