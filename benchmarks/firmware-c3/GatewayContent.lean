import GatewayPayload

/-!
Parametric replay of the 24 instructions from the front load through the
ArduinoJson parser call. Only the entry state is constrained. In particular
neither the stack range seen by the callee nor the bytes at exit are inputs.
The payload may reside inline or in independently allocated memory.
-/
namespace GatewayContent
open Machine.RiscV RV2Lean GatewayQueueLocal GatewayQueueScenario
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Steps

def wr (b : C3.Board) (rd : Reg) (v pc : Nat) : C3.Board :=
  {b with cpu := {write b.cpu rd v with pc}}

def ld (b : C3.Board) (rd : Reg) (v p pc : Nat) : C3.Board :=
  {b with cpu := {write b.cpu rd v with pc, events := b.cpu.events ++ [.load p 4]}}

def st (b : C3.Board) (p n v pc : Nat) : C3.Board :=
  {b with
    writes := ((List.range n).map fun i => (p+i, C3.tx (v / 256^i))) ++ b.writes,
    cpu := {b.cpu with pc, events := b.cpu.events ++ [.store p n v]}}

theorem stepAt (im : C.Image) (b : C3.Board) (pc w : Nat) (i : Instr)
    (same : b.cpu.pc = pc) (ready : GatewayFIFO.ready b)
    (inRange : (im.base ≤ pc && pc < modulus && pc % 2 == 0) = true)
    (decoded : C3.fetch im.text (pc - im.base) = some (w, i)) :
    C3Segments.step [im] b .run = C3.execute b w i := by
  have chosen : C3Segments.atPC [im] b.cpu.pc = some im := by
    have le : im.base ≤ pc := by simp at inRange; exact inRange.1.1
    simp [C3Segments.atPC, C3Segments.startsAt, same, le, decoded]
  rw [C3Segments.route_run _ _ _ chosen]
  exact C3Segments.step_from_fetch im b w i ready
    ((congrArg (fun n => (im.base ≤ n && n < modulus && n % 2 == 0)) same).trans inRange)
    ((congrArg (fun n => C3.fetch im.text (n - im.base)) same).trans decoded)

theorem loadStep (b : C3.Board) (rd a : Reg) (d : Int) (v p pc : Nat)
    (address : addr b.cpu a d = p) (mem : C3.load b p 4 = some v)
    (advance : mask (b.cpu.pc + 2) = pc) :
    C3.execute b 2 (.lw rd a d) = some (ld b rd v p pc) := by
  by_cases h : rd = 0 <;>
    simp [C3.execute, C3.readMem, address, mem, ld, write, h, C.fall, advance]

theorem storeStep (b : C3.Board) (base r : Reg) (d : Int) (v p pc n w : Nat)
    (address : addr b.cpu base d = p) (reg : read b.cpu r = v)
    (ram : p < 0x60000000) (ok : C3.mapped b p n true = true)
    (advance : mask (b.cpu.pc + w) = pc) :
    C3.writeMem b w base r d n = some (st b p n v pc) := by
  have ne : p ≠ 0x60000000 := by omega
  simp [C3.writeMem, address, reg, C3.store, ne, ok, guard, C.fall, advance, st]

theorem clean {b : C3.Board} (live : GatewayFIFO.ready b) : b.cpu.trap = none := by
  simp [GatewayFIFO.ready] at live
  exact live.2

theorem addI (b : C3.Board) (d a : Reg) (k : Int) (v pc : Nat)
    (live : GatewayFIFO.ready b) (value : addr b.cpu a k = v)
    (advance : mask (b.cpu.pc + 2) = pc) :
    C3.execute b 2 (.addi d a k) = some (wr b d v pc) := by
  unfold addr at value
  by_cases z : d = 0 <;>
    simp [C3.execute, C.execute, Machine.RiscV.exec, value, C.data, Machine.RiscV.next,
      write, z, clean live, wr, advance]

theorem addR (b : C3.Board) (d a c : Reg) (v pc : Nat)
    (live : GatewayFIFO.ready b) (value : read b.cpu a + read b.cpu c = v)
    (advance : mask (b.cpu.pc + 2) = pc) :
    C3.execute b 2 (.add d a c) = some (wr b d v pc) := by
  by_cases z : d = 0 <;>
    simp [C3.execute, C.execute, Machine.RiscV.exec, value, C.data, Machine.RiscV.next,
      write, z, clean live, wr, advance]

theorem unsignedAdd (v d : Nat) (room : v+d < modulus) :
    unsigned (signed32 v + d) = v+d := by
  change v+d < 4294967296 at room
  change (((if v % 4294967296 < 2147483648 then ((v % 4294967296 : Nat) : Int)
    else ((v % 4294967296 : Nat) : Int) - 4294967296) + d) % 4294967296).toNat = _
  rw [Nat.mod_eq_of_lt (show v < 4294967296 by omega)]
  split <;> omega

theorem address {b : C3.Board} {r : Reg} {base : Nat} (d : Nat)
    (reg : read b.cpu r = base) (room : base+d < modulus) :
    addr b.cpu r d = base+d := by
  unfold addr
  rw [reg, unsignedAdd _ _ room]

theorem twice {v : Nat} (bound : v < modulus) : mask (mask v) = v := by
  simp [mask, Nat.mod_eq_of_lt bound]

theorem sameMap {f g : Nat → Option Nat} {l : List Nat}
    (h : ∀ i ∈ l, f i = g i) : l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    rw [List.mapM_cons, List.mapM_cons, h i (by simp), ih (by
      intro j hj
      exact h j (List.mem_cons_of_mem _ hj))]

theorem away (b : C3.Board) (p n v pc a size : Nat)
    (sep : a+size ≤ p ∨ p+n ≤ a) :
    C3.load (st b p n v pc) a size = C3.load b a size := by
  let out := st b p n v pc
  have bytes :
      (List.range size).mapM (fun i => (C3.byteAt out (a+i)).map (fun x => x.val * 256^i)) =
      (List.range size).mapM (fun i => (C3.byteAt b (a+i)).map (fun x => x.val * 256^i)) := by
    apply sameMap
    intro i hi
    have disjoint :
        ((List.range n).map fun j => (p+j, C3.tx (v / 256^j))).lookup (a+i) = none := by
      apply List.lookup_eq_none_iff.mpr
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      simp only [List.mem_range] at hi hj
      simp only [bne_iff_ne]
      omega
    simp only [C3.byteAt, out, st, List.lookup_append, disjoint, Option.none_or]
  change C3.load out a size = _
  simp only [C3.load, bytes]
  rfl

end Steps
open Steps

def writes : List (Nat × Nat) :=
  [(44,4),(48,4),(104,4),(108,4),(56,1),(72,1),(84,4),(100,1),
   (113,1),(116,4),(184,4)]

/-- Entry conditions on the stack, current deque cursor and string descriptor.
The two saved words are arbitrary. Neither pointer alignment nor a null
terminator is required of the string data. -/
structure Entry (b : C3.Board) (sp slot ptr len : Nat) : Prop where
  live : GatewayFIFO.ready b
  stackRoom : sp+188 ≤ 0x60000000
  stack40 : ∃ u, C3.load b (sp+40) 4 = some u
  stack52 : ∃ v, C3.load b (sp+52) 4 = some v
  stackWrite : ∀ d n, (d,n) ∈ writes → C3.mapped b (sp+d) n true = true
  front : C3.load b (q+8) 4 = some slot
  slotRoom : slot+4 < modulus
  pointer : C3.load b slot 4 = some ptr
  length : C3.load b (slot+4) 4 = some len
  nonempty : 0 < len
  room : ptr+len < modulus
  separate : ptr+len ≤ sp+44 ∨ sp+188 ≤ ptr


private theorem jump (b : C3.Board) (pc : b.cpu.pc = 0x42054110) :
    C3.execute b 4 (.jal 1 (-3006)) = some (wr b 1 0x42054114 parserEntry) := by
  have target : unsigned (Int.ofNat 0x42054110 + (-3006)) = parserEntry := by decide +kernel
  have aligned : parserEntry % 2 = 0 := by decide
  simp only [C3.execute, C.execute, C.jumpTo, pc, target, aligned, ↓reduceIte, Option.map_some]
  rfl

private theorem rangeOf {b out : C3.Board} {sp slot ptr len : Nat}
    (h : Entry b sp slot ptr len) (first : C3.load out (sp+104) 4 = some ptr)
    (last : C3.load out (sp+108) 4 = some (ptr+len))
    (data : GatewayPayload.readBytes out ptr len = GatewayPayload.readBytes b ptr len) :
    GatewayPayload.reader out sp = GatewayPayload.payload b slot := by
  simp [GatewayPayload.reader, GatewayPayload.payload, h.pointer, h.length, first, last,
    h.nonempty, guard, data]


private theorem setup {b : C3.Board} {sp slot ptr len : Nat}
    (h : Entry b sp slot ptr len)
    (site : b.cpu.pc = parserCaller.entry) (stackReg : read b.cpu 2 = sp) :
    ∃ out, C3Segments.run [parserCaller] b (List.replicate 14 .run) = some out ∧
      out.cpu.pc = 0x420540f6 ∧ read out.cpu 2 = sp ∧ GatewayFIFO.ready out ∧
      out.regions = b.regions ∧
      read out.cpu 10 = sp+84 ∧ read out.cpu 11 = sp+64 ∧ read out.cpu 12 = 10 ∧
      read out.cpu 13 = ptr ∧ read out.cpu 14 = ptr+len ∧
      (∀ a n, a+n ≤ sp+44 ∨ sp+188 ≤ a → C3.load out a n = C3.load b a n) := by
  obtain ⟨u,mem40⟩ := h.stack40
  obtain ⟨v,mem52⟩ := h.stack52
  have limit := h.stackRoom
  have stackBound : sp+188 < modulus := by change sp+188 < 4294967296; omega
  have small := h.slotRoom
  have endBound := h.room
  have ptrBound : ptr < modulus := by omega
  have lenBound : len < modulus := by omega
  let b1 := wr b 20 0x3fc9b000 0x420540da
  have s1 : C3Segments.step [parserCaller] b .run = some b1 := by
    rw [stepAt parserCaller b 0x420540d6 4 (.lui 20 261275) site h.live
      (by decide +kernel) (by decide +kernel)]
    change some (wr b 20 (261275*4096) (mask (b.cpu.pc+4))) = _
    rw [site]
    rfl
  let b2 := wr b1 15 q 0x420540de
  have s2 : C3Segments.step [parserCaller] b1 .run = some b2 := by
    rw [stepAt parserCaller b1 0x420540da 4 (.addi 15 20 1592) rfl h.live
      (by decide +kernel) (by decide +kernel)]
    rfl
  let b3 := ld b2 15 slot (q+8) 0x420540e0
  have s3 : C3Segments.step [parserCaller] b2 .run = some b3 := by
    rw [stepAt parserCaller b2 0x420540de 2 (.lw 15 15 8) rfl h.live
      (by decide +kernel) (by decide +kernel)]
    exact loadStep b2 15 15 8 slot (q+8) _ rfl h.front rfl
  let b4 := ld b3 12 u (sp+40) 0x420540e2
  have s4 : C3Segments.step [parserCaller] b3 .run = some b4 := by
    rw [stepAt parserCaller b3 0x420540e0 2 (.lw 12 2 40) rfl h.live
      (by decide +kernel) (by decide +kernel)]
    exact loadStep b3 12 2 40 u (sp+40) _
      (address 40 stackReg (by omega)) mem40 rfl
  let b5 := wr b4 8 (sp+64) 0x420540e4
  have s5 : C3Segments.step [parserCaller] b4 .run = some b5 := by
    rw [stepAt parserCaller b4 0x420540e2 2 (.addi 8 2 64) rfl h.live
      (by decide +kernel) (by decide +kernel)]
    exact addI b4 8 2 64 (sp+64) _ h.live (address 64 stackReg (by omega)) rfl
  let b6 := ld b5 13 ptr slot 0x420540e6
  have s6 : C3Segments.step [parserCaller] b5 .run = some b6 := by
    rw [stepAt parserCaller b5 0x420540e4 2 (.lw 13 15 0) rfl h.live
      (by decide +kernel) (by decide +kernel)]
    have slotReg : read b5.cpu 15 = slot := twice (by omega)
    exact loadStep b5 13 15 0 ptr slot _ (address 0 slotReg (by omega)) h.pointer rfl
  let b7 := ld b6 14 len (slot+4) 0x420540e8
  have s7 : C3Segments.step [parserCaller] b6 .run = some b7 := by
    rw [stepAt parserCaller b6 0x420540e6 2 (.lw 14 15 4) rfl h.live
      (by decide +kernel) (by decide +kernel)]
    have slotReg : read b6.cpu 15 = slot := twice (by omega)
    exact loadStep b6 14 15 4 len (slot+4) _ (address 4 slotReg small) h.length rfl
  let b8 := st b7 (sp+44) 4 (read b7.cpu 12) 0x420540ea
  have s8 : C3Segments.step [parserCaller] b7 .run = some b8 := by
    rw [stepAt parserCaller b7 0x420540e8 2 (.sw 2 12 44) rfl h.live
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b7 2 12 44 (read b7.cpu 12) (sp+44) _ 4 2
      (address 44 stackReg (by omega)) rfl (by omega)
      (h.stackWrite 44 4 (by decide)) rfl
  let b9 := ld b8 12 v (sp+52) 0x420540ec
  have s9 : C3Segments.step [parserCaller] b8 .run = some b9 := by
    rw [stepAt parserCaller b8 0x420540ea 2 (.lw 12 2 52) rfl h.live
      (by decide +kernel) (by decide +kernel)]
    have valid : C3.load b8 (sp+52) 4 = some v := by
      unfold b8
      rw [away _ _ _ _ _ _ _ (by omega)]
      exact mem52
    exact loadStep b8 12 2 52 v (sp+52) _ (address 52 stackReg (by omega)) valid rfl
  let b10 := wr b9 14 (ptr+len) 0x420540ee
  have s10 : C3Segments.step [parserCaller] b9 .run = some b10 := by
    rw [stepAt parserCaller b9 0x420540ec 2 (.add 14 14 13) rfl h.live
      (by decide +kernel) (by decide +kernel)]
    have a : read b9.cpu 14 = len := twice lenBound
    have d : read b9.cpu 13 = ptr := twice ptrBound
    exact addR b9 14 14 13 (ptr+len) _ h.live (by rw [a,d,Nat.add_comm]) rfl
  let b11 := wr b10 11 (sp+64) 0x420540f0
  have s11 : C3Segments.step [parserCaller] b10 .run = some b11 := by
    rw [stepAt parserCaller b10 0x420540ee 2 (.add 11 0 8) rfl h.live
      (by decide +kernel) (by decide +kernel)]
    have arg : read b10.cpu 8 = sp+64 := twice (by omega)
    exact addR b10 11 0 8 (sp+64) _ h.live (by rw [arg]; exact Nat.zero_add _) rfl
  let b12 := st b11 (sp+48) 4 (read b11.cpu 12) 0x420540f2
  have s12 : C3Segments.step [parserCaller] b11 .run = some b12 := by
    rw [stepAt parserCaller b11 0x420540f0 2 (.sw 2 12 48) rfl h.live
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b11 2 12 48 (read b11.cpu 12) (sp+48) _ 4 2
      (address 48 stackReg (by omega)) rfl (by omega)
      (h.stackWrite 48 4 (by decide)) rfl
  let b13 := wr b12 10 (sp+84) 0x420540f4
  have s13 : C3Segments.step [parserCaller] b12 .run = some b13 := by
    rw [stepAt parserCaller b12 0x420540f2 2 (.addi 10 2 84) rfl h.live
      (by decide +kernel) (by decide +kernel)]
    exact addI b12 10 2 84 (sp+84) _ h.live (address 84 stackReg (by omega)) rfl
  let b14 := wr b13 12 10 0x420540f6
  have s14 : C3Segments.step [parserCaller] b13 .run = some b14 := by
    rw [stepAt parserCaller b13 0x420540f4 2 (.addi 12 0 10) rfl h.live
      (by decide +kernel) (by decide +kernel)]
    exact addI b13 12 0 10 10 _ h.live rfl rfl
  have reached : C3Segments.run [parserCaller] b (List.replicate 14 .run) = some b14 := by
    change C3Segments.run [parserCaller] b [.run,.run,.run,.run,.run,.run,.run,.run,.run,.run,.run,.run,.run,.run] = _
    simp only [C3Segments.run, Option.bind_eq_bind, Option.bind_some,
      s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14]

  refine ⟨b14,reached,rfl,stackReg,h.live,rfl,twice (v := sp+84) (by omega),
    twice (v := sp+64) (by omega),rfl,twice ptrBound,twice endBound,?_⟩
  intro a n sep
  change C3.load b12 _ _ = _
  unfold b12
  rw [away _ _ _ _ _ _ _ (by omega)]
  change C3.load b8 _ _ = _
  unfold b8
  rw [away _ _ _ _ _ _ _ (by omega)]
  rfl

private theorem install {b14 : C3.Board} {sp ptr len : Nat}
    (limit : sp+188 ≤ 0x60000000) (endBound : ptr+len < modulus)
    (w : ∀ d n, (d,n) ∈ writes → C3.mapped b14 (sp+d) n true = true)
    (site : b14.cpu.pc = 0x420540f6) (stackReg : read b14.cpu 2 = sp)
    (valid : GatewayFIFO.ready b14)
    (a3 : read b14.cpu 13 = ptr) (a4 : read b14.cpu 14 = ptr+len) :
    ∃ out, C3Segments.run [parserCaller] b14 (List.replicate 10 .run) = some out ∧
      out.cpu.pc = parserEntry ∧ read out.cpu 1 = 0x42054114 ∧
      read out.cpu 10 = read b14.cpu 10 ∧ read out.cpu 11 = read b14.cpu 11 ∧
      read out.cpu 12 = read b14.cpu 12 ∧
      C3.load out (sp+104) 4 = some ptr ∧ C3.load out (sp+108) 4 = some (ptr+len) ∧
      (∀ a n, a+n ≤ sp+44 ∨ sp+188 ≤ a → C3.load out a n = C3.load b14 a n) := by
  have ptrBound : ptr < modulus := by omega
  have stackBound : sp+188 < modulus := by change sp+188 < 4294967296; omega
  let b15 := st b14 (sp+104) 4 ptr 0x420540f8
  have s15 : C3Segments.step [parserCaller] b14 .run = some b15 := by
    rw [stepAt parserCaller b14 0x420540f6 2 (.sw 2 13 104) site valid
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b14 2 13 104 ptr (sp+104) _ 4 2
      (address 104 stackReg (by omega)) a3 (by omega)
      (w 104 4 (by decide)) (by rw [site]; decide +kernel)
  let b16 := st b15 (sp+108) 4 (ptr+len) 0x420540fa
  have s16 : C3Segments.step [parserCaller] b15 .run = some b16 := by
    rw [stepAt parserCaller b15 0x420540f8 2 (.sw 2 14 108) rfl valid
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b15 2 14 108 (ptr+len) (sp+108) _ 4 2
      (address 108 stackReg (by omega)) a4 (by omega)
      (w 108 4 (by decide)) rfl
  let b17 := st b16 (sp+56) 1 0 0x420540fe
  have s17 : C3Segments.step [parserCaller] b16 .run = some b17 := by
    rw [stepAt parserCaller b16 0x420540fa 4 (.sb 2 0 56) rfl valid
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b16 2 0 56 0 (sp+56) _ 1 4
      (address 56 stackReg (by omega)) rfl (by omega)
      (w 56 1 (by decide)) rfl
  let b18 := st b17 (sp+72) 1 0 0x42054102
  have s18 : C3Segments.step [parserCaller] b17 .run = some b18 := by
    rw [stepAt parserCaller b17 0x420540fe 4 (.sb 2 0 72) rfl valid
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b17 2 0 72 0 (sp+72) _ 1 4
      (address 72 stackReg (by omega)) rfl (by omega)
      (w 72 1 (by decide)) rfl
  let b19 := st b18 (sp+84) 4 (read b18.cpu 18) 0x42054104
  have s19 : C3Segments.step [parserCaller] b18 .run = some b19 := by
    rw [stepAt parserCaller b18 0x42054102 2 (.sw 2 18 84) rfl valid
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b18 2 18 84 (read b18.cpu 18) (sp+84) _ 4 2
      (address 84 stackReg (by omega)) rfl (by omega)
      (w 84 4 (by decide)) rfl
  let b20 := st b19 (sp+100) 1 0 0x42054108
  have s20 : C3Segments.step [parserCaller] b19 .run = some b20 := by
    rw [stepAt parserCaller b19 0x42054104 4 (.sb 2 0 100) rfl valid
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b19 2 0 100 0 (sp+100) _ 1 4
      (address 100 stackReg (by omega)) rfl (by omega)
      (w 100 1 (by decide)) rfl
  let b21 := st b20 (sp+113) 1 0 0x4205410c
  have s21 : C3Segments.step [parserCaller] b20 .run = some b21 := by
    rw [stepAt parserCaller b20 0x42054108 4 (.sb 2 0 113) rfl valid
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b20 2 0 113 0 (sp+113) _ 1 4
      (address 113 stackReg (by omega)) rfl (by omega)
      (w 113 1 (by decide)) rfl
  let b22 := st b21 (sp+116) 4 (read b21.cpu 18) 0x4205410e
  have s22 : C3Segments.step [parserCaller] b21 .run = some b22 := by
    rw [stepAt parserCaller b21 0x4205410c 2 (.sw 2 18 116) rfl valid
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b21 2 18 116 (read b21.cpu 18) (sp+116) _ 4 2
      (address 116 stackReg (by omega)) rfl (by omega)
      (w 116 4 (by decide)) rfl
  let b23 := st b22 (sp+184) 4 0 0x42054110
  have s23 : C3Segments.step [parserCaller] b22 .run = some b23 := by
    rw [stepAt parserCaller b22 0x4205410e 2 (.sw 2 0 184) rfl valid
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b22 2 0 184 0 (sp+184) _ 4 2
      (address 184 stackReg (by omega)) rfl (by omega)
      (w 184 4 (by decide)) rfl
  let b24 := wr b23 1 0x42054114 parserEntry
  have s24 : C3Segments.step [parserCaller] b23 .run = some b24 := by
    rw [stepAt parserCaller b23 0x42054110 4 (.jal 1 (-3006)) rfl valid
      (by decide +kernel) (by decide +kernel)]
    exact jump b23 rfl
  have reached : C3Segments.run [parserCaller] b14 (List.replicate 10 .run) = some b24 := by
    change C3Segments.run [parserCaller] b14 [.run,.run,.run,.run,.run,.run,.run,.run,.run,.run] = _
    simp only [C3Segments.run, Option.bind_eq_bind, Option.bind_some,
      s15,s16,s17,s18,s19,s20,s21,s22,s23,s24]
  have hold (a n : Nat) (sep : a+n ≤ sp+44 ∨ sp+188 ≤ a) :
      C3.load b24 a n = C3.load b14 a n := by
    change C3.load b23 _ _ = _
    unfold b23
    rw [away _ _ _ _ _ _ _ (by omega)]
    change C3.load b22 _ _ = _
    unfold b22
    rw [away _ _ _ _ _ _ _ (by omega)]
    change C3.load b21 _ _ = _
    unfold b21
    rw [away _ _ _ _ _ _ _ (by omega)]
    change C3.load b20 _ _ = _
    unfold b20
    rw [away _ _ _ _ _ _ _ (by omega)]
    change C3.load b19 _ _ = _
    unfold b19
    rw [away _ _ _ _ _ _ _ (by omega)]
    change C3.load b18 _ _ = _
    unfold b18
    rw [away _ _ _ _ _ _ _ (by omega)]
    change C3.load b17 _ _ = _
    unfold b17
    rw [away _ _ _ _ _ _ _ (by omega)]
    change C3.load b16 _ _ = _
    unfold b16
    rw [away _ _ _ _ _ _ _ (by omega)]
    change C3.load b15 _ _ = _
    unfold b15
    rw [away _ _ _ _ _ _ _ (by omega)]
  have first : C3.load b24 (sp+104) 4 = some ptr := by
    change C3.load b23 _ _ = _
    unfold b23
    rw [away _ _ _ _ _ _ _ (by omega)]
    change C3.load b22 _ _ = _
    unfold b22
    rw [away _ _ _ _ _ _ _ (by omega)]
    change C3.load b21 _ _ = _
    unfold b21
    rw [away _ _ _ _ _ _ _ (by omega)]
    change C3.load b20 _ _ = _
    unfold b20
    rw [away _ _ _ _ _ _ _ (by omega)]
    change C3.load b19 _ _ = _
    unfold b19
    rw [away _ _ _ _ _ _ _ (by omega)]
    change C3.load b18 _ _ = _
    unfold b18
    rw [away _ _ _ _ _ _ _ (by omega)]
    change C3.load b17 _ _ = _
    unfold b17
    rw [away _ _ _ _ _ _ _ (by omega)]
    change C3.load b16 _ _ = _
    unfold b16
    rw [away _ _ _ _ _ _ _ (by omega)]
    exact GatewayPopCommit.loadWord (b := b14) (out := b15) rfl rfl
      (w 104 4 (by decide)) ptrBound
  have last : C3.load b24 (sp+108) 4 = some (ptr+len) := by
    change C3.load b23 _ _ = _
    unfold b23
    rw [away _ _ _ _ _ _ _ (by omega)]
    change C3.load b22 _ _ = _
    unfold b22
    rw [away _ _ _ _ _ _ _ (by omega)]
    change C3.load b21 _ _ = _
    unfold b21
    rw [away _ _ _ _ _ _ _ (by omega)]
    change C3.load b20 _ _ = _
    unfold b20
    rw [away _ _ _ _ _ _ _ (by omega)]
    change C3.load b19 _ _ = _
    unfold b19
    rw [away _ _ _ _ _ _ _ (by omega)]
    change C3.load b18 _ _ = _
    unfold b18
    rw [away _ _ _ _ _ _ _ (by omega)]
    change C3.load b17 _ _ = _
    unfold b17
    rw [away _ _ _ _ _ _ _ (by omega)]
    exact GatewayPopCommit.loadWord (b := b15) (out := b16) rfl rfl
      (w 108 4 (by decide)) endBound
  exact ⟨b24,reached,rfl,rfl,rfl,rfl,rfl,first,last,hold⟩

/-- Actual caller execution from any registers satisfying the entry PC and
SP conditions. In addition to the first and one-past-last pointers, recover
the three argument registers and the linked return address. -/
theorem readerWindow {b : C3.Board} {sp slot ptr len : Nat}
    (h : Entry b sp slot ptr len)
    (site : b.cpu.pc = parserCaller.entry) (stackReg : read b.cpu 2 = sp) :
    ∃ out, C3Segments.run [parserCaller] b (List.replicate 24 .run) = some out ∧
      out.cpu.pc = parserEntry ∧ read out.cpu 1 = 0x42054114 ∧
      read out.cpu 10 = sp+84 ∧ read out.cpu 11 = sp+64 ∧ read out.cpu 12 = 10 ∧
      C3.load out (sp+104) 4 = some ptr ∧ C3.load out (sp+108) 4 = some (ptr+len) ∧
      (∀ a n, a+n ≤ sp+44 ∨ sp+188 ≤ a → C3.load out a n = C3.load b a n) ∧
      GatewayPayload.readBytes out ptr len = GatewayPayload.readBytes b ptr len ∧
      GatewayPayload.reader out sp = GatewayPayload.payload b slot := by

  obtain ⟨mid,exec,pc,stack,live,regions,a0,a1,a2,a3,a4,old⟩ := setup h site stackReg
  have w : ∀ d n, (d,n) ∈ writes → C3.mapped mid (sp+d) n true = true := by
    intro d n mem
    simpa only [C3.mapped, regions] using
      (show C3.mapped b (sp+d) n true = true from h.stackWrite d n mem)
  obtain ⟨out,rest,entry,link,x,y,z,first,last,current⟩ :=
    install h.stackRoom h.room w pc stack live a3 a4
  have hold (a n : Nat) (sep : a+n ≤ sp+44 ∨ sp+188 ≤ a) :
      C3.load out a n = C3.load b a n := (current a n sep).trans (old a n sep)
  have data : GatewayPayload.readBytes out ptr len = GatewayPayload.readBytes b ptr len := by
    apply sameMap
    intro i hi
    have hi' := List.mem_range.mp hi
    have sep := h.separate
    exact hold (ptr+i) 1 (by omega)

  exact ⟨out, C3Segments.sequence _ _ _ _ _ _ exec rest, entry, link, x.trans a0,
    y.trans a1, z.trans a2, first, last, hold, data, rangeOf h first last data⟩

/-- Discharge the reader assumption in the existing byte FIFO interface
using the same stack-only setup as its replay fixtures. -/
theorem atReader {b : C3.Board} {sp slot ptr len : Nat}
    (h : Entry b sp slot ptr len) :
    ∃ out, GatewayPayload.ReaderAt b out slot sp ptr len := by
  let start := setRegs b 0x420540d6 fun r => if r = 2 then sp else 0
  have e : Entry start sp slot ptr len :=
    ⟨h.live, h.stackRoom, h.stack40, h.stack52, h.stackWrite, h.front, h.slotRoom,
      h.pointer, h.length, h.nonempty, h.room, h.separate⟩
  have bounded : sp < modulus := by
    have := h.stackRoom
    change sp < 4294967296
    omega
  have rd : read start.cpu 2 = sp := Nat.mod_eq_of_lt bounded
  obtain ⟨out,run,pc,_,_,_,_,first,last,_,data,_⟩ := readerWindow e rfl rd
  exact ⟨out, run, pc, h.pointer, h.length, h.nonempty, first, last, data⟩

/-- A string too long to fit inline. The reader consumes the recorded
length without reading the byte at the one-past-last address. -/
private def external : C3.Board :=
  {cpu := {pc := parserCaller.entry, regs := fun r => if r = 2 then stack else 0, memory := []},
   regions := [⟨⟨q+8,4,true⟩, "0030c83f"⟩, ⟨⟨stack,200,true⟩, ""⟩,
     ⟨⟨front,24,true⟩, "0032c83f1100000011000000"⟩,
     ⟨⟨srcBytes,17,false⟩, "7b2276223a31323334353637383930317d"⟩]}

theorem externalBuffer :
    ∃ out, GatewayPayload.ReaderAt external out front stack srcBytes 17 ∧
      GatewayPayload.reader out stack =
        some [123,34,118,34,58,49,50,51,52,53,54,55,56,57,48,49,125] := by
  have h : Entry external stack front srcBytes 17 := by
    refine ⟨rfl, by decide, ⟨0,rfl⟩, ⟨0,rfl⟩, ?_, rfl, by decide, rfl, rfl,
      by decide, by decide, by decide⟩
    have w : writes.all (fun p => C3.mapped external (stack+p.1) p.2 true) = true := by decide
    intro d n mem
    exact List.all_eq_true.mp w (d,n) mem
  obtain ⟨out,atParser⟩ := atReader h
  exact ⟨out, atParser, atParser.exact.trans rfl⟩

#print axioms readerWindow
#print axioms atReader
#print axioms externalBuffer
end GatewayContent
