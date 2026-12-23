import EmonStream

/-!
EM-D unrestricted unsigned value path. The tag check, payload load, ROM
call, epilogue and forwarding instructions are taken from the linked code.
The ROM function itself is a parameter. A valid frame contains the caller
link, the selected slot and saved register s1. The proof holds for every
32-bit payload and every 32-bit ROM result, without assuming exact decimal
conversion or the correctness of the JSON deserializer.
-/
namespace EmonStreamScalar
open RV2Lean Machine.RiscV EmonBinary EmonWindows EmonStream

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def romInput (b : C3.Board) := do
  let loaded ← C3.run asFloat b [.run,.run,.run,.run]
  C3.run unsignedToFloat loaded [.run,.run]

private theorem word {v : Nat} (h : v < modulus) : mask (mask v) = v := by
  simp only [mask,Nat.mod_eq_of_lt h]

theorem unsignedPath {b : C3.Board} {u : Nat}
    (site : b.cpu.pc = 0x42011590) (ready : live b)
    (tag : read b.cpu 9 = 10) (value : C3.load b (addr b.cpu 10 0) 4 = some u)
    (valid : u < modulus) :
    ∃ v, romInput b = some v ∧ v.cpu.pc = 0x40000810 ∧
      read v.cpu 1 = 0x420115dc ∧ read v.cpu 10 = u ∧ live v ∧
      read v.cpu 2 = read b.cpu 2 ∧ v.regions = b.regions ∧ v.writes = b.writes := by
  let a := put b 0x42011592 15 10
  let c := pc a 0x42011596
  let d := ld c 0x42011598 10 (addr b.cpu 10 0) 4 u
  let e := pc d 0x420115d4
  let f := put e 0x420115d8 1 (0x420115d4+0xfdfef*4096)
  let v := put f 0x40000810 1 0x420115dc
  have sa : C3.step asFloat b .run = some a := by
    rw [decoded asFloat b 0x42011590 2 (.addi 15 0 10) site ready (by decide +kernel) (by decide +kernel)]
    have clean : (next (write b.cpu 15 (unsigned (signed32 (read b.cpu 0) + 10)))).trap = none :=
      trapFree ready
    simp only [C3.execute,C.execute,Machine.RiscV.exec,C.data,show (2:Nat) ≠ 4 by decide,ite_false,
      Option.map_some,clean,Option.isSome_none,Bool.false_eq_true]
    rw [← clean,site]; rfl
  have sc : C3.step asFloat a .run = some c := by
    rw [decoded asFloat a 0x42011592 4 (.bne 9 15 (-14)) rfl ready (by decide +kernel) (by decide +kernel)]
    have same : read a.cpu 9 = read a.cpu 15 := tag
    simp only [C3.execute,C.execute,C.choose,ite_eq_right (not_not_intro same)]; rfl
  have sd : C3.step asFloat c .run = some d := by
    rw [decoded asFloat c 0x42011596 2 (.lw 10 10 0) rfl ready (by decide +kernel) (by decide +kernel)]
    have loaded : C3.load c (addr c.cpu 10 0) 4 = some u := value
    simp only [C3.execute,C3.readMem,loaded]; rfl
  have se : C3.step asFloat d .run = some e := by
    rw [decoded asFloat d 0x42011598 2 (.jal 0 60) rfl ready (by decide +kernel) (by decide +kernel)]
    have target : unsigned (Int.ofNat d.cpu.pc + 60) = 0x420115d4 := by
      rw [show d.cpu.pc = 0x42011598 from rfl]; decide +kernel
    simp only [C3.execute,C.execute,C.jumpTo,target,show (0x420115d4:Nat)%2 = 0 from rfl,
      ite_true,Option.map_some]
    rfl
  have sf : C3.step unsignedToFloat e .run = some f := by
    rw [decoded unsignedToFloat e 0x420115d4 4 (.auipc 1 0xfdfef) rfl ready (by decide +kernel) (by decide +kernel)]
    rfl
  have sv : C3.step unsignedToFloat f .run = some v := by
    rw [decoded unsignedToFloat f 0x420115d8 4 (.jalr 1 1 572) rfl ready (by decide +kernel) (by decide +kernel)]
    have target : (addr f.cpu 1 572 &&& 0xfffffffe) = 0x40000810 := by
      rw [addr,show read f.cpu 1 = 0x400005d4 from rfl]; decide +kernel
    simp only [C3.execute,C.execute,C.jumpTo,target,show (0x40000810:Nat)%2 = 0 from rfl,
      ite_true,Option.map_some]
    rfl
  refine ⟨v,?_,rfl,rfl,word valid,ready,rfl,rfl,rfl⟩
  simp [romInput,C3.run,List.foldlM,sa,sc,sd,se,sf,sv]


structure Frame (b : C3.Board) (slot saved sensorPtr : Nat) : Prop where
  link : C3.load b (addr b.cpu 2 28) 4 = some 0x420117d6
  cursor : C3.load b (addr b.cpu 2 24) 4 = some slot
  s1 : C3.load b (addr b.cpu 2 20) 4 = some saved
  device : C3.load b (unsigned (signed32 (mask (mask slot)) + 4)) 4 = some sensorPtr

def callPublish (b : C3.Board) := do
  let converted ← C3.run unsignedToFloat b (List.replicate 5 .run)
  C3.run sensor converted [.run,.run,.run]

theorem epilogue {b : C3.Board} {slot saved sensorPtr : Nat}
    (site : b.cpu.pc = 0x420115dc) (ready : live b)
    (frame : Frame b slot saved sensorPtr) :
    ∃ v, callPublish b = some v ∧ v.cpu.pc = 0x42017e3e ∧
      read v.cpu 1 = 0x420117de ∧ read v.cpu 10 = mask sensorPtr ∧
      read v.cpu 11 = read b.cpu 10 ∧ read v.cpu 8 = mask slot ∧
      v.regions = b.regions ∧ v.writes = b.writes := by
  let a := ld b 0x420115de 1 (addr b.cpu 2 28) 4 0x420117d6
  let c := ld a 0x420115e0 8 (addr b.cpu 2 24) 4 slot
  let d := ld c 0x420115e2 9 (addr b.cpu 2 20) 4 saved
  let ptr := unsigned (signed32 (read d.cpu 2) + 32)
  let e := put d 0x420115e4 2 ptr
  let f := pc e 0x420117d6
  let g := put f 0x420117d8 11 (0+read f.cpu 10)
  let h := ld g 0x420117da 10 (addr g.cpu 8 4) 4 sensorPtr
  let v := put h 0x42017e3e 1 0x420117de
  have sa : C3.step unsignedToFloat b .run = some a := by
    rw [decoded unsignedToFloat b 0x420115dc 2 (.lw 1 2 28) site ready (by decide +kernel) (by decide +kernel)]
    simp only [C3.execute,C3.readMem,frame.link]
    change some (ld b (mask (b.cpu.pc+2)) 1 (addr b.cpu 2 28) 4 0x420117d6) = _
    rw [site]; rfl
  have sc : C3.step unsignedToFloat a .run = some c := by
    rw [decoded unsignedToFloat a 0x420115de 2 (.lw 8 2 24) rfl ready (by decide +kernel) (by decide +kernel)]
    have slotRead : C3.load a (addr a.cpu 2 24) 4 = some slot := frame.cursor
    simp only [C3.execute,C3.readMem,slotRead]; rfl
  have sd : C3.step unsignedToFloat c .run = some d := by
    rw [decoded unsignedToFloat c 0x420115e0 2 (.lw 9 2 20) rfl ready (by decide +kernel) (by decide +kernel)]
    have savedRead : C3.load c (addr c.cpu 2 20) 4 = some saved := frame.s1
    simp only [C3.execute,C3.readMem,savedRead]; rfl
  have se : C3.step unsignedToFloat d .run = some e := by
    rw [decoded unsignedToFloat d 0x420115e2 2 (.addi 2 2 32) rfl ready (by decide +kernel) (by decide +kernel)]
    have clean : (next (write d.cpu 2 (unsigned (signed32 (read d.cpu 2)+32)))).trap = none :=
      trapFree ready
    simp only [C3.execute,C.execute,Machine.RiscV.exec,C.data,show (2:Nat) ≠ 4 by decide,ite_false,
      Option.map_some,clean,Option.isSome_none,Bool.false_eq_true]
    rw [← clean]; rfl
  have sf : C3.step unsignedToFloat e .run = some f := by
    rw [decoded unsignedToFloat e 0x420115e4 2 (.jalr 0 1 0) rfl ready (by decide +kernel) (by decide +kernel)]
    have target : (addr e.cpu 1 0 &&& 0xfffffffe) = 0x420117d6 := by
      rw [addr,show read e.cpu 1 = 0x420117d6 from rfl]; decide +kernel
    simp only [C3.execute,C.execute,C.jumpTo,target,show (0x420117d6:Nat)%2 = 0 from rfl,
      ite_true,Option.map_some]; rfl
  have sg : C3.step sensor f .run = some g := by
    rw [decoded sensor f 0x420117d6 2 (.add 11 0 10) rfl ready (by decide +kernel) (by decide +kernel)]
    have clean : (next (write f.cpu 11 (0+read f.cpu 10))).trap = none := trapFree ready
    simp only [C3.execute,C.execute,Machine.RiscV.exec,show read f.cpu 0 = 0 from rfl,C.data,
      show (2:Nat) ≠ 4 by decide,ite_false,Option.map_some,clean,Option.isSome_none,Bool.false_eq_true]
    rw [← clean]; rfl
  have sh : C3.step sensor g .run = some h := by
    rw [decoded sensor g 0x420117d8 2 (.lw 10 8 4) rfl ready (by decide +kernel) (by decide +kernel)]
    have sensorRead : C3.load g (addr g.cpu 8 4) 4 = some sensorPtr := frame.device
    simp only [C3.execute,C3.readMem,sensorRead]; rfl
  have sv : C3.step sensor h .run = some v := by
    rw [decoded sensor h 0x420117da 4 (.jal 1 0x6664) rfl ready (by decide +kernel) (by decide +kernel)]
    have target : unsigned (Int.ofNat h.cpu.pc + 0x6664) = 0x42017e3e := by
      rw [show h.cpu.pc = 0x420117da from rfl]; decide +kernel
    simp only [C3.execute,C.execute,C.jumpTo,target,show (0x42017e3e:Nat)%2 = 0 from rfl,
      ite_true,Option.map_some]; rfl
  refine ⟨v,?_,rfl,rfl,?_,?_,?_,rfl,rfl⟩
  · simp [callPublish,C3.run,List.foldlM,sa,sc,sd,se,sf,sg,sh,sv]
  · change mask (mask sensorPtr) = _; simp [mask]
  · change mask (mask (0+read b.cpu 10)) = _; simp [Machine.RiscV.read,mask]
  · change mask (mask slot) = _; simp [mask]


/-- ROM contract for __floatunsisf. The argument comes from the actual
load and its link is the one installed by the call instruction. -/
def throughROM (b : C3.Board) (convert : Nat → Nat) : Option C3.Board := do
  let entered ← romInput b
  let back ← resume 0x40000810 (convert (read entered.cpu 10)) entered
  callPublish back

/-- For any loaded unsigned word, the caller forwards exactly the ROM
result bits to the sensor stored in its saved slot. The slot and
conversion contract are explicit, with no assumption of exact rounding. -/
theorem unsignedToPublication {b : C3.Board} {u slot saved sensorPtr : Nat}
    (convert : Nat → Nat)
    (site : b.cpu.pc = 0x42011590) (ready : live b)
    (tag : read b.cpu 9 = 10) (value : C3.load b (addr b.cpu 10 0) 4 = some u)
    (valid : u < modulus) (frame : Frame b slot saved sensorPtr) :
    ∃ v, throughROM b convert = some v ∧ v.cpu.pc = 0x42017e3e ∧
      read v.cpu 1 = 0x420117de ∧ read v.cpu 10 = mask sensorPtr ∧
      read v.cpu 11 = mask (convert u) ∧ read v.cpu 8 = mask slot ∧
      v.regions = b.regions ∧ v.writes = b.writes := by
  obtain ⟨rom,run,atROM,link,argument,ok,stack,regions,writes⟩ :=
    unsignedPath site ready tag value valid
  let back := put rom 0x420115dc 10 (convert u)
  have returned : resume 0x40000810 (convert (read rom.cpu 10)) rom = some back := by
    simp [resume, atROM, link, argument, guard, back, put]
  have memory (p : Nat) : C3.load back p 4 = C3.load b p 4 := by
    change C3.load rom p 4 = _
    simp only [C3.load,C3.mapped,C3.byteAt,regions,writes];rfl
  have addrEq (i : Int) : addr back.cpu 2 i = addr b.cpu 2 i := by
    change addr rom.cpu 2 i = _
    rw [addr,stack];rfl
  have post : Frame back slot saved sensorPtr := by
    constructor
    · rw [memory,addrEq]; exact frame.link
    · rw [memory,addrEq]; exact frame.cursor
    · rw [memory,addrEq]; exact frame.s1
    · rw [memory]; exact frame.device
  obtain ⟨v,done,atPublish,after,device,bits,selected,reg,w⟩ :=
    epilogue (b:=back) rfl ok post
  refine ⟨v,?_,atPublish,after,device,?_,selected,reg.trans regions,w.trans writes⟩
  · unfold throughROM; rw [run]; simp [returned,done]
  · rw [bits]; change mask (mask (convert u)) = _; simp [mask]

#print axioms unsignedToPublication
end EmonStreamScalar
