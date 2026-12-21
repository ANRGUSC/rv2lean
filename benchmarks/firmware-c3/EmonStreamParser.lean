import EmonStreamChunks

/-! Connect every nonempty completed line to logging and the JSON parser
entry. The logger return is a model. No raw-data handler is registered in
the selected state. The parser entry theorem makes no parsing assumption. -/
namespace EmonStream
open RV2Lean Machine.RiscV EmonBinary EmonWindows EmonStreamWindows
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

private theorem move (img : C.Image) (b : C3.Board) (d src : Reg) (ok : live b)
    (decode : C3.step img b .run = C3.execute b 2 (.add d 0 src))
    (returnPC : Nat) (link : mask (b.cpu.pc+2) = returnPC) :
    C3.step img b .run = some (put b returnPC d (0+read b.cpu src)) := by
  have clear : (next (write b.cpu d (0+read b.cpu src))).trap = none := by
    unfold next write
    split <;> exact trapFree ok
  rw [decode]
  simp only [C3.execute, C.execute, Machine.RiscV.exec, show read b.cpu 0 = 0 from rfl, C.data,
    show (2 : Nat) ≠ 4 by decide, ite_false, Option.map_some, clear, Option.isSome_none,
    Bool.false_eq_true, link]
  rw [← clear]; rfl

/-- The completed line, with the reset length in RAM, reaches logging.
Nonemptiness is required by the compiled zero-length check. -/
theorem reachesLog {b xs} (state : Complete b xs) (nonempty : xs.length ≠ 0) :
    ∃ out, C3.run ingest b (List.replicate 11 .run) = some out ∧
      out.cpu.pc = 0x4200f380 ∧ read out.cpu 1 = 0x42011306 ∧
      read out.cpu 8 = obj ∧ read out.cpu 9 = xs.length ∧
      read out.cpu 19 = line ∧ live out ∧ out.regions = b.regions ∧ out.writes = b.writes := by
  have ok := state.ready
  let a := ld b 0x420112de 14 count 2 0
  let c := put a 0x420112e2 15 1025
  let d := pc c 0x420112f0
  let e := pc d 0x420112f4
  let f := pc e 0x420112f6
  let g := put f 0x420112f8 14 (0+read f.cpu 19)
  let h := put g 0x420112fa 13 (0+read g.cpu 26)
  let i := put h 0x420112fe 12 135
  let j := put i 0x42011300 11 (0+read i.cpu 25)
  let k := put j 0x42011302 10 5
  let out := put k 0x4200f380 1 0x42011306
  have sa : C3.step ingest b .run = some a := by
    rw [decoded ingest b 0x420112da 4 (.lhu 14 8 1058) state.atExit ok (by decide +kernel) (by decide +kernel)]
    have addrEq : addr b.cpu 8 1058 = count := by rw [addr,state.base]; rfl
    simp only [C3.execute,C3.readMem,addrEq,state.cleared.len]
    change some (ld b (mask (b.cpu.pc+4)) 14 count 2 0) = _
    rw [state.atExit]; rfl
  have sc : C3.step ingest a .run = some c := by
    rw [decoded ingest a 0x420112de 4 (.addi 15 0 1025) rfl ok (by decide +kernel) (by decide +kernel)]
    rfl
  have sd : C3.step ingest c .run = some d := by
    rw [decoded ingest c 0x420112e2 4 (.bne 14 15 14) rfl ok (by decide +kernel) (by decide +kernel)]
    rfl
  have se : C3.step ingest d .run = some e := by
    rw [decoded ingest d 0x420112f0 4 (.beq 19 0 78) rfl ok (by decide +kernel) (by decide +kernel)]
    have ne : read d.cpu 19 ≠ read d.cpu 0 :=
      by change read b.cpu 19 ≠ 0; rw [state.pointer]; decide
    simp only [C3.execute,C.execute,C.choose,ite_eq_right ne]; rfl
  have sf : C3.step ingest e .run = some f := by
    rw [decoded ingest e 0x420112f4 2 (.beq 9 0 74) rfl ok (by decide +kernel) (by decide +kernel)]
    have ne : read e.cpu 9 ≠ read e.cpu 0 := by change read b.cpu 9 ≠ 0; rw [state.length]; exact nonempty
    simp only [C3.execute,C.execute,C.choose,ite_eq_right ne]; rfl
  have sg : C3.step ingest f .run = some g :=
    move ingest f 14 19 ok (decoded ingest f 0x420112f6 2 (.add 14 0 19) rfl ok
      (by decide +kernel) (by decide +kernel)) 0x420112f8 rfl
  have sh : C3.step ingest g .run = some h :=
    move ingest g 13 26 ok (decoded ingest g 0x420112f8 2 (.add 13 0 26) rfl ok
      (by decide +kernel) (by decide +kernel)) 0x420112fa rfl
  have si : C3.step ingest h .run = some i := by
    rw [decoded ingest h 0x420112fa 4 (.addi 12 0 135) rfl ok (by decide +kernel) (by decide +kernel)]
    rfl
  have sj : C3.step ingest i .run = some j :=
    move ingest i 11 25 ok (decoded ingest i 0x420112fe 2 (.add 11 0 25) rfl ok
      (by decide +kernel) (by decide +kernel)) 0x42011300 rfl
  have sk : C3.step ingest j .run = some k := by
    rw [decoded ingest j 0x42011300 2 (.addi 10 0 5) rfl ok (by decide +kernel) (by decide +kernel)]
    have clear : (next (write j.cpu 10 (unsigned (signed32 (read j.cpu 0) + 5)))).trap = none :=
      trapFree ok
    simp only [C3.execute,C.execute,Machine.RiscV.exec,C.data,show (2:Nat) ≠ 4 by decide,ite_false,
      Option.map_some,clear,Option.isSome_none,Bool.false_eq_true]
    rw [← clear]; rfl
  have sout : C3.step ingest k .run = some out := by
    rw [decoded ingest k 0x42011302 4 (.jal 1 (-8066)) rfl ok (by decide +kernel) (by decide +kernel)]
    have target : unsigned (Int.ofNat k.cpu.pc + (-8066)) = 0x4200f380 := by
      rw [show k.cpu.pc = 0x42011302 from rfl]; decide +kernel
    simp only [C3.execute,C.execute,C.jumpTo,target,
      show (0x4200f380:Nat) % 2 = 0 from rfl,ite_true,Option.map_some]
    rfl
  refine ⟨out,?_,rfl,rfl,state.base,state.length,state.pointer,ok,rfl,rfl⟩
  simp [C3.run,List.foldlM,sa,sc,sd,se,sf,sg,sh,si,sj,sk,sout]

def caller (b : C3.Board) := do
  let log ← C3.run ingest b (List.replicate 11 .run)
  let back ← resume 0x4200f380 0 log
  C3.run ingest back [.run,.run]

theorem resumed {b xs} (state : Complete b xs) (nonempty : xs.length ≠ 0)
    (noneRegistered : C3.load b (obj+16) 4 = some 0) :
    ∃ out, caller b = some out ∧ out.cpu.pc = 0x4201130a ∧
      read out.cpu 8 = obj ∧ read out.cpu 9 = xs.length ∧
      read out.cpu 19 = line ∧ live out ∧ out.regions = b.regions ∧ out.writes = b.writes := by
  obtain ⟨log,hr,site,link,base,n,p,ok,regions,w⟩ := reachesLog state nonempty
  let a := put log 0x42011306 10 0
  let c := ld a 0x42011308 15 (obj+16) 4 0
  let d := pc c 0x4201130a
  have returned : resume 0x4200f380 0 log = some a := by
    simp [resume, site, link, guard, a, put]
  have sc : C3.step ingest a .run = some c := by
    rw [decoded ingest a 0x42011306 2 (.lw 15 8 16) rfl ok (by decide +kernel) (by decide +kernel)]
    have addrEq : addr a.cpu 8 16 = obj+16 := by
      change addr log.cpu 8 16 = _
      rw [addr, base]; rfl
    have load : C3.load a (obj+16) 4 = some 0 := by
      change C3.load log (obj+16) 4 = _
      simp only [C3.load,C3.mapped,C3.byteAt,w,regions]; exact noneRegistered
    simp only [C3.execute,C3.readMem,addrEq,load]
    rfl
  have sd : C3.step ingest c .run = some d := by
    rw [decoded ingest c 0x42011308 2 (.bne 15 0 124) rfl ok (by decide +kernel) (by decide +kernel)]
    rfl
  refine ⟨d,?_,rfl,base,n,p,ok,regions,w⟩
  unfold caller
  rw [hr]
  simp [returned,C3.run,List.foldlM,sc,sd]


def toJSON (b : C3.Board) := do
  let back ← caller b
  C3.run chooseParser back (List.replicate 7 .run)

/-- For every line beginning with an opening brace, the actual JSON
entry receives the object, the full assembled buffer and its exact length. -/
theorem jsonEntry {b tail} (state : Complete b (123::tail))
    (noneRegistered : C3.load b (obj+16) 4 = some 0) :
    ∃ v, toJSON b = some v ∧ v.cpu.pc = 0x42010ef0 ∧ read v.cpu 1 = 0x42011320 ∧
      read v.cpu 10 = obj ∧ read v.cpu 11 = line ∧ read v.cpu 12 = (123::tail).length ∧
      bytes v (123::tail) ∧ C3.byteAt v (line+(123::tail).length) = some (C3.tx 0) := by
  obtain ⟨a,hr,p,base,n,buf,ok,regions,w⟩ := resumed state (by simp) noneRegistered
  have first : C3.byteAt a (line+0) = some (C3.tx 123) := by
    simp only [C3.byteAt,w,regions]
    exact state.data 0 (by simp)
  have mapped : C3.mapped a (line+0) 1 false = true := by
    have m := state.cleared.room.2 0 (by decide)
    simp [C3.mapped,regions,List.any_eq_true] at m ⊢
    obtain ⟨h,d,hd,hs,_⟩ := m
    exact ⟨h,d,hd,hs⟩
  have opened : C3.load a line 1 = some 123 := by
    rw [Nat.add_zero] at first mapped
    simp [C3.load,mapped,show List.range 1 = [0] from rfl, first, guard]
    rfl
  let c := ld a 0x4201130e 14 line 1 123
  let d := put c 0x42011312 15 123
  let e := pc d 0x42011316
  let f := put e 0x42011318 12 (0+read e.cpu 9)
  let g := put f 0x4201131a 11 (0+read f.cpu 19)
  let h := put g 0x4201131c 10 (0+read g.cpu 8)
  let v := put h 0x42010ef0 1 0x42011320
  have sc : C3.step chooseParser a .run = some c := by
    rw [decoded chooseParser a 0x4201130a 4 (.lbu 14 19 0) p ok (by decide +kernel) (by decide +kernel)]
    have addrEq : addr a.cpu 19 0 = line := by rw [addr,buf]; rfl
    simp only [C3.execute,C3.readMem,addrEq,opened]
    change some (ld a (mask (a.cpu.pc+4)) 14 line 1 123) = _
    rw [p]; rfl
  have sd : C3.step chooseParser c .run = some d := by
    rw [decoded chooseParser c 0x4201130e 4 (.addi 15 0 123) rfl ok (by decide +kernel) (by decide +kernel)]
    rfl
  have se : C3.step chooseParser d .run = some e := by
    rw [decoded chooseParser d 0x42011312 4 (.bne 14 15 14) rfl ok (by decide +kernel) (by decide +kernel)]
    rfl
  have sf : C3.step chooseParser e .run = some f :=
    move chooseParser e 12 9 ok (decoded chooseParser e 0x42011316 2 (.add 12 0 9) rfl ok
      (by decide +kernel) (by decide +kernel)) 0x42011318 rfl
  have sg : C3.step chooseParser f .run = some g :=
    move chooseParser f 11 19 ok (decoded chooseParser f 0x42011318 2 (.add 11 0 19) rfl ok
      (by decide +kernel) (by decide +kernel)) 0x4201131a rfl
  have sh : C3.step chooseParser g .run = some h :=
    move chooseParser g 10 8 ok (decoded chooseParser g 0x4201131a 2 (.add 10 0 8) rfl ok
      (by decide +kernel) (by decide +kernel)) 0x4201131c rfl
  have sv : C3.step chooseParser h .run = some v := by
    rw [decoded chooseParser h 0x4201131c 4 (.jal 1 (-1068)) rfl ok (by decide +kernel) (by decide +kernel)]
    have target : unsigned (Int.ofNat h.cpu.pc + (-1068)) = 0x42010ef0 := by
      rw [show h.cpu.pc = 0x4201131c from rfl]; decide +kernel
    simp only [C3.execute,C.execute,C.jumpTo,target,
      show (0x42010ef0:Nat) % 2 = 0 from rfl,ite_true,Option.map_some]
    rfl
  have same (i : Nat) : C3.byteAt v i = C3.byteAt b i := by
    change C3.byteAt a i = _
    simp only [C3.byteAt,w,regions]
  refine ⟨v,?_,rfl,rfl,?_,?_,?_, fun i hi => (same _).trans (state.data i hi),
    (same _).trans state.nul⟩
  · unfold toJSON; rw [hr]
    simp [C3.run,List.foldlM,sc,sd,se,sf,sg,sh,sv]
  · change mask (mask (0+read a.cpu 8)) = obj
    rw [base]; rfl
  · change mask (mask (0+read a.cpu 19)) = line
    rw [buf]; rfl
  · change mask (mask (0+read a.cpu 9)) = _
    rw [Nat.zero_add, ← n]
    simp [Machine.RiscV.read,mask]

theorem allChunksToJSON {b chunks last lf final stream tail}
    (old : Buffer b []) (input : chunks.flatten = stream) (valid : Eligible stream)
    (run : Chunks b chunks last) (sample : Sample last lf 10) (done : finish lf = some final)
    (json : payload stream = 123::tail) (noneRegistered : C3.load final (obj+16) 4 = some 0) :
    ∃ v, toJSON final = some v ∧ v.cpu.pc = 0x42010ef0 ∧ read v.cpu 1 = 0x42011320 ∧
      read v.cpu 10 = obj ∧ read v.cpu 11 = line ∧ read v.cpu 12 = (123::tail).length ∧
      bytes v (123::tail) ∧ C3.byteAt v (line+(123::tail).length) = some (C3.tx 0) := by
  have complete := chunkIndependent old input valid run sample done
  rw [json] at complete
  exact jsonEntry complete noneRegistered

#print axioms allChunksToJSON
end EmonStream
