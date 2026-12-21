import EmonStreamLoop
import EmonTimerCore

/-!
EM-D receive across successive availability reports. Each poll executes
the virtual dispatch and the instructions returning the count to s4.
When the count runs out, the branch out of the read loop is executed.
Resumption at the next poll is a scheduler model, preserving RAM and stack.
-/
namespace EmonStream
open RV2Lean Machine.RiscV EmonBinary EmonStreamWindows
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option Elab.async false

def poll (b : C3.Board) (n : Nat) : Option C3.Board := do
  let call ← C3.run receive b (List.replicate 5 .run)
  guard (reg call 10 == uart)
  let back ← resume 0x4201808c n call
  C3.run receive back (List.replicate 5 .run)

private theorem countReturn (b : C3.Board) (n : Nat) (word : n < modulus)
    (site : b.cpu.pc = 0x42011260) (ok : live b) (arg : reg b 10 = n) :
    ∃ v, C3.run receive b (List.replicate 5 .run) = some v ∧
      v.cpu.pc = 0x42011272 ∧ reg v 20 = n ∧ reg v 8 = reg b 8 ∧ reg v 2 = reg b 2 ∧
      live v ∧ v.regions = b.regions ∧ v.writes = b.writes := by
  let a := b
  let c := put a 0x42011264 15 0x3c0b5000
  let d := put c 0x42011268 25 0x3c0b4ce0
  let e := put d 0x4201126c 15 0x3c0b5000
  let f := put e 0x4201126e 20 (0+reg e 10)
  let v := put f 0x42011272 26 0x3c0b4db0
  have sa : C3.step receive a .run = some c := by
    rw [decoded receive a 0x42011260 4 (.lui 15 0x3c0b5) site ok (by decide +kernel) (by decide +kernel)]
    have eq : a.cpu.pc = 0x42011260 := site
    simp only [C3.execute,C.execute,C.data,Machine.RiscV.exec,write,next,eq]
    rfl
  have sc : C3.step receive c .run = some d := by
    rw [decoded receive c 0x42011264 4 (.addi 25 15 (-800)) rfl ok (by decide +kernel) (by decide +kernel)]
    exact EmonTimer.plus (b:=c) (rd:=25) (rs:=15) (EmonTimer.shiftAddr
      (show read c.cpu 15 = 0x3c0b5000 from rfl) (by decide) (by decide) (by decide)) rfl
  have sd : C3.step receive d .run = some e := by
    rw [decoded receive d 0x42011268 4 (.lui 15 0x3c0b5) rfl ok (by decide +kernel) (by decide +kernel)]
    rfl
  have se : C3.step receive e .run = some f := by
    rw [decoded receive e 0x4201126c 2 (.add 20 0 10) rfl ok (by decide +kernel) (by decide +kernel)]
    have clear : (next (write e.cpu 20 (0+read e.cpu 10))).trap = none := trapFree (b:=e) ok
    simp only [C3.execute,C.execute,Machine.RiscV.exec,show read e.cpu 0 = 0 from rfl,C.data,
      show (2 : Nat) ≠ 4 by decide,ite_false,Option.map_some,clear,Option.isSome_none,Bool.false_eq_true]
    rw [←clear]
    rfl
  have sf : C3.step receive f .run = some v := by
    rw [decoded receive f 0x4201126e 4 (.addi 26 15 (-592)) rfl ok (by decide +kernel) (by decide +kernel)]
    exact EmonTimer.plus (b:=f) (rd:=26) (rs:=15) (EmonTimer.shiftAddr
      (show read f.cpu 15 = 0x3c0b5000 from rfl) (by decide) (by decide) (by decide)) rfl
  refine ⟨v,?_,rfl,?_,rfl,rfl,ok,rfl,rfl⟩
  · change C3.run receive a (List.replicate 5 .run) = some v
    simp [C3.run,List.foldlM,sa,sc,sd,se,sf]
  · change mask (mask (0 + reg b 10)) = n
    simp only [arg,Nat.zero_add,mask,Nat.mod_eq_of_lt word]

theorem pollCorrect {b prev pending n} (h : Ready b prev pending) (slot : PollSlot b)
    (site : b.cpu.pc = 0x42011254) (word : n < modulus) :
    ∃ v, poll b n = some v ∧ Ready v prev n ∧ PollSlot v ∧
      v.cpu.pc = 0x42011272 ∧ rawCallback v = rawCallback b := by
  let a := ld b 0x42011256 10 (obj+8) 4 uart
  let c := put a 0x4201125a 23 1026
  let d := ld c 0x4201125c 15 uart 4 uartDispatch
  let e := ld d 0x4201125e 15 (uartDispatch+12) 4 0x4201808c
  let f := put e 0x4201808c 1 0x42011260
  have sa : C3.step receive b .run = some a := by
    rw [decoded receive b 0x42011254 2 (.lw 10 8 8) site h.ok (by decide +kernel) (by decide +kernel)]
    have addrEq : addr b.cpu 8 8 = obj+8 := by rw [addr,h.base]; rfl
    simp only [C3.execute,C3.readMem,addrEq,h.device.receiver]
    change some (ld b (mask (b.cpu.pc+2)) 10 (obj+8) 4 uart) = _
    rw [site]; rfl
  have sc : C3.step receive a .run = some c := by
    rw [decoded receive a 0x42011256 4 (.addi 23 0 1026) rfl h.ok (by decide +kernel) (by decide +kernel)]
    simp only [C3.execute,C.execute,C.data,Machine.RiscV.exec,show read a.cpu 0 = 0 from rfl,ite_true]
    rfl
  have sd : C3.step receive c .run = some d := by
    rw [decoded receive c 0x4201125a 2 (.lw 15 10 0) rfl h.ok (by decide +kernel) (by decide +kernel)]
    have load : C3.load c (addr c.cpu 10 0) 4 = some uartDispatch := h.device.table
    simp only [C3.execute,C3.readMem,load]; rfl
  have se : C3.step receive d .run = some e := by
    rw [decoded receive d 0x4201125c 2 (.lw 15 15 12) rfl h.ok (by decide +kernel) (by decide +kernel)]
    have load : C3.load d (addr d.cpu 15 12) 4 = some 0x4201808c := slot.2
    simp only [C3.execute,C3.readMem,load]; rfl
  have sf : C3.step receive e .run = some f := by
    rw [decoded receive e 0x4201125e 2 (.jalr 1 15 0) rfl h.ok (by decide +kernel) (by decide +kernel)]
    have target : (addr e.cpu 15 0 &&& 0xfffffffe) = 0x4201808c := by
      rw [addr, show read e.cpu 15 = 0x4201808c from rfl]; decide +kernel
    simp only [C3.execute,C.execute,C.jumpTo,target,
      show (0x4201808c:Nat) % 2 = 0 from rfl,ite_true,Option.map_some]
    rfl
  have call : C3.run receive b (List.replicate 5 .run) = some f := by
    simp [C3.run,List.foldlM,sa,sc,sd,se,sf]
  let back := put f 0x42011260 10 n
  have answer : resume 0x4201808c n f = some back := rfl
  have value : reg back 10 = n := by simp [reg,back,put,Machine.RiscV.read,write,mask,Nat.mod_eq_of_lt word]
  obtain ⟨v,path,pcv,left,base,spv,ok,regions,writes⟩ := countReturn back n word rfl h.ok value
  change reg v 2 = reg b 2 at spv
  change v.regions = b.regions at regions
  change v.writes = b.writes at writes
  have keep (a k : Nat) : C3.load v a k = C3.load b a k := by
    simp only [C3.load,C3.mapped,C3.byteAt,regions,writes]
    rfl
  refine ⟨v,?_,⟨ok,base.trans h.base,left,spv.symm ▸ h.layout,h.bounded,?_,
    ⟨(keep _ _).trans h.device.receiver,(keep _ _).trans h.device.table,
      (keep _ _).trans h.device.method⟩,⟨?_,(keep _ _).trans h.buf.len,?_⟩⟩,
    ⟨spv.symm ▸ slot.1,(keep _ _).trans slot.2⟩,pcv,keep _ _⟩
  · unfold poll; rw [call]; exact path
  · intro i hi; unfold C3.mapped; rw [regions,spv]; exact h.stack i hi
  · unfold permits C3.mapped; rw [regions]; exact h.buf.room
  · intro i hi; simp only [C3.byteAt,writes,regions]; exact h.buf.data _ hi

/-- Drain one availability report containing no LF. The final zero-count
branch leaves the receive loop at 0x420111e2, including for an empty poll. -/
def drain (b : C3.Board) (xs : List Nat) : Option C3.Board :=
  if xs = [] then C3.step receive b .run else do
    let a ← requestArray b (xs.take 64)
    let v ← walk a (xs.take 64)
    drain v (xs.drop 64)
termination_by xs.length
decreasing_by rw [List.length_drop]; have := List.length_pos_iff.mpr (by assumption : xs ≠ []); omega

theorem drainCorrect {b prev} {xs : List Nat}
    (h : Ready b prev xs.length) (site : b.cpu.pc = 0x42011272)
    (slot : PollSlot b) (word : xs.length < modulus)
    (valid : ∀ x ∈ xs, x < 256 ∧ x ≠ 10) (bound : (prev ++ payload xs).length ≤ 1024) :
    ∃ v, drain b xs = some v ∧ Ready v (prev ++ payload xs) 0 ∧
      PollSlot v ∧ v.cpu.pc = 0x420111e2 ∧ rawCallback v = rawCallback b := by
  rw [drain]
  split
  · subst xs
    have zero : read b.cpu 20 = 0 := h.left
    have step : C3.step receive b .run = some (pc b 0x420111e2) := by
      rw [decoded receive b 0x42011272 4 (.beq 20 0 (-144)) site h.ok (by decide +kernel) (by decide +kernel)]
      simp only [C3.execute,C.execute,C.choose,zero,show read b.cpu 0 = 0 from rfl,ite_true,branch,site]
      rfl
    refine ⟨_,step,?_,slot,rfl,rfl⟩
    simp only [payload,List.filter_nil,List.append_nil]
    exact ⟨h.ok,h.base,h.left,h.layout,h.bounded,h.stack,
      ⟨h.device.receiver,h.device.table,h.device.method⟩,⟨h.buf.room,h.buf.len,h.buf.data⟩⟩
  · rename_i ne
    have pos := List.length_pos_iff.mpr ne
    have allowed : ∀ x ∈ xs.take 64, x < 256 ∧ x ≠ 10 :=
      fun x hx => valid x (List.mem_of_mem_take hx)
    have shape : prev ++ payload xs = (prev ++ payload (xs.take 64)) ++ payload (xs.drop 64) := by
      rw [List.append_assoc]
      unfold payload
      rw [← List.filter_append,List.take_append_drop]
    rw [shape] at bound ⊢
    obtain ⟨a,first,callRaw,carry,now⟩ := requestArrayFramed h site pos word
      (show (xs.take 64).length = _ by rw [List.length_take]; omega)
      (fun x hx => (allowed x hx).1)
    obtain ⟨v,run,walkRaw,preserve,more⟩ := walkFramed (b:=a) (prev:=prev)
      (pending:=xs.length-min xs.length 64) (rest:=[]) (by rw [List.append_nil]; exact now)
      allowed (by rw [List.length_append] at bound; omega)
    rw [show xs.length-min xs.length 64 = (xs.drop 64).length by rw [List.length_drop]; omega] at more
    obtain ⟨out,done,ready,table,exit,raw⟩ := drainCorrect (xs:=xs.drop 64) more.toReady more.site
      (preserve (carry slot)) (by rw [List.length_drop]; omega)
      (fun y hy => valid y (List.mem_of_mem_drop hy)) bound
    exact ⟨out,by simp [first,run,done],ready,table,exit,raw.trans (walkRaw.trans callRaw)⟩
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

/-- Model serialized re-entry after each drained batch. No memory, stack,
or saved line length is replaced between polls. -/
def reports (b : C3.Board) (last : List Nat) : List (List Nat) → Option C3.Board
  | [] => do
    let a ← poll b (last.length+1)
    receiveBatch a last
  | xs::rest => do
    let a ← poll b xs.length
    let v ← drain a xs
    guard (v.cpu.pc == 0x420111e2)
    reports (pc v 0x42011254) last rest

theorem reportsCorrect {b prev pending} {last : List Nat} (batches : List (List Nat))
    (h : Ready b prev pending) (site : b.cpu.pc = 0x42011254) (slot : PollSlot b)
    (word : ∀ xs ∈ batches, xs.length < modulus) (finalWord : last.length+1 < modulus)
    (valid : ∀ x ∈ batches.flatten ++ last, x < 256 ∧ x ≠ 10)
    (bound : (prev ++ payload (batches.flatten ++ last)).length ≤ 1024) :
    ∃ v, reports b last batches = some v ∧ Complete v (prev ++ payload (batches.flatten ++ last)) ∧
      rawCallback v = rawCallback b := by
  induction batches generalizing b prev pending with
  | nil =>
    simp only [List.flatten_nil,List.nil_append] at valid bound ⊢
    obtain ⟨a,run,ready,_,first,raw⟩ := pollCorrect h slot site finalWord
    obtain ⟨v,done,complete,keep⟩ := batchCorrect ready first finalWord valid bound
    exact ⟨v,by rw [reports,run]; exact done,complete,keep.trans raw⟩
  | cons xs rest ih =>
    simp only [List.flatten_cons,List.append_assoc] at valid
    have shape : prev ++ payload ((xs::rest).flatten ++ last) =
        (prev ++ payload xs) ++ payload (rest.flatten ++ last) := by
      simp only [List.flatten_cons,List.append_assoc,payload,List.filter_append]
    rw [shape] at bound ⊢
    have small := word xs (by simp)
    obtain ⟨a,run,ready,table,first,raw⟩ := pollCorrect h slot site small
    obtain ⟨v,drained,more,carry,exit,keep⟩ := drainCorrect ready first table small
      (fun x hx => valid x (List.mem_append_left _ hx)) (by rw [List.length_append] at bound; omega)
    have resumed : Ready (pc v 0x42011254) (prev ++ payload xs) 0 :=
      ⟨more.ok,more.base,more.left,more.layout,more.bounded,more.stack,
        ⟨more.device.receiver,more.device.table,more.device.method⟩,
        ⟨more.buf.room,more.buf.len,more.buf.data⟩⟩
    obtain ⟨out,done,complete,same⟩ := ih resumed rfl carry (fun ys hy => word ys (by simp [hy]))
      (fun x hx => valid x (List.mem_append_right _ hx)) bound
    exact ⟨out,by simp [reports,run,drained,exit,guard,done],complete,same.trans (keep.trans raw)⟩

def pollFixture := pc (batchFixture 0) 0x42011254

/-- Every finite partition into word-sized reports, including arbitrary
empty reports before a final report containing at least LF. Each report
is split by the actual compiled 64-byte limit. -/
theorem reportsToJSON {last tail : List Nat} (batches : List (List Nat))
    (word : ∀ xs ∈ batches, xs.length < modulus) (finalWord : last.length+1 < modulus)
    (valid : Eligible (batches.flatten ++ last))
    (json : payload (batches.flatten ++ last) = 123::tail) :
    ∃ final, reports pollFixture last batches = some final ∧ Complete final (123::tail) ∧
      ∃ v, toJSON final = some v ∧ v.cpu.pc = 0x42010ef0 ∧ read v.cpu 1 = 0x42011320 ∧
        read v.cpu 10 = obj ∧ read v.cpu 11 = line ∧ read v.cpu 12 = (123::tail).length ∧
        bytes v (123::tail) ∧ C3.byteAt v (line+(123::tail).length) = some (C3.tx 0) := by
  obtain ⟨h,_,noneRegistered,_⟩ := batchFixtureReady (n:=0) (by decide)
  have ready : Ready pollFixture [] 0 :=
    ⟨h.ok,h.base,h.left,h.layout,h.bounded,h.stack,
      ⟨h.device.receiver,h.device.table,h.device.method⟩,⟨h.buf.room,h.buf.len,h.buf.data⟩⟩
  have slot : PollSlot pollFixture := ⟨by decide +kernel,rfl⟩
  obtain ⟨final,run,complete,raw⟩ := reportsCorrect batches ready rfl slot word finalWord
    valid.regular (by simpa using valid.bounded)
  rw [List.nil_append,json] at complete
  exact ⟨final,run,complete,jsonEntry complete (raw.trans noneRegistered)⟩

#print axioms pollCorrect
#print axioms drainCorrect
#print axioms reportsCorrect
#print axioms reportsToJSON
end EmonStream
