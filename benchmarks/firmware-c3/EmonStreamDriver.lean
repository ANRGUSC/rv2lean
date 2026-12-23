import EmonStreamChunks

/-!
EM-D read_array call and return. A nonzero available count leads to a
request for at most 64 bytes into the caller's stack. A successful return
consumes exactly the requested count and selects the first byte. This is
a local call contract. UART implementation effects and the remaining
loop iterations require separate evidence.
-/
namespace EmonStream
open RV2Lean Machine.RiscV EmonBinary EmonStreamWindows
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private theorem mv (b : C3.Board) (d src : Reg) (ok : live b)
    (decode : C3.step receive b .run = C3.execute b 2 (.add d 0 src))
    (returnPC : Nat) (link : mask (b.cpu.pc+2) = returnPC) :
    C3.step receive b .run = some (put b returnPC d (0+read b.cpu src)) := by
  have clear : (next (write b.cpu d (0+read b.cpu src))).trap = none := by
    unfold next write
    split <;> exact trapFree ok
  rw [decode]
  simp only [C3.execute, C.execute, Machine.RiscV.exec, show read b.cpu 0 = 0 from rfl, C.data,
    show (2 : Nat) ≠ 4 by decide, ite_false, Option.map_some, clear, Option.isSome_none,
    Bool.false_eq_true, link]
  rw [← clear]; rfl

private theorem moved (b : C3.Board) (d src : Reg) (p : Nat) (nonzero : d ≠ 0) :
    read (put b p d (0+read b.cpu src)).cpu d = read b.cpu src := by
  simp [Machine.RiscV.read,put,write,nonzero,mask]
  split <;> simp

def cap (b : C3.Board) (n : Nat) :=
  C3.run receive b (List.replicate (if n ≤ 64 then 4 else 5) .run)

theorem capRequest (b : C3.Board) (n : Nat)
    (site : b.cpu.pc = 0x42011272) (ok : live b)
    (pending : read b.cpu 20 = n) (positive : n ≠ 0) :
    ∃ v, cap b n = some v ∧ v.cpu.pc = 0x42011282 ∧
      read v.cpu 21 = min n 64 ∧ read v.cpu 20 = n ∧ read v.cpu 8 = read b.cpu 8 ∧
      read v.cpu 2 = read b.cpu 2 ∧ live v ∧ v.regions = b.regions ∧ v.writes = b.writes := by
  let a := pc b 0x42011276
  let c := put a 0x4201127a 15 64
  let d := put c 0x4201127c 21 (0+read c.cpu 20)
  have sa : C3.step receive b .run = some a := by
    rw [decoded receive b 0x42011272 4 (.beq 20 0 (-144)) site ok (by decide +kernel) (by decide +kernel)]
    have ne : read b.cpu 20 ≠ read b.cpu 0 := by change read b.cpu 20 ≠ 0; rw [pending]; exact positive
    simp only [C3.execute,C.execute,C.choose,ite_eq_right ne,C.fall,site]
    rfl
  have sc : C3.step receive a .run = some c := by
    rw [decoded receive a 0x42011276 4 (.addi 15 0 64) rfl ok (by decide +kernel) (by decide +kernel)]
    rfl
  have sd : C3.step receive c .run = some d :=
    mv c 21 20 ok (decoded receive c 0x4201127a 2 (.add 21 0 20) rfl ok
      (by decide +kernel) (by decide +kernel)) 0x4201127c rfl
  have se : C3.step receive d .run = some (pc d (if n ≤ 64 then 0x42011282 else 0x42011280)) := by
    rw [decoded receive d 0x4201127c 4 (.bgeu 15 20 6) rfl ok (by decide +kernel) (by decide +kernel)]
    have hn : read d.cpu 20 = n := pending
    simp only [C3.execute,C.execute,C.choose,hn,show read d.cpu 15 = 64 from rfl, ge_iff_le]
    split <;> rfl
  by_cases le : n ≤ 64
  · rw [ite_eq_left le] at se
    refine ⟨pc d 0x42011282,?_,rfl,?_,pending,rfl,rfl,ok,rfl,rfl⟩
    · simp [cap,le,C3.run,List.foldlM,sa,sc,sd,se]
    · rw [Nat.min_eq_left le]
      exact (moved c 21 20 0x4201127c (by decide)).trans pending
  · rw [ite_eq_right le] at se
    let e := pc d 0x42011280
    let f := put e 0x42011282 21 (0+read e.cpu 15)
    change C3.step receive d .run = some e at se
    have sf : C3.step receive e .run = some f :=
      mv e 21 15 ok (decoded receive e 0x42011280 2 (.add 21 0 15) rfl ok
        (by decide +kernel) (by decide +kernel)) 0x42011282 rfl
    refine ⟨f,?_,rfl,?_,pending,rfl,rfl,ok,rfl,rfl⟩
    · simp [cap,le,C3.run,List.foldlM,sa,sc,sd,se,sf]
    · rw [Nat.min_eq_right (by omega)]; rfl

def uartDispatch := 0x3c0c3410

/-- The three lookups below are explicit initialization obligations.
The virtual method address must come from the pinned device table. -/
structure Device (b : C3.Board) : Prop where
  receiver : C3.load b (obj+8) 4 = some uart
  table : C3.load b uart 4 = some uartDispatch
  method : C3.load b (uartDispatch+8) 4 = some 0x420181ba

theorem request (b : C3.Board) (site : b.cpu.pc = 0x42011282) (ok : live b)
    (base : read b.cpu 8 = obj) (device : Device b) :
    ∃ v, C3.run receive b (List.replicate 6 .run) = some v ∧
      v.cpu.pc = 0x420181ba ∧ read v.cpu 1 = 0x4201128e ∧
      read v.cpu 10 = uart ∧ read v.cpu 11 = read b.cpu 2 ∧
      read v.cpu 2 = read b.cpu 2 ∧ read v.cpu 8 = obj ∧
      read v.cpu 12 = read b.cpu 21 ∧ read v.cpu 20 = read b.cpu 20 ∧
      read v.cpu 21 = read b.cpu 21 ∧ live v ∧ v.regions = b.regions ∧ v.writes = b.writes := by
  let a := ld b 0x42011284 10 (obj+8) 4 uart
  let c := put a 0x42011286 12 (0+read a.cpu 21)
  let d := put c 0x42011288 11 (0+read c.cpu 2)
  let e := ld d 0x4201128a 15 uart 4 uartDispatch
  let f := ld e 0x4201128c 15 (uartDispatch+8) 4 0x420181ba
  let v := put f 0x420181ba 1 0x4201128e
  have sa : C3.step receive b .run = some a := by
    rw [decoded receive b 0x42011282 2 (.lw 10 8 8) site ok (by decide +kernel) (by decide +kernel)]
    have addrEq : addr b.cpu 8 8 = obj+8 := by rw [addr,base]; rfl
    simp only [C3.execute,C3.readMem,addrEq,device.receiver]
    change some (ld b (mask (b.cpu.pc+2)) 10 (obj+8) 4 uart) = _
    rw [site]; rfl
  have sc : C3.step receive a .run = some c :=
    mv a 12 21 ok (decoded receive a 0x42011284 2 (.add 12 0 21) rfl ok
      (by decide +kernel) (by decide +kernel)) 0x42011286 rfl
  have sd : C3.step receive c .run = some d :=
    mv c 11 2 ok (decoded receive c 0x42011286 2 (.add 11 0 2) rfl ok
      (by decide +kernel) (by decide +kernel)) 0x42011288 rfl
  have se : C3.step receive d .run = some e := by
    rw [decoded receive d 0x42011288 2 (.lw 15 10 0) rfl ok (by decide +kernel) (by decide +kernel)]
    have readOk : C3.load d (addr d.cpu 10 0) 4 = some uartDispatch := device.table
    simp only [C3.execute,C3.readMem,readOk]; rfl
  have sf : C3.step receive e .run = some f := by
    rw [decoded receive e 0x4201128a 2 (.lw 15 15 8) rfl ok (by decide +kernel) (by decide +kernel)]
    have readOk : C3.load e (addr e.cpu 15 8) 4 = some 0x420181ba := device.method
    simp only [C3.execute,C3.readMem,readOk]; rfl
  have sv : C3.step receive f .run = some v := by
    rw [decoded receive f 0x4201128c 2 (.jalr 1 15 0) rfl ok (by decide +kernel) (by decide +kernel)]
    have target : (addr f.cpu 15 0 &&& 0xfffffffe) = 0x420181ba := by
      rw [addr, show read f.cpu 15 = 0x420181ba from rfl]; decide +kernel
    simp only [C3.execute,C.execute,C.jumpTo,target,
      show (0x420181ba:Nat) % 2 = 0 from rfl,ite_true,Option.map_some]
    rfl
  refine ⟨v,?_,rfl,rfl,rfl,moved c 11 2 0x42011288 (by decide),rfl,base,
      moved a 12 21 0x42011286 (by decide),rfl,rfl,ok,rfl,rfl⟩
  simp [C3.run,List.foldlM,sa,sc,sd,se,sf,sv]


theorem readArrayRequest (b : C3.Board) (n : Nat)
    (site : b.cpu.pc = 0x42011272) (ok : live b)
    (pending : read b.cpu 20 = n) (positive : n ≠ 0)
    (base : read b.cpu 8 = obj) (device : Device b) :
    ∃ v, (cap b n >>= fun s => C3.run receive s (List.replicate 6 .run)) = some v ∧
      v.cpu.pc = 0x420181ba ∧ read v.cpu 1 = 0x4201128e ∧
      read v.cpu 10 = uart ∧ read v.cpu 11 = read b.cpu 2 ∧
      read v.cpu 2 = read b.cpu 2 ∧ read v.cpu 8 = obj ∧
      read v.cpu 12 = min n 64 ∧ read v.cpu 20 = n ∧ read v.cpu 21 = min n 64 ∧
      live v ∧ v.regions = b.regions ∧ v.writes = b.writes := by
  obtain ⟨mid,step,atCall,size,remaining,r8,stack,ready,regions,writes⟩ :=
    capRequest b n site ok pending positive
  have keep (a k : Nat) : C3.load mid a k = C3.load b a k := by
    simp only [C3.load,C3.mapped,C3.byteAt,regions,writes]
    rfl
  have d : Device mid := ⟨(keep _ _).trans device.receiver, (keep _ _).trans device.table,
    (keep _ _).trans device.method⟩
  obtain ⟨v,run,target,link,receiver,dest,spReg,baseReg,len,old,chosen,live',reg,w⟩ :=
    request mid atCall ready (r8.trans base) d
  exact ⟨v,by rw [step]; exact run,target,link,receiver,dest.trans stack,spReg.trans stack,baseReg,len.trans size,
    old.trans remaining,chosen.trans size,live',reg.trans regions,w.trans writes⟩


private theorem subCount {n k : Nat} (bound : n < modulus) (le : k ≤ n) :
    mask (mask (n+modulus-k)) = n-k := by
  unfold mask modulus
  unfold modulus at bound
  have eq : n+2^32-k = (n-k)+2^32 := by omega
  rw [eq,Nat.add_mod_right,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]

private theorem decrement (b : C3.Board) (n k : Nat) (le : k ≤ n) (bound : n < modulus)
    (site : b.cpu.pc = 0x4201128e) (ok : live b)
    (pending : read b.cpu 20 = n) (selected : read b.cpu 21 = k)
    (success : read b.cpu 10 ≠ 0) :
    ∃ c, C3.run receive b [.run,.run] = some c ∧
      c.cpu.pc = 0x42011294 ∧ live c ∧ read c.cpu 8 = read b.cpu 8 ∧
      read c.cpu 2 = read b.cpu 2 ∧ read c.cpu 21 = k ∧
      read c.cpu 20 = n-k ∧ c.regions = b.regions ∧ c.writes = b.writes := by
  let a := pc b 0x42011290
  let c := put a 0x42011294 20 (modulus + read a.cpu 20 - read a.cpu 21)
  have sa : C3.step receive b .run = some a := by
    rw [decoded receive b 0x4201128e 2 (.beq 10 0 (-172)) site ok (by decide +kernel) (by decide +kernel)]
    have ne : read b.cpu 10 ≠ read b.cpu 0 := success
    simp only [C3.execute,C.execute,C.choose,ite_eq_right ne,C.fall,site]
    rfl
  have sc : C3.step receive a .run = some c := by
    rw [decoded receive a 0x42011290 4 (.sub 20 20 21) rfl ok (by decide +kernel) (by decide +kernel)]
    simp only [C3.execute,C.execute,Machine.RiscV.exec,C.data,ite_true,Option.map_some,
      Nat.add_comm (read a.cpu 20) modulus]
    rfl
  have hc : read c.cpu 20 = n-k := by
    change mask (mask (modulus + read a.cpu 20 - read a.cpu 21)) = n-k
    have r20 : read a.cpu 20 = n := pending
    have r21 : read a.cpu 21 = k := selected
    rw [r20,r21,Nat.add_comm modulus n]; exact subCount bound le
  refine ⟨c,?_,rfl,ok,rfl,rfl,selected,hc,rfl,rfl⟩
  simp [C3.run,List.foldlM,sa,sc]

private theorem firstByte (c : C3.Board) (k stackAddr : Nat)
    (room : stackAddr+64 < modulus) (small : k ≤ 64) (positive : 0 < k)
    (site : c.cpu.pc = 0x42011294) (ok : live c)
    (stack : read c.cpu 2 = stackAddr) (selected : read c.cpu 21 = k) :
    ∃ v, C3.run receive c [.run,.run,.run] = some v ∧
      v.cpu.pc = 0x4201129c ∧ live v ∧ read v.cpu 8 = read c.cpu 8 ∧
      read v.cpu 2 = stackAddr ∧ read v.cpu 18 = stackAddr ∧ read v.cpu 21 = stackAddr + k ∧
      read v.cpu 20 = read c.cpu 20 ∧ v.regions = c.regions ∧ v.writes = c.writes := by
  let d := put c 0x42011296 18 (0+read c.cpu 2)
  let e := put d 0x42011298 21 (k+stackAddr)
  let v := pc e 0x4201129c
  have sd : C3.step receive c .run = some d :=
    mv c 18 2 ok (decoded receive c 0x42011294 2 (.add 18 0 2) site ok
      (by decide +kernel) (by decide +kernel)) 0x42011296 (by rw [site]; rfl)
  have se : C3.step receive d .run = some e := by
    rw [decoded receive d 0x42011296 2 (.add 21 21 2) rfl ok (by decide +kernel) (by decide +kernel)]
    have r : read d.cpu 21 = k := selected
    have s : read d.cpu 2 = stackAddr := stack
    have clear : (next (write d.cpu 21 (k+stackAddr))).trap = none := trapFree ok
    simp only [C3.execute,C.execute,Machine.RiscV.exec,r,s,C.data,show (2:Nat) ≠ 4 by decide,ite_false,
      Option.map_some,clear,Option.isSome_none,Bool.false_eq_true]
    rw [← clear]; rfl
  have beginAt : read e.cpu 18 = stackAddr := (moved c 18 2 0x42011296 (by decide)).trans stack
  have endAt : read e.cpu 21 = stackAddr+k := by
    change mask (mask (k+stackAddr)) = _
    have small : k+stackAddr < modulus := by omega
    unfold mask
    rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt small, Nat.add_comm]
  have sv : C3.step receive e .run = some v := by
    rw [decoded receive e 0x42011298 4 (.beq 18 21 (-38)) rfl ok (by decide +kernel) (by decide +kernel)]
    have ne : read e.cpu 18 ≠ read e.cpu 21 := by
      rw [beginAt,endAt]
      exact Nat.ne_of_lt (Nat.lt_add_of_pos_right (by omega))
    simp only [C3.execute,C.execute,C.choose,ite_eq_right ne]; rfl
  refine ⟨v,?_,rfl,ok,rfl,stack,beginAt,endAt,rfl,rfl,rfl⟩
  simp [C3.run,List.foldlM,sd,se,sv]

theorem readArrayReturn (b : C3.Board) (n stackAddr : Nat) (room : stackAddr+64 < modulus)
    (site : b.cpu.pc = 0x4201128e) (ok : live b) (base : read b.cpu 8 = obj)
    (stack : read b.cpu 2 = stackAddr) (pending : read b.cpu 20 = n)
    (selected : read b.cpu 21 = min n 64) (positive : 0 < n) (bound : n < modulus)
    (success : read b.cpu 10 ≠ 0) :
    ∃ v, (C3.run receive b [.run,.run] >>= fun d => C3.run receive d [.run,.run,.run]) = some v ∧
      v.cpu.pc = 0x4201129c ∧ live v ∧ read v.cpu 8 = obj ∧
      read v.cpu 2 = stackAddr ∧ read v.cpu 18 = stackAddr ∧ read v.cpu 21 = stackAddr + min n 64 ∧
      read v.cpu 20 = n-min n 64 ∧ v.regions = b.regions ∧ v.writes = b.writes := by
  obtain ⟨c,run,here,ready,r8,r2,r21,r20,reg,w⟩ :=
    decrement b n (min n 64) (Nat.min_le_left _ _) bound site ok pending selected success
  obtain ⟨v,done,pc',ok',base',sp',first,last,count',areas,w'⟩ :=
    firstByte c (min n 64) stackAddr room (Nat.min_le_right _ _) (by omega) here ready (r2.trans stack) r21
  refine ⟨v,?_,pc',ok',base'.trans (r8.trans base),sp',first,last,count'.trans r20,areas.trans reg,w'.trans w⟩
  rw [run]; exact done

#print axioms readArrayRequest
#print axioms readArrayReturn
end EmonStream
