import GatewayContent
import GatewayJSON

/-!
Machine proofs for the two scalar loops in the linked IRAM memcpy. A
word iteration copies four bytes. The residual loop copies one byte at
a time. No payload values or post-copy memory are supplied. Loop entry
registers, mappings, and non-overlap are explicit preconditions.
-/
namespace GatewayContentLoops
open Machine.RiscV RV2Lean GatewayContent.Steps GatewayJSON
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

structure Lane where
  image : C.Image
  header : Nat
  exit : Nat
  stride : Nat
  limit : Reg

def words : Lane := ⟨copyWords,0x40391e9e,0x40391eac,4,14⟩
def tail : Lane := ⟨copyTail,0x40391f38,0x40391f48,1,13⟩

structure Live (k : Lane) (b : C3.Board) (src dst stop : Nat) : Prop where
  pc : b.cpu.pc = k.header
  ready : GatewayFIFO.ready b
  source : read b.cpu 11 = src
  target : read b.cpu 15 = dst
  bound : read b.cpu k.limit = stop

def Iteration (k : Lane) (b out : C3.Board) (src dst stop : Nat) :=
  C3Segments.run [k.image] b (List.replicate 5 .run) = some out ∧
  out.cpu.pc = (if dst+k.stride < stop then k.header else k.exit) ∧
  read out.cpu 11 = src+k.stride ∧ read out.cpu 15 = dst+k.stride ∧
  read out.cpu k.limit = stop ∧ GatewayFIFO.ready out ∧ out.regions = b.regions ∧
  C3.load out dst k.stride = C3.load b src k.stride ∧
  (∀ a n, a+n ≤ dst ∨ dst+k.stride ≤ a → C3.load out a n = C3.load b a n)

def Readable (b : C3.Board) (src n : Nat) :=
  ∃ v, v < 256^n ∧ C3.load b src n = some v

private theorem minus (b : C3.Board) (dst n : Nat)
    (r : read b.cpu 15 = dst+n) (bound : dst+n < modulus) :
    addr b.cpu 15 (- (n : Int)) = dst := by
  unfold addr
  rw [r]
  change dst+n < 4294967296 at bound
  change (((if (dst+n)%4294967296 < 2147483648 then (((dst+n)%4294967296 : Nat) : Int)
    else (((dst+n)%4294967296 : Nat) : Int)-4294967296) + (-(n : Int))) % 4294967296).toNat = _
  rw [Nat.mod_eq_of_lt bound]
  split <;> omega

private theorem word {b : C3.Board} {src dst stop : Nat} (h : Live words b src dst stop)
    (source : src+4 < modulus) (room : dst+4 ≤ stop) (ram : stop < 0x60000000)
    (mem : Readable b src 4) (write : C3.mapped b dst 4 true = true) :
    ∃ out, Iteration words b out src dst stop := by
  obtain ⟨v,small,load⟩ := mem
  have bound : dst+4 < modulus := by change dst+4 < 4294967296; omega
  have valid : v < modulus := small
  let b1 := ld b 12 v src 0x40391ea0
  have s1 : C3Segments.step [copyWords] b .run = some b1 := by
    rw [stepAt copyWords b 0x40391e9e 2 (.lw 12 11 0) h.pc h.ready
      (by decide +kernel) (by decide +kernel)]
    exact loadStep b 12 11 0 v src _ (address 0 h.source (by omega)) load
      (by rw [h.pc]; decide +kernel)
  let b2 := wr b1 11 (src+4) 0x40391ea2
  have s2 : C3Segments.step [copyWords] b1 .run = some b2 := by
    rw [stepAt copyWords b1 0x40391ea0 2 (.addi 11 11 4) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    exact addI b1 11 11 4 (src+4) _ h.ready (address 4 h.source source) rfl
  let b3 := wr b2 15 (dst+4) 0x40391ea4
  have s3 : C3Segments.step [copyWords] b2 .run = some b3 := by
    rw [stepAt copyWords b2 0x40391ea2 2 (.addi 15 15 4) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    exact addI b2 15 15 4 (dst+4) _ h.ready (address 4 h.target bound) rfl
  have d : read b3.cpu 15 = dst+4 := twice bound
  let b4 := st b3 dst 4 v 0x40391ea8
  have s4 : C3Segments.step [copyWords] b3 .run = some b4 := by
    rw [stepAt copyWords b3 0x40391ea4 4 (.sw 15 12 (-4)) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b3 15 12 (-4) v dst _ 4 4 (minus b3 dst 4 d bound)
      (twice valid) (by omega) write rfl
  let out := {b4 with cpu := {b4.cpu with pc := if dst+4 < stop then words.header else words.exit}}
  have s5 : C3Segments.step [copyWords] b4 .run = some out := by
    rw [stepAt copyWords b4 0x40391ea8 4 (.bltu 15 14 (-10)) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    have x : read b4.cpu 15 = dst+4 := d
    have y : read b4.cpu 14 = stop := h.bound
    simp only [C3.execute,C.execute,C.choose,x,y]
    unfold out
    split <;> rfl
  have here : C3.load b4 dst 4 = some v :=
    GatewayPopCommit.loadWord (b := b3) (out := b4) rfl rfl write valid
  refine ⟨out,?_,rfl,twice source,d,h.bound,h.ready,rfl,here.trans load.symm,?_⟩
  · change C3Segments.run [copyWords] b [.run,.run,.run,.run,.run] = _
    simp only [C3Segments.run,Option.bind_eq_bind,Option.bind_some,s1,s2,s3,s4,s5]
  · exact away b3 dst 4 v 0x40391ea8

private theorem byteAt (b : C3.Board) (p v pc : Nat)
    (ok : C3.mapped b p 1 true = true) (small : v < 256) :
    C3.load (st b p 1 v pc) p 1 = some v := by
  have mapped : C3.mapped (st b p 1 v pc) p 1 false = true := by
    simp [C3.mapped, st, List.any_eq_true] at ok ⊢
    obtain ⟨aligned,d,hd,hs,_⟩ := ok
    exact ⟨aligned,d,hd,hs⟩
  have byte : C3.byteAt (st b p 1 v pc) p = some (C3.tx v) := by
    simp [C3.byteAt, st, show List.range 1 = [0] from rfl]
  simp [C3.load, mapped, guard, show List.range 1 = [0] from rfl, byte, C3.tx,
    Nat.mod_eq_of_lt small]

private theorem byte {b : C3.Board} {src dst stop : Nat} (h : Live tail b src dst stop)
    (source : src+1 < modulus) (room : dst+1 ≤ stop) (ram : stop < 0x60000000)
    (mem : Readable b src 1) (write : C3.mapped b dst 1 true = true) :
    ∃ out, Iteration tail b out src dst stop := by
  obtain ⟨v,small,load⟩ := mem
  have bound : dst+1 < modulus := by change dst+1 < 4294967296; omega
  have valid : v < modulus := Nat.lt_trans small (by decide)
  let b1 : C3.Board :=
    {b with cpu := {Machine.RiscV.write b.cpu 14 v with
      pc := 0x40391f3c,
      events := b.cpu.events ++ [.load src 1]}}
  have s1 : C3Segments.step [copyTail] b .run = some b1 := by
    rw [stepAt copyTail b 0x40391f38 4 (.lbu 14 11 0) h.pc h.ready
      (by decide +kernel) (by decide +kernel)]
    have a : addr b.cpu 11 0 = src := address 0 h.source (by omega)
    simp only [C3.execute,C3.readMem,a,load]
    change some ({b with cpu := {Machine.RiscV.write b.cpu 14 v with
      pc := mask (b.cpu.pc+4), events := b.cpu.events ++ [.load src 1]}} : C3.Board) = _
    rw [h.pc]
    rfl
  let b2 := wr b1 15 (dst+1) 0x40391f3e
  have s2 : C3Segments.step [copyTail] b1 .run = some b2 := by
    rw [stepAt copyTail b1 0x40391f3c 2 (.addi 15 15 1) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    exact addI b1 15 15 1 (dst+1) _ h.ready (address 1 h.target bound) rfl
  let b3 := wr b2 11 (src+1) 0x40391f40
  have s3 : C3Segments.step [copyTail] b2 .run = some b3 := by
    rw [stepAt copyTail b2 0x40391f3e 2 (.addi 11 11 1) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    exact addI b2 11 11 1 (src+1) _ h.ready (address 1 h.source source) rfl
  have d : read b3.cpu 15 = dst+1 := twice bound
  let b4 := st b3 dst 1 v 0x40391f44
  have s4 : C3Segments.step [copyTail] b3 .run = some b4 := by
    rw [stepAt copyTail b3 0x40391f40 4 (.sb 15 14 (-1)) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b3 15 14 (-1) v dst _ 1 4 (minus b3 dst 1 d bound)
      (twice valid) (by omega) write rfl
  let out := {b4 with cpu := {b4.cpu with pc := if dst+1 < stop then tail.header else tail.exit}}
  have s5 : C3Segments.step [copyTail] b4 .run = some out := by
    rw [stepAt copyTail b4 0x40391f44 4 (.bne 13 15 (-12)) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    have x : read b4.cpu 15 = dst+1 := d
    have y : read b4.cpu 13 = stop := h.bound
    simp only [C3.execute,C.execute,C.choose,x,y]
    unfold out
    by_cases ne : stop ≠ dst+1
    · rw [ite_eq_left ne, ite_eq_left (show dst+1 < stop by omega)]
      rfl
    · rw [ite_eq_right ne, ite_eq_right (show ¬dst+1 < stop by omega)]
      rfl
  have here : C3.load b4 dst 1 = some v :=
    byteAt b3 dst v 0x40391f44 write small
  refine ⟨out,?_,rfl,twice source,d,h.bound,h.ready,rfl,here.trans load.symm,?_⟩
  · change C3Segments.run [copyTail] b [.run,.run,.run,.run,.run] = _
    simp only [C3Segments.run,Option.bind_eq_bind,Option.bind_some,s1,s2,s3,s4,s5]
  · exact away b3 dst 1 v 0x40391f44

structure Memory (k : Lane) (b : C3.Board) (src dst stop count : Nat) : Prop where
  extent : stop = dst + count*k.stride
  ram : stop < 0x60000000
  bound : src + count*k.stride < modulus
  separate : src + count*k.stride ≤ dst ∨ stop ≤ src
  loads : ∀ i, i < count → Readable b (src + i*k.stride) k.stride
  stores : ∀ i, i < count → C3.mapped b (dst + i*k.stride) k.stride true = true

private theorem iteration {k b src dst stop n}
    (kind : k = words ∨ k = tail) (h : Live k b src dst stop)
    (mem : Memory k b src dst stop (n+1)) : ∃ out, Iteration k b out src dst stop := by
  have source := mem.bound
  have room := mem.extent
  rw [Nat.succ_mul] at source room
  have load : Readable b src k.stride := by simpa using mem.loads 0 (by omega)
  have store : C3.mapped b dst k.stride true = true := by simpa using mem.stores 0 (by omega)
  have ss : src+k.stride < modulus := by omega
  have ds : dst+k.stride ≤ stop := by omega
  rcases kind with rfl|rfl
  · exact word h ss ds mem.ram load store
  · exact byte h ss ds mem.ram load store

private theorem shift {k b out src dst stop n}
    (mem : Memory k b src dst stop (n+1)) (it : Iteration k b out src dst stop) :
    Memory k out (src+k.stride) (dst+k.stride) stop n := by
  obtain ⟨eq,ram,bd,sep,loads,stores⟩ := mem
  obtain ⟨_,_,_,_,_,_,regions,_,frame⟩ := it
  rw [Nat.succ_mul] at eq bd sep
  refine ⟨by omega,ram,by omega,by omega,?_,?_⟩
  · intro i hi
    have l := loads (i+1) (by omega)
    rw [Nat.succ_mul] at l
    obtain ⟨v,small,read⟩ := l
    have lt := Nat.mul_le_mul_right k.stride (show i+1 ≤ n by omega)
    rw [Nat.succ_mul] at lt
    refine ⟨v,small,?_⟩
    rw [frame _ _ (by omega)]
    rwa [show src+k.stride+i*k.stride = src+(i*k.stride+k.stride) by omega]
  · intro i hi
    have w := stores (i+1) (by omega)
    rw [Nat.succ_mul] at w
    rw [show dst+k.stride+i*k.stride = dst+(i*k.stride+k.stride) by omega]
    simpa only [C3.mapped,regions] using w

def Effect (k : Lane) (b out : C3.Board) (src dst stop count : Nat) :=
  C3Segments.run [k.image] b (List.replicate (count*5) .run) = some out ∧
  out.cpu.pc = k.exit ∧ read out.cpu 11 = src+count*k.stride ∧
  read out.cpu 15 = stop ∧ GatewayFIFO.ready out ∧ out.regions = b.regions ∧
  (∀ i, i < count → C3.load out (dst+i*k.stride) k.stride = C3.load b (src+i*k.stride) k.stride) ∧
  (∀ a n, a+n ≤ dst ∨ stop ≤ a → C3.load out a n = C3.load b a n)

/-- Every iteration transfers the exact original memory value, including
duplicates. The destination range is the only possible write region. -/
theorem transfer {k b src dst stop n} (kind : k = words ∨ k = tail)
    (h : Live k b src dst stop) (mem : Memory k b src dst stop (n+1)) :
    ∃ out, Effect k b out src dst stop (n+1) := by
  have positive : 0 < k.stride := by rcases kind with rfl|rfl <;> decide
  induction n generalizing b src dst with
  | zero =>
    obtain ⟨out,run,pc,s,d,_,rdy,regs,val,frame⟩ := iteration kind h mem
    have eq : stop = dst+k.stride := by simpa using mem.extent
    rw [ite_eq_right (by omega)] at pc
    refine ⟨out,run,pc,by simpa using s,d.trans eq.symm,rdy,regs,?_,by rwa [eq]⟩
    intro i hi
    have : i = 0 := by omega
    simpa [this] using val
  | succ n ih =>
    obtain ⟨mid,it⟩ := iteration kind h mem
    have rest := shift mem it
    obtain ⟨run,pc,s,d,bound,rdy,regs,val,frame⟩ := it
    have next : dst+k.stride < stop := by
      have eq := rest.extent
      rw [Nat.succ_mul] at eq
      omega
    rw [ite_eq_left next] at pc
    obtain ⟨out,more,done,x,y,z,rr,wordsSame,other⟩ :=
      ih ⟨pc,rdy,s,d,bound⟩ rest
    refine ⟨out,?_,done,?_,y,z,rr.trans regs,?_,?_⟩
    · rw [show (n+1+1)*5 = (n+1)*5+5 by omega]
      exact C3Segments.sequence _ _ _ _ _ _ run more
    · rw [x,Nat.succ_mul (n+1),Nat.add_comm ((n+1)*k.stride),← Nat.add_assoc]
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.zero_mul,Nat.add_zero]
        exact (other dst k.stride (.inl (Nat.le_refl _))).trans val
      | succ j =>
        have jlt : j < n+1 := by omega
        have le := Nat.mul_le_mul_right k.stride (show j+1 ≤ n+1 by omega)
        rw [Nat.succ_mul j] at le
        have sep := mem.separate
        rw [Nat.succ_mul (n+1)] at sep
        rw [Nat.succ_mul j,Nat.add_comm (j*k.stride),← Nat.add_assoc,← Nat.add_assoc]
        rw [wordsSame j jlt]
        exact frame _ _ (by omega)
    · intro a m sep
      exact (other a m (by omega)).trans (frame a m (by omega))

#print axioms transfer
end GatewayContentLoops
