import EmonRestartReturn

/-! Local frame rules for the EM-D request and scheduled callback.
Stack, component and UART pointers can vary. A single scratch frame covers
the caller and its nested write_byte. The only DROM words used are bound
by firmware_emon.py. The external ROM, scheduler, log and UART ABIs are
explicit below. -/
namespace EmonTimer
open RV2Lean Machine.RiscV EmonWindows EmonRestartCPU
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

structure Space (p o u : Nat) : Prop where
  stack : 0x3fc80000 ≤ p
  endStack : p+96 < 0x60000000
  object : 0x3fc80000 ≤ o
  endObject : o+32 < 0x60000000
  uart : 0x3fc80000 ≤ u
  endUART : u+4 < 0x60000000
  apart : p+96 ≤ o ∨ o+32 ≤ p
  apartUART : p+96 ≤ u ∨ u+4 ≤ p
  separate : o+32 ≤ u ∨ u+4 ≤ o

structure Memory (b : C3.Board) (p o u : Nat) : Prop where
  unpaused : C3.load b (o+20) 1 = some 0
  device : C3.load b (o+8) 4 = some u
  vptr : C3.load b u 4 = some 0x3c0c3410
  method : C3.load b 0x3c0c3410 4 = some 0x42018044
  version : C3.load b 0x3c0b4e8c 1 = some 118
  nul : C3.load b 0x3c0b4e8d 1 = some 0
  word : ∀ n, n ≤ 60 → n%4 = 0 → C3.mapped b (p+n) 4 true = true
  byte : C3.mapped b (p+15) 1 true = true
  lock : C3.mapped b (o+23) 1 true = true
  retry : C3.mapped b (o+25) 1 true = true
  previous : C3.mapped b (o+28) 4 true = true

theorem sameMap {f g : Nat → Option Nat} {l : List Nat}
    (h : ∀ i ∈ l, f i = g i) : l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    rw [List.mapM_cons, List.mapM_cons, h i (by simp), ih (by
      intro j hj
      exact h j (List.mem_cons_of_mem _ hj))]

theorem outside (b : C3.Board) (p n v pc a size : Nat)
    (sep : a+size ≤ p ∨ p+n ≤ a) :
    C3.load (put b p n v pc) a size = C3.load b a size := by
  let out := put b p n v pc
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
    simp only [C3.byteAt, out, put, List.lookup_append, disjoint, Option.none_or]
  change C3.load out a size = _
  simp only [C3.load, bytes]
  rfl

theorem stable {b : C3.Board} {p o u a n v pc : Nat}
    (layout : Space p o u) (r : Memory b p o u)
    (safe : (p ≤ a ∧ a+n ≤ p+64) ∨ (o+23 ≤ a ∧ a+n ≤ o+32)) :
    Memory (put b a n v pc) p o u := by
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := layout
  refine ⟨?_,?_,?_,?_,?_,?_,r.word,r.byte,r.lock,r.retry,r.previous⟩
  · exact (outside b a n v pc _ _ (by omega)).trans r.unpaused
  · exact (outside b a n v pc _ _ (by omega)).trans r.device
  · exact (outside b a n v pc _ _ (by omega)).trans r.vptr
  · exact (outside b a n v pc _ _ (by omega)).trans r.method
  · exact (outside b a n v pc _ _ (by omega)).trans r.version
  · exact (outside b a n v pc _ _ (by omega)).trans r.nul

theorem byteStore {b : C3.Board} {r x : Reg} {d : Int} {v p pc w : Nat}
    (ad : addr b.cpu r d = p) (val : read b.cpu x = v)
    (mem : C3.mapped b p 1 true = true) (up : mask (b.cpu.pc+w) = pc) :
    C3.execute b w (.sb r x d) = some (put b p 1 v pc) := by
  simp [C3.execute, C3.writeMem, ad, val, C3.store, mem, guard, put, C.fall, up]

theorem byteHere {b : C3.Board} {p pc : Nat}
    (mem : C3.mapped b p 1 true = true) :
    C3.load (put b p 1 10 pc) p 1 = some 10 := by
  have m : C3.mapped b p 1 false = true := by
    simp [C3.mapped] at mem ⊢
    obtain ⟨div,seg,member,ok,_⟩ := mem
    exact ⟨div,seg,member,ok⟩
  have m' : C3.mapped (put b p 1 10 pc) p 1 false = true := m
  have h : C3.byteAt (put b p 1 10 pc) p = some (C3.tx 10) := by
    simp [C3.byteAt,put,List.range_succ]
  simp [C3.load,m',List.range_succ,h,guard,C3.tx]; rfl

theorem lbZero {b : C3.Board} {p pc : Nat}
    (ad : addr b.cpu 15 0 = p) (mem : C3.load b p 1 = some 0) (up : mask (b.cpu.pc+4) = pc) :
    C3.execute b 4 (.lb 10 15 0) = some (get b 10 0 p 1 pc) := by
  simp only [C3.execute,C3.readMem,ad,mem]
  change some (get b 10 0 p 1 (mask (b.cpu.pc+4))) = _
  rw [up]

theorem shiftAddr {b : C3.Board} {r : Reg} {d : Int} {v t : Nat}
    (reg : read b.cpu r = v) (small : v < 2147483648) (room : t < 4294967296)
    (val : (v:Int)+d = t) : addr b.cpu r d = t := by
  rw [addr,reg]
  exact addiSmall small room val

theorem plus {b : C3.Board} {rd rs : Reg} {d : Int} {v pc : Nat}
    (src : addr b.cpu rs d = v) (up : mask (b.cpu.pc+4) = pc) :
    C3.execute b 4 (.addi rd rs d) = some (reg b rd v pc) := by
  unfold addr at src
  simp only [C3.execute,C.execute,Machine.RiscV.exec,src]
  by_cases z : rd = 0 <;> simp [C.data,Machine.RiscV.next,reg,write,z,up]

theorem twice {v : Nat} (hv : v < 4294967296) : mask (mask v) = v := by
  simp only [mask,modulus,Nat.mod_eq_of_lt hv]

def UART (b : C3.Board) (u value : Nat) :=
  b.cpu.pc = 0x42018044 ∧ read b.cpu 10 = u ∧ read b.cpu 12 = 1 ∧
  C3.load b (read b.cpu 11) 1 = some value

def Scheduled (b : C3.Board) (o : Nat) :=
  b.cpu.pc = 0x4200e8f4 ∧ read b.cpu 10 = o ∧ read b.cpu 11 = 1 ∧
  read b.cpu 12 = 250 ∧ C3.load b (read b.cpu 13) 4 = some 0x42011522 ∧
  C3.load b (read b.cpu 13 + 4) 4 = some o

/-- Only the specified external calls may resume under this convention. -/
def Returns (b c : C3.Board) (target value : Nat) :=
  b.cpu.pc = target ∧ c = reg b 10 value (read b.cpu 1)

theorem Memory.same {b c : C3.Board} {p o u}
    (h : Memory b p o u) (r : c.regions = b.regions) (w : c.writes = b.writes) :
    Memory c p o u := by
  cases b; cases c; simp only at r w; subst_vars
  exact ⟨h.unpaused,h.device,h.vptr,h.method,h.version,h.nul,h.word,h.byte,h.lock,h.retry,h.previous⟩

theorem moveReg {b : C3.Board} {rd rs : Reg} {v pc : Nat}
    (clean : b.cpu.trap = none) (src : read b.cpu rs = v) (up : mask (b.cpu.pc+2) = pc) :
    C3.execute b 2 (.add rd 0 rs) = some (reg b rd v pc) :=
  EmonRestartCall.mv clean src up

end EmonTimer
