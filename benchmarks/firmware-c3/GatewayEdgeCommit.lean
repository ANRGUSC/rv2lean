import GatewayEdge

/-!
Parametric execution of block switches. Blocks need not be adjacent or
increasing in physical address order. These theorems start after the
relevant external call and finish at the cursor store.
-/
namespace GatewayEdgeCommit
open Machine.RiscV RV2Lean GatewayQueueLocal GatewayPopCommit GatewayEdge
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def put (b : C3.Board) (p v : Nat) : C3.Board :=
  {b with writes := ((List.range 4).map fun i => (p+i, C3.tx (v / 256^i))) ++ b.writes}

private def ld (b : C3.Board) (rd : Reg) (v p pc : Nat) : C3.Board :=
  {b with cpu := {write b.cpu rd v with pc, events := b.cpu.events ++ [.load p 4]}}

private def st (b : C3.Board) (p v pc : Nat) : C3.Board :=
  {put b p v with cpu := {b.cpu with pc, events := b.cpu.events ++ [.store p 4 v]}}

private def add (b : C3.Board) (v pc : Nat) : C3.Board :=
  {b with cpu := {write b.cpu 14 v with pc}}

private theorem resolve (im : C.Image) (b : C3.Board) (pc w : Nat) (i : Instr)
    (same : b.cpu.pc = pc) (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true)
    (inRange : (im.base ≤ pc && pc < modulus && pc % 2 == 0) = true)
    (decoded : C3.fetch im.text (pc - im.base) = some (w, i)) :
    C3.step im b .run = C3.execute b w i := by
  exact C3Segments.step_from_fetch im b w i ready
    ((congrArg (fun n => (im.base ≤ n && n < modulus && n % 2 == 0)) same).trans inRange)
    ((congrArg (fun n => C3.fetch im.text (n - im.base)) same).trans decoded)

private theorem loadStep (b : C3.Board) (a rd : Reg) (d : Int) (v p pc : Nat)
    (address : addr b.cpu a d = p) (mem : C3.load b p 4 = some v)
    {width : Nat} (advance : mask (b.cpu.pc + width) = pc) :
    C3.execute b width (.lw rd a d) = some (ld b rd v p pc) := by
  by_cases h : rd = 0 <;>
    simp [C3.execute, C3.readMem, address, mem, ld, write, h, C.fall, advance]

private theorem storeStep (b : C3.Board) (r : Reg) (d : Int) (v p pc : Nat)
    (address : addr b.cpu 8 d = p) (reg : read b.cpu r = v)
    (ram : p ≠ 0x60000000) (w : C3.mapped b p 4 true = true)
    (advance : mask (b.cpu.pc + 2) = pc) :
    C3.execute b 2 (.sw 8 r d) = some (st b p v pc) := by
  have stored : C3.store b p 4 v = some (put b p v) := by
    simp [C3.store, ram, w, guard, put]
  simp only [C3.execute, C3.writeMem, address, reg, stored]
  change some (st b p v (mask (b.cpu.pc + 2))) = _
  rw [advance]

private theorem unsignedAdd (v d : Nat) (room : v+d < modulus) :
    unsigned (signed32 v + d) = v+d := by
  change v+d < 4294967296 at room
  change (((if v % 4294967296 < 2147483648 then ((v % 4294967296 : Nat) : Int)
    else ((v % 4294967296 : Nat) : Int) - 4294967296) + d) % 4294967296).toNat = _
  rw [Nat.mod_eq_of_lt (show v < 4294967296 by omega)]
  split <;> omega

private theorem addStep (b : C3.Board) (d v pc : Nat) (reg : read b.cpu 15 = v)
    (room : v+d < modulus) (advance : mask (b.cpu.pc + 4) = pc) :
    C3.execute b 4 (.addi 14 15 d) = some (add b (v+d) pc) := by
  simp only [C3.execute, C.execute, Machine.RiscV.exec, reg, unsignedAdd v d room]
  change some (add b (v+d) (mask (b.cpu.pc + 4))) = _
  rw [advance]

/-- The current, first, last and map-node words in the iterator. -/
def Switched (out : C3.Board) (p link block : Nat) :=
  C3.load out p 4 = some block ∧ C3.load out (p+4) 4 = some block ∧
  C3.load out (p+8) 4 = some (block+504) ∧ C3.load out (p+12) 4 = some (link+4)

def Mutable (b : C3.Board) (p : Nat) :=
  C3.mapped b p 4 true = true ∧ C3.mapped b (p+4) 4 true = true ∧
  C3.mapped b (p+8) 4 true = true ∧ C3.mapped b (p+12) 4 true = true

private def update (b : C3.Board) (p link block : Nat) :=
  put (put (put (put b (p+12) (link+4)) (p+4) block) (p+8) (block+504)) p block

private theorem away (b : C3.Board) (p v a n : Nat) (sep : a+n ≤ p ∨ p+4 ≤ a) :
    C3.load (put b p v) a n = C3.load b a n :=
  loadAway (b := b) (out := put b p v) (p := p) (value := v) rfl rfl a n sep

private theorem here (b : C3.Board) (p v : Nat) (w : C3.mapped b p 4 true = true)
    (small : v < modulus) : C3.load (put b p v) p 4 = some v :=
  loadWord (b := b) (out := put b p v) (p := p) (value := v) rfl rfl w small

private theorem readback (b : C3.Board) (p link block : Nat) (w : Mutable b p)
    (mapRoom : link+4 < modulus) (blockRoom : block+504 < modulus) :
    Switched (update b p link block) p link block ∧
    ∀ a n, a+n ≤ p ∨ p+16 ≤ a → C3.load (update b p link block) a n = C3.load b a n := by
  unfold update Switched
  refine ⟨⟨here _ _ _ w.1 (by omega), ?_, ?_, ?_⟩, ?_⟩
  · rw [away _ _ _ _ _ (by omega), away _ _ _ _ _ (by omega)]
    exact here _ _ _ w.2.1 (by omega)
  · rw [away _ _ _ _ _ (by omega)]
    exact here _ _ _ w.2.2.1 blockRoom
  · rw [away _ _ _ _ _ (by omega), away _ _ _ _ _ (by omega), away _ _ _ _ _ (by omega)]
    exact here _ _ _ w.2.2.2 mapRoom
  · intro a n sep
    rw [away _ _ _ _ _ (by omega), away _ _ _ _ _ (by omega),
      away _ _ _ _ _ (by omega), away _ _ _ _ _ (by omega)]

theorem postDelete (b : C3.Board) (link block ra : Nat)
    (start : b.cpu.pc = 0x42051e88) (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true)
    (base : read b.cpu 8 = q) (nodeAt : C3.load b (q+20) 4 = some link)
    (nextAt : C3.load b (link+4) 4 = some block) (w : Mutable b (q+8))
    (mapRoom : link+4 < modulus) (blockRoom : block+504 < modulus)
    (raAt : C3.load b (addr b.cpu 2 12) 4 = some ra)
    (frame : addr b.cpu 2 12 + 4 ≤ q+8 ∨ q+24 ≤ addr b.cpu 2 12) :
    ∃ out, C3.run popFull b (List.replicate 10 .run) = some out ∧ out.cpu.pc = 0x42051e74 ∧
      Switched out (q+8) link block ∧
      ∀ a n, a+n ≤ q+8 ∨ q+8+16 ≤ a → C3.load out a n = C3.load b a n := by
  have linkSmall : link < modulus := by omega
  have blockSmall : block < modulus := by omega
  let b1 := ld b 15 link (q+20) 0x42051e8a
  have run1 : C3.step popFull b .run = some b1 := by
    rw [resolve popFull b 0x42051e88 2 (.lw 15 8 20) start ready
      (by decide +kernel) (by decide +kernel)]
    exact loadStep (width := 2) b 8 15 20 link (q+20) 0x42051e8a
      (by change addr b.cpu 8 20 = _; unfold addr; rw [base]; decide +kernel) nodeAt (by rw [start]; decide +kernel)
  let b2 := add b1 (link+4) 0x42051e8e
  have run2 : C3.step popFull b1 .run = some b2 := by
    rw [resolve popFull b1 0x42051e8a 4 (.addi 14 15 4) rfl ready
      (by decide +kernel) (by decide +kernel)]
    exact addStep b1 4 link 0x42051e8e
      (by change mask (mask link) = _; simp [mask, Nat.mod_eq_of_lt linkSmall]) mapRoom rfl
  let b3 := ld b2 15 block (link+4) 0x42051e90
  have run3 : C3.step popFull b2 .run = some b3 := by
    rw [resolve popFull b2 0x42051e8e 2 (.lw 15 15 4) rfl ready
      (by decide +kernel) (by decide +kernel)]
    exact loadStep (width := 2) b2 15 15 4 block (link+4) 0x42051e90
      (by unfold addr; change unsigned (signed32 (mask (mask link)) + 4) = _; simp only [mask, Nat.mod_eq_of_lt linkSmall]; exact unsignedAdd link 4 mapRoom) nextAt rfl
  let b4 := st b3 (q+20) (link+4) 0x42051e92
  have run4 : C3.step popFull b3 .run = some b4 := by
    rw [resolve popFull b3 0x42051e90 2 (.sw 8 14 20) rfl ready
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b3 14 20 (link+4) (q+20) 0x42051e92
      (by change addr b.cpu 8 20 = _; unfold addr; rw [base]; decide +kernel)
      (by change mask (mask (link+4)) = _; simp [mask, Nat.mod_eq_of_lt mapRoom]) (by decide) w.2.2.2 rfl
  let b5 := add b4 (block+504) 0x42051e96
  have run5 : C3.step popFull b4 .run = some b5 := by
    rw [resolve popFull b4 0x42051e92 4 (.addi 14 15 504) rfl ready
      (by decide +kernel) (by decide +kernel)]
    exact addStep b4 504 block 0x42051e96
      (by change mask (mask block) = _; simp [mask, Nat.mod_eq_of_lt blockSmall]) blockRoom rfl
  let b6 := st b5 (q+12) block 0x42051e98
  have run6 : C3.step popFull b5 .run = some b6 := by
    rw [resolve popFull b5 0x42051e96 2 (.sw 8 15 12) rfl ready
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b5 15 12 block (q+12) 0x42051e98
      (by change addr b.cpu 8 12 = _; unfold addr; rw [base]; decide +kernel)
      (by change mask (mask block) = _; simp [mask, Nat.mod_eq_of_lt blockSmall]) (by decide) w.2.1 rfl
  let b7 := st b6 (q+16) (block+504) 0x42051e9a
  have run7 : C3.step popFull b6 .run = some b7 := by
    rw [resolve popFull b6 0x42051e98 2 (.sw 8 14 16) rfl ready
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b6 14 16 (block+504) (q+16) 0x42051e9a
      (by change addr b.cpu 8 16 = _; unfold addr; rw [base]; decide +kernel)
      (by change mask (mask (block+504)) = _; simp [mask, Nat.mod_eq_of_lt blockRoom]) (by decide) w.2.2.1 rfl
  let b8 := ({b7 with cpu := {b7.cpu with pc := 0x42051e70}} : C3.Board)
  have run8 : C3.step popFull b7 .run = some b8 := by
    rw [resolve popFull b7 0x42051e9a 2 (.jal 0 (-42)) rfl ready
      (by decide +kernel) (by decide +kernel)]
    have target : unsigned ((b7.cpu.pc : Int) + (-42)) = 0x42051e70 := by
      change unsigned (Int.ofNat 0x42051e9a + (-42)) = _
      decide +kernel
    simp [C3.execute, C.execute, C.jumpTo, write, b8, target]
  have stackRead : C3.load b8 (addr b.cpu 2 12) 4 = some ra := by
    change C3.load (put (put (put b (q+20) (link+4)) (q+12) block) (q+16) (block+504)) (addr b.cpu 2 12) 4 = _
    rw [away _ (q+16) _ (addr b.cpu 2 12) 4 (by omega)]
    rw [away _ (q+12) _ (addr b.cpu 2 12) 4 (by omega)]
    rw [away _ (q+20) _ (addr b.cpu 2 12) 4 (by omega)]
    exact raAt
  let b9 := ld b8 1 ra (addr b.cpu 2 12) 0x42051e72
  have run9 : C3.step popFull b8 .run = some b9 := by
    rw [resolve popFull b8 0x42051e70 2 (.lw 1 2 12) rfl ready
      (by decide +kernel) (by decide +kernel)]
    exact loadStep (width := 2) b8 2 1 12 ra (addr b.cpu 2 12) 0x42051e72
      rfl stackRead rfl
  let b10 := st b9 (q+8) block 0x42051e74
  have run10 : C3.step popFull b9 .run = some b10 := by
    rw [resolve popFull b9 0x42051e72 2 (.sw 8 15 8) rfl ready
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b9 15 8 block (q+8) 0x42051e74
      (by change addr b.cpu 8 8 = _; unfold addr; rw [base]; decide +kernel)
      (by change mask (mask block) = _; simp [mask, Nat.mod_eq_of_lt blockSmall]) (by decide) w.1 rfl
  obtain ⟨fieldsAfter, sameElsewhere⟩ := readback b (q+8) link block w mapRoom blockRoom
  refine ⟨b10, ?_, rfl, fieldsAfter, sameElsewhere⟩
  change C3.run popFull b [.run,.run,.run,.run,.run,.run,.run,.run,.run,.run] = _
  simp [C3.run, List.foldlM, run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]

theorem postConstructor (b : C3.Board) (link block ra s1 s2 : Nat)
    (start : b.cpu.pc = 0x4205278a) (ready : (!b.cpu.halted && b.cpu.trap.isNone) = true)
    (base : read b.cpu 8 = q) (nodeAt : C3.load b (q+36) 4 = some link)
    (nextAt : C3.load b (link+4) 4 = some block) (w : Mutable b (q+24))
    (mapRoom : link+4 < modulus) (blockRoom : block+504 < modulus)
    (raAt : C3.load b (addr b.cpu 2 28) 4 = some ra)
    (s1At : C3.load b (addr b.cpu 2 20) 4 = some s1)
    (s2At : C3.load b (addr b.cpu 2 16) 4 = some s2)
    (frame : addr b.cpu 2 16 + 4 ≤ q+24 ∨ q+40 ≤ addr b.cpu 2 16) :
    ∃ out, C3.run pushAux b (List.replicate 11 .run) = some out ∧ out.cpu.pc = 0x420527a4 ∧
      Switched out (q+24) link block ∧
      ∀ a n, a+n ≤ q+24 ∨ q+24+16 ≤ a → C3.load out a n = C3.load b a n := by
  have linkSmall : link < modulus := by omega
  have blockSmall : block < modulus := by omega
  let b1 := ld b 15 link (q+36) 0x4205278c
  have run1 : C3.step pushAux b .run = some b1 := by
    rw [resolve pushAux b 0x4205278a 2 (.lw 15 8 36) start ready
      (by decide +kernel) (by decide +kernel)]
    exact loadStep (width := 2) b 8 15 36 link (q+36) 0x4205278c
      (by change addr b.cpu 8 36 = _; unfold addr; rw [base]; decide +kernel) nodeAt (by rw [start]; decide +kernel)
  let b2 := ld b1 1 ra (addr b.cpu 2 28) 0x4205278e
  have run2 : C3.step pushAux b1 .run = some b2 := by
    rw [resolve pushAux b1 0x4205278c 2 (.lw 1 2 28) rfl ready
      (by decide +kernel) (by decide +kernel)]
    exact loadStep (width := 2) b1 2 1 28 ra (addr b.cpu 2 28) 0x4205278e
      rfl raAt rfl
  let b3 := ld b2 9 s1 (addr b.cpu 2 20) 0x42052790
  have run3 : C3.step pushAux b2 .run = some b3 := by
    rw [resolve pushAux b2 0x4205278e 2 (.lw 9 2 20) rfl ready
      (by decide +kernel) (by decide +kernel)]
    exact loadStep (width := 2) b2 2 9 20 s1 (addr b.cpu 2 20) 0x42052790
      rfl s1At rfl
  let b4 := add b3 (link+4) 0x42052794
  have run4 : C3.step pushAux b3 .run = some b4 := by
    rw [resolve pushAux b3 0x42052790 4 (.addi 14 15 4) rfl ready
      (by decide +kernel) (by decide +kernel)]
    exact addStep b3 4 link 0x42052794
      (by change mask (mask link) = _; simp [mask, Nat.mod_eq_of_lt linkSmall]) mapRoom rfl
  let b5 := ld b4 15 block (link+4) 0x42052796
  have run5 : C3.step pushAux b4 .run = some b5 := by
    rw [resolve pushAux b4 0x42052794 2 (.lw 15 15 4) rfl ready
      (by decide +kernel) (by decide +kernel)]
    exact loadStep (width := 2) b4 15 15 4 block (link+4) 0x42052796
      (by unfold addr; change unsigned (signed32 (mask (mask link)) + 4) = _; simp only [mask, Nat.mod_eq_of_lt linkSmall]; exact unsignedAdd link 4 mapRoom) nextAt rfl
  let b6 := st b5 (q+36) (link+4) 0x42052798
  have run6 : C3.step pushAux b5 .run = some b6 := by
    rw [resolve pushAux b5 0x42052796 2 (.sw 8 14 36) rfl ready
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b5 14 36 (link+4) (q+36) 0x42052798
      (by change addr b.cpu 8 36 = _; unfold addr; rw [base]; decide +kernel)
      (by change mask (mask (link+4)) = _; simp [mask, Nat.mod_eq_of_lt mapRoom]) (by decide) w.2.2.2 rfl
  have stackRead : C3.load b6 (addr b.cpu 2 16) 4 = some s2 := by
    change C3.load (put b (q+36) (link+4)) (addr b.cpu 2 16) 4 = _
    rw [away _ (q+36) _ (addr b.cpu 2 16) 4 (by omega)]
    exact s2At
  let b7 := ld b6 18 s2 (addr b.cpu 2 16) 0x4205279a
  have run7 : C3.step pushAux b6 .run = some b7 := by
    rw [resolve pushAux b6 0x42052798 2 (.lw 18 2 16) rfl ready
      (by decide +kernel) (by decide +kernel)]
    exact loadStep (width := 2) b6 2 18 16 s2 (addr b.cpu 2 16) 0x4205279a
      rfl stackRead rfl
  let b8 := add b7 (block+504) 0x4205279e
  have run8 : C3.step pushAux b7 .run = some b8 := by
    rw [resolve pushAux b7 0x4205279a 4 (.addi 14 15 504) rfl ready
      (by decide +kernel) (by decide +kernel)]
    exact addStep b7 504 block 0x4205279e
      (by change mask (mask block) = _; simp [mask, Nat.mod_eq_of_lt blockSmall]) blockRoom rfl
  let b9 := st b8 (q+28) block 0x420527a0
  have run9 : C3.step pushAux b8 .run = some b9 := by
    rw [resolve pushAux b8 0x4205279e 2 (.sw 8 15 28) rfl ready
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b8 15 28 block (q+28) 0x420527a0
      (by change addr b.cpu 8 28 = _; unfold addr; rw [base]; decide +kernel)
      (by change mask (mask block) = _; simp [mask, Nat.mod_eq_of_lt blockSmall]) (by decide) w.2.1 rfl
  let b10 := st b9 (q+32) (block+504) 0x420527a2
  have run10 : C3.step pushAux b9 .run = some b10 := by
    rw [resolve pushAux b9 0x420527a0 2 (.sw 8 14 32) rfl ready
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b9 14 32 (block+504) (q+32) 0x420527a2
      (by change addr b.cpu 8 32 = _; unfold addr; rw [base]; decide +kernel)
      (by change mask (mask (block+504)) = _; simp [mask, Nat.mod_eq_of_lt blockRoom]) (by decide) w.2.2.1 rfl
  let b11 := st b10 (q+24) block 0x420527a4
  have run11 : C3.step pushAux b10 .run = some b11 := by
    rw [resolve pushAux b10 0x420527a2 2 (.sw 8 15 24) rfl ready
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b10 15 24 block (q+24) 0x420527a4
      (by change addr b.cpu 8 24 = _; unfold addr; rw [base]; decide +kernel)
      (by change mask (mask block) = _; simp [mask, Nat.mod_eq_of_lt blockSmall]) (by decide) w.1 rfl
  obtain ⟨fieldsAfter, sameElsewhere⟩ := readback b (q+24) link block w mapRoom blockRoom
  refine ⟨b11, ?_, rfl, fieldsAfter, sameElsewhere⟩
  change C3.run pushAux b [.run,.run,.run,.run,.run,.run,.run,.run,.run,.run,.run] = _
  simp [C3.run, List.foldlM, run1, run2, run3, run4, run5, run6, run7, run8, run9, run10, run11]

namespace MapUpdate

/-- Conditions at the common join of in-place recentering and allocation.
The copy has returned with the first relocated map entry in s1 and the
byte distance from the old start node to the old finish node in s4. -/
structure Inputs (b : C3.Board) (dst span first last : Nat) : Prop where
  pc : b.cpu.pc = 0x42052756
  ready : (!b.cpu.halted && b.cpu.trap.isNone) = true
  queue : read b.cpu 8 = q
  newBase : read b.cpu 9 = dst
  width : read b.cpu 20 = span
  fits : dst+span < modulus
  startRoom : first+504 < modulus
  endRoom : last+504 < modulus
  startAt : C3.load b dst 4 = some first
  endAt : C3.load b (dst+span) 4 = some last
  disjoint : dst+span+4 ≤ q ∨ q+40 ≤ dst
  front : Mutable b (q+8)
  back : Mutable b (q+24)

def Relinked (b out : C3.Board) (p node block : Nat) :=
  C3.load out p 4 = C3.load b p 4 ∧
  C3.load out (p+4) 4 = some block ∧ C3.load out (p+8) 4 = some (block+504) ∧
  C3.load out (p+12) 4 = some node

private def links (b : C3.Board) (p node block : Nat) :=
  put (put (put b (p+12) node) (p+4) block) (p+8) (block+504)

private theorem fields (b : C3.Board) (p node block : Nat) (w : Mutable b p)
    (small : node < modulus) (room : block+504 < modulus) :
    Relinked b (links b p node block) p node block ∧
    ∀ a n, a+n ≤ p ∨ p+16 ≤ a → C3.load (links b p node block) a n = C3.load b a n := by
  unfold links Relinked
  refine ⟨⟨?_, ?_, here _ _ _ w.2.2.1 room, ?_⟩, ?_⟩
  · rw [away _ _ _ _ _ (by omega), away _ _ _ _ _ (by omega), away _ _ _ _ _ (by omega)]
  · rw [away _ _ _ _ _ (by omega)]
    exact here _ _ _ w.2.1 (by omega)
  · rw [away _ _ _ _ _ (by omega), away _ _ _ _ _ (by omega)]
    exact here _ _ _ w.2.2.2 small
  · intro a n h
    rw [away _ _ _ _ _ (by omega), away _ _ _ _ _ (by omega), away _ _ _ _ _ (by omega)]

private def set (b : C3.Board) (r : Reg) (v pc : Nat) : C3.Board :=
  {b with cpu := {write b.cpu r v with pc}}

private theorem plus (b : C3.Board) (v pc : Nat) (reg : read b.cpu 15 = v)
    (room : v+504 < modulus) (advance : mask (b.cpu.pc + 4) = pc) :
    C3.execute b 4 (.addi 15 15 504) = some (set b 15 (v+504) pc) := by
  have eq : unsigned (signed32 v + 504) = v+504 := unsignedAdd v 504 room
  simp only [C3.execute, C.execute, Machine.RiscV.exec, reg, eq]
  change some (set b 15 (v+504) (mask (b.cpu.pc + 4))) = _
  rw [advance]

private theorem target {v : Nat} (bound : v < modulus) : unsigned (signed32 v + 0) = v :=
  unsignedAdd v 0 bound

private theorem fullStore (b : C3.Board) (v : Nat)
    (addrQ : addr b.cpu 8 36 = q+36) (reg : read b.cpu 18 = v)
    (w : C3.mapped b (q+36) 4 true = true) (pc : b.cpu.pc = 0x4205276a) :
    C3.execute b 4 (.sw 8 18 36) = some (st b (q+36) v 0x4205276e) := by
  have stored : C3.store b (q+36) 4 v = some (put b (q+36) v) := by
    simp [C3.store, show q ≠ 1610612700 by decide, w, guard, put]
  simp only [C3.execute, C3.writeMem, addrQ, reg, stored]
  change some (st b (q+36) v (mask (b.cpu.pc + 4))) = _
  rw [pc]; rfl

/-- The eleven instructions after the map copy rebind both iterators.
Neither cursor changes. All memory outside the iterator fields survives. -/
theorem compiled {b dst span first last} (h : Inputs b dst span first last) :
    ∃ out, C3.run pushAux b (List.replicate 11 .run) = some out ∧ out.cpu.pc = 0x42052776 ∧
      Relinked b out (q+8) dst first ∧ Relinked b out (q+24) (dst+span) last ∧
      ∀ a n, a+n ≤ q+8 ∨ q+40 ≤ a → C3.load out a n = C3.load b a n := by
  have ds := h.fits
  have f := h.startRoom
  have l := h.endRoom
  have dstSmall : dst < modulus := by omega
  have ff := fields b (q+8) dst first h.front dstSmall f
  have bb := fields (links b (q+8) dst first) (q+24) (dst+span) last h.back ds l
  have endpoint : C3.load (links b (q+8) dst first) (dst+span) 4 = some last :=
    (ff.2 _ _ (by have := h.disjoint; omega)).trans h.endAt
  let b1 := ld b 15 first dst 0x42052758
  have run1 : C3.step pushAux b .run = some b1 := by
    rw [resolve pushAux b 0x42052756 2 (.lw 15 9 0) h.pc h.ready
      (by decide +kernel) (by decide +kernel)]
    exact loadStep (width := 2) b 9 15 0 first dst 0x42052758
      (by unfold addr; rw [h.newBase]; exact target dstSmall) h.startAt (by rw [h.pc]; rfl)
  let b2 := set b1 18 (dst+span) 0x4205275c
  have run2 : C3.step pushAux b1 .run = some b2 := by
    rw [resolve pushAux b1 0x42052758 4 (.add 18 9 20) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    simp only [C3.execute, C.execute, Machine.RiscV.exec]
    change some (set b1 18 (read b.cpu 9 + read b.cpu 20) 0x4205275c) = _
    rw [h.newBase, h.width]
  let b3 := st b2 (q+20) dst 0x4205275e
  have run3 : C3.step pushAux b2 .run = some b3 := by
    rw [resolve pushAux b2 0x4205275c 2 (.sw 8 9 20) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b2 9 20 dst (q+20) 0x4205275e
      (by change addr b.cpu 8 20 = _; unfold addr; rw [h.queue]; decide +kernel)
      h.newBase (by decide) h.front.2.2.2 rfl
  let b4 := st b3 (q+12) first 0x42052760
  have run4 : C3.step pushAux b3 .run = some b4 := by
    rw [resolve pushAux b3 0x4205275e 2 (.sw 8 15 12) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b3 15 12 first (q+12) 0x42052760
      (by change addr b.cpu 8 12 = _; unfold addr; rw [h.queue]; decide +kernel)
      (by change mask (mask first) = _; simp [mask, Nat.mod_eq_of_lt (show first < modulus by omega)]) (by decide) h.front.2.1 rfl
  let b5 := set b4 15 (first+504) 0x42052764
  have run5 : C3.step pushAux b4 .run = some b5 := by
    rw [resolve pushAux b4 0x42052760 4 (.addi 15 15 504) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    exact plus b4 first 0x42052764
      (by change mask (mask first) = _; simp [mask, Nat.mod_eq_of_lt (show first < modulus by omega)])
      f rfl
  let b6 := st b5 (q+16) (first+504) 0x42052766
  have run6 : C3.step pushAux b5 .run = some b6 := by
    rw [resolve pushAux b5 0x42052764 2 (.sw 8 15 16) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b5 15 16 (first+504) (q+16) 0x42052766
      (by change addr b.cpu 8 16 = _; unfold addr; rw [h.queue]; decide +kernel)
      (by change mask (mask (first+504)) = _; simp [mask, Nat.mod_eq_of_lt (show (first+504) < modulus by omega)]) (by decide) h.front.2.2.1 rfl
  let b7 := ld b6 15 last (dst+span) 0x4205276a
  have run7 : C3.step pushAux b6 .run = some b7 := by
    rw [resolve pushAux b6 0x42052766 4 (.lw 15 18 0) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    exact loadStep (width := 4) b6 18 15 0 last (dst+span) 0x4205276a
      (by unfold addr; change unsigned (signed32 (mask (mask (dst+span))) + 0) = _
          simp only [mask,Nat.mod_eq_of_lt ds]; exact target ds) endpoint rfl
  let b8 := st b7 (q+36) (dst+span) 0x4205276e
  have run8 : C3.step pushAux b7 .run = some b8 := by
    rw [resolve pushAux b7 0x4205276a 4 (.sw 8 18 36) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    exact fullStore b7 (dst+span)
      (by change addr b.cpu 8 36 = _; unfold addr; rw [h.queue]; decide +kernel)
      (by change mask (mask (dst+span)) = _; simp [mask,Nat.mod_eq_of_lt ds]) h.back.2.2.2 rfl
  let b9 := st b8 (q+28) last 0x42052770
  have run9 : C3.step pushAux b8 .run = some b9 := by
    rw [resolve pushAux b8 0x4205276e 2 (.sw 8 15 28) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b8 15 28 last (q+28) 0x42052770
      (by change addr b.cpu 8 28 = _; unfold addr; rw [h.queue]; decide +kernel)
      (by change mask (mask last) = _; simp [mask, Nat.mod_eq_of_lt (show last < modulus by omega)]) (by decide) h.back.2.1 rfl
  let b10 := set b9 15 (last+504) 0x42052774
  have run10 : C3.step pushAux b9 .run = some b10 := by
    rw [resolve pushAux b9 0x42052770 4 (.addi 15 15 504) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    exact plus b9 last 0x42052774
      (by change mask (mask last) = _; simp [mask, Nat.mod_eq_of_lt (show last < modulus by omega)])
      l rfl
  let b11 := st b10 (q+32) (last+504) 0x42052776
  have run11 : C3.step pushAux b10 .run = some b11 := by
    rw [resolve pushAux b10 0x42052774 2 (.sw 8 15 32) rfl h.ready
      (by decide +kernel) (by decide +kernel)]
    exact storeStep b10 15 32 (last+504) (q+32) 0x42052776
      (by change addr b.cpu 8 32 = _; unfold addr; rw [h.queue]; decide +kernel)
      (by change mask (mask (last+504)) = _; simp [mask, Nat.mod_eq_of_lt (show (last+504) < modulus by omega)]) (by decide) h.back.2.2.1 rfl

  refine ⟨b11, ?_, rfl, ?_, ?_, ?_⟩
  · change C3.run pushAux b [.run,.run,.run,.run,.run,.run,.run,.run,.run,.run,.run] = _
    simp [C3.run, List.foldlM, run1, run2, run3, run4, run5, run6, run7, run8, run9, run10, run11]
  · exact ⟨(bb.2 _ _ (.inl (by decide))).trans ff.1.1,
      (bb.2 _ _ (.inl (by decide))).trans ff.1.2.1,
      (bb.2 _ _ (.inl (by decide))).trans ff.1.2.2.1,
      (bb.2 _ _ (.inl (by decide))).trans ff.1.2.2.2⟩
  · exact ⟨bb.1.1.trans (ff.2 _ _ (.inr (by decide))), bb.1.2⟩
  · intro a n sep
    exact (bb.2 a n (by omega)).trans (ff.2 a n (by omega))

end MapUpdate
#print axioms MapUpdate.compiled
#print axioms postDelete
#print axioms postConstructor
end GatewayEdgeCommit
