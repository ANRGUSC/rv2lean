import RV2Lean.LeafReturn
import Generated.CBigger
import Generated.CBump
import Generated.CMix
import Generated.CNested
import Generated.CSquareN
import Generated.RustBigger
import Generated.RustMix
import Generated.RustSquareN
import Generated.IMCCBigger
import Generated.IMCCBump
import Generated.IMCCCaller
import Generated.IMCCMix
import Generated.IMCCNested
import Generated.IMCCSquareN
import Generated.IMCRustBigger
import Generated.IMCRustMix
import Generated.IMCRustSquareN

/-! The route from an existing certificate to `EveryCaller`.

    Both null-return programs are refused. Sixteen of the eighteen bundled
    functions never touch ra and get the theorem on their whole domain, RV32IM
    and RV32IMC alike. The two with a call get it for every frame in RAM. The
    RV32IM one is in tests/EveryCaller.lean. -/
open Machine.RiscV RV2Lean RV2Lean.Stride
namespace EveryReturnTests
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-! ### Refused -/

/-- `jr t1` with t1 = 0. -/
def nullJump : Image := ⟨0x20000, 0x20000, [(0x67, 0x00, 0x03, 0x00)]⟩
/-- `mv ra, a1; ret` with a1 = 0. -/
def nullLink : Image := ⟨0x20000, 0x20000, [(0x93, 0x80, 0x05, 0x00), (0x67, 0x80, 0x00, 0x00)]⟩
/-- The same in compressed code: `c.mv ra, a1; c.jr ra`. -/
def nullLinkC : C.Image := ⟨0x20000, 0x20000, [.half 0xae 0x80, .half 0x82 0x80]⟩
/-- `sw ra, 0(sp); sw a1, 0(a0); lw ra, 0(sp); ret`. The pointer in a0 may
    alias the stack slot. -/
def alias : Image := ⟨0x20000, 0x20000, [(0x23, 0x20, 0x11, 0x00), (0x23, 0x20, 0xb5, 0x00),
  (0x83, 0x20, 0x01, 0x00), (0x67, 0x80, 0x00, 0x00)]⟩

def blank (a0 a1 : Nat) : Flow.Values := ⟨fun r => if r = 2 then 32 else if r = 10 then a0 else
  if r = 11 then a1 else 0, List.replicate 64 0, []⟩

theorem nullJump_leaf : Return.leaf (Return.listing nullJump) = false := by decide +kernel
theorem nullLink_leaf : Return.leaf (Return.listing nullLink) = false := by decide +kernel
theorem nullLinkC_leaf : Return.leaf (Return.cListing nullLinkC) = false := by decide +kernel

theorem nullJump_refused : Return.keeps Return.im (Return.listing nullJump) 0x20000
    (Flow.Layout.observe [] (blank 1 0)) = false := by decide +kernel
theorem nullLink_refused : Return.keeps Return.im (Return.listing nullLink) 0x20000
    (Flow.Layout.observe [] (blank 1 0)) = false := by decide +kernel
theorem nullLinkC_refused : Return.keeps Return.imc (Return.cListing nullLinkC) 0x20000
    (Flow.Layout.observe [] (blank 1 0)) = false := by decide +kernel

/-- `Total` holds here with a0 = sp and a1 = 0, because the stored zero is
    taken for the return address. The new check separates the two states. -/
theorem alias_total : Total (machine alias) ((blank 32 0).atPC 0x20000) 32
    (put (put (List.replicate 64 0) 32 4 0) 32 4 0)
    [.store 32 4 0, .store 32 4 0, .load 32 4] := ⟨4,by decide +kernel⟩
theorem alias_refused : Return.keeps Return.im (Return.listing alias) 0x20000
    (Flow.Layout.observe [] (blank 32 0)) = false := by decide +kernel
theorem apart_accepted : Return.keeps Return.im (Return.listing alias) 0x20000
    (Flow.Layout.observe [] (blank 40 0)) = true := by decide +kernel

/-! ### Data-dependent paths and compressed spills -/

/-- `beqz a2, skip; addi sp,-16; sw ra; lw ra; addi sp,16; skip: ret`, where a2
    was loaded from RAM. Both paths are followed. -/
def eitherWay : Image := ⟨0x20000, 0x20000, [(0x03, 0x26, 0x05, 0x00), (0x63, 0x0a, 0x06, 0x00),
  (0x13, 0x01, 0x01, 0xff), (0x23, 0x26, 0x11, 0x00), (0x83, 0x20, 0xc1, 0x00),
  (0x13, 0x01, 0x01, 0x01), (0x67, 0x80, 0x00, 0x00)]⟩
theorem eitherWay_accepted : Return.keeps Return.im (Return.listing eitherWay) 0x20000
    (Flow.Layout.observe [] (blank 8 0)) = true := by decide +kernel

theorem compressed_call_kept : Return.keeps Return.imc (Return.cListing IMCCCaller.image)
    IMCCCaller.image.entry (Flow.Layout.observe [] (blank 7 0)) = true := by decide +kernel

/-! ### Bundled functions without a call -/

section
variable (x y z : Nat) (s : State)
local macro "leaf_im " h:term : term =>
  `(Return.leaf_every_caller (Return.listed _ (by decide)) (by decide +kernel) rfl (by exact Nat.succ_ne_zero _) (Return.total_of_correct $h))
local macro "leaf_imc " h:term : term =>
  `(Return.leaf_every_caller (Return.cListed _) (by decide +kernel) rfl (by exact Nat.succ_ne_zero _) $h)

/-- One value for every caller, with memory and events unchanged. -/
abbrev Every (tick : Action) (align entry v : Nat) : Prop :=
  EveryCaller tick align (enter entry x y z s) v (fun _ => s.memory) (fun _ => s.events)

theorem cBigger : Every x y z s (machine CBigger.image) 4 CBigger.image.entry (CBigger.scalar x y z) := leaf_im (CBigger.scalar_correct x y z s)
theorem cMix : Every x y z s (machine CMix.image) 4 CMix.image.entry (CMix.scalar x y z) := leaf_im (CMix.scalar_correct x y z s)
theorem cNested : Every x y z s (machine CNested.image) 4 CNested.image.entry (CNested.scalar x y z) := leaf_im (CNested.scalar_correct x y z s)
theorem cSquareN : Every x y z s (machine CSquareN.image) 4 CSquareN.image.entry (CSquareN.scalar x y z) := leaf_im (CSquareN.scalar_correct x y z s)
theorem rustBigger : Every x y z s (machine RustBigger.image) 4 RustBigger.image.entry (RustBigger.scalar x y z) := leaf_im (RustBigger.scalar_correct x y z s)
theorem rustMix : Every x y z s (machine RustMix.image) 4 RustMix.image.entry (RustMix.scalar x y z) := leaf_im (RustMix.scalar_correct x y z s)
theorem rustSquareN : Every x y z s (machine RustSquareN.image) 4 RustSquareN.image.entry (RustSquareN.scalar x y z) := leaf_im (RustSquareN.scalar_correct x y z s)
theorem imcBigger : Every x y z s (C.machine IMCCBigger.image) 2 IMCCBigger.image.entry (IMCCBigger.scalar x y z) := leaf_imc (IMCCBigger.scalar_correct x y z s)
theorem imcMix : Every x y z s (C.machine IMCCMix.image) 2 IMCCMix.image.entry (IMCCMix.scalar x y z) := leaf_imc (IMCCMix.scalar_correct x y z s)
theorem imcNested : Every x y z s (C.machine IMCCNested.image) 2 IMCCNested.image.entry (IMCCNested.scalar x y z) := leaf_imc (IMCCNested.scalar_correct x y z s)
theorem imcSquareN : Every x y z s (C.machine IMCCSquareN.image) 2 IMCCSquareN.image.entry (IMCCSquareN.scalar x y z) := leaf_imc (IMCCSquareN.scalar_correct x y z s)
theorem imcRustBigger : Every x y z s (C.machine IMCRustBigger.image) 2 IMCRustBigger.image.entry (IMCRustBigger.scalar x y z) := leaf_imc (IMCRustBigger.scalar_correct x y z s)
theorem imcRustMix : Every x y z s (C.machine IMCRustMix.image) 2 IMCRustMix.image.entry (IMCRustMix.scalar x y z) := leaf_imc (IMCRustMix.scalar_correct x y z s)
theorem imcRustSquareN : Every x y z s (C.machine IMCRustSquareN.image) 2 IMCRustSquareN.image.entry (IMCRustSquareN.scalar x y z) := leaf_imc (IMCRustSquareN.scalar_correct x y z s)
end

theorem cBump (left xs right : List Byte) (s : State) (z : Nat) (mem : s.memory = left ++ (xs ++ right))
    (bound : left.length + xs.length < modulus) :
    EveryCaller (machine CBump.image) 4 (enter CBump.image.entry left.length xs.length z s) (CBump.array xs).1
      (fun _ => left ++ ((CBump.array xs).2 ++ right)) (fun _ => s.events ++ CBump.visits left.length xs) :=
  Return.leaf_every_caller (Return.listed _ (by decide)) (by decide +kernel) rfl (by exact Nat.succ_ne_zero _)
    (CBump.array_correct left xs right s z mem bound)

theorem imcBump (left xs right : List Byte) (s : State) (z : Nat) (mem : s.memory = left ++ (xs ++ right))
    (bound : left.length + xs.length < modulus) :
    EveryCaller (C.machine IMCCBump.image) 2 (enter IMCCBump.image.entry left.length xs.length z s) (IMCCBump.array xs).1
      (fun _ => left ++ ((IMCCBump.array xs).2 ++ right)) (fun _ => s.events ++ IMCCBump.visits left.length xs) :=
  Return.leaf_every_caller (Return.cListed _) (by decide +kernel) rfl (by exact Nat.succ_ne_zero _)
    (IMCCBump.array_correct left xs right s z mem bound)

/-! ### The compressed function with a call, for every frame in RAM -/

theorem advanceC {b n align back : Nat} {p : C.Plan} {s : State} (env : Caller (C.dispatch b p) align back)
    (pc : Nat) (t : State) (live : (s.halted || s.trap.isSome) = false) (hp : s.pc = pc)
    (hi : b ≤ pc ∧ pc < modulus ∧ pc % 2 = 0) (he : (C.lookup p (pc-b)).bind (fun a => a s) = some t) :
    drive (C.dispatch b p) back (n+1) s = drive (C.dispatch b p) back n t := by
  apply stepAt env t live
  unfold C.dispatch
  rw [hp, ite_eq_left hi]
  exact he

theorem retC {s : State} {back : Nat} (ra : read s 1 = back) (small : back < modulus) (aligned : back % 2 = 0) :
    C.jumpTo s 2 0 (addr s 1 0 &&& 0xfffffffe) = some {s with pc := back} := by
  rw [addr_zero, ra, clear_low small aligned]
  simp only [C.jumpTo, aligned, ite_true]
  rfl

theorem imcCall (x y z p : Nat) (s : State) (sp : read s 2 = p+16) (bound : p+16 < modulus)
    (fits : p+16 ≤ s.memory.length) :
    EveryCaller (C.machine IMCCCaller.image) 2 (enter IMCCCaller.image.entry x y z s) (IMCCCaller.call x)
      (fun back => put s.memory (p+12) 4 back)
      (fun back => (s.events ++ [Event.store (p+12) 4 back]) ++ [Event.load (p+12) 4]) := by
  rw [C.specialize IMCCCaller.checked]
  intro back env
  have ok : Fits s.memory.length 4 (p+12) := by unfold Fits; omega
  let m := put s.memory (p+12) 4 back
  have okm : Fits m.length 4 (p+12) := by rw [length_put]; exact ok
  let a := calledFrom back (enter IMCCCaller.image.entry x y z s)
  have ra : read a 1 = back := Nat.mod_eq_of_lt env.small
  let b := C.fall 2 (write a 2 (addImm (read a 2) (-16)))
  have low : read b 2 = p := by
    change mask (mask (addImm (read s 2) (-Int.ofNat 16))) = p
    rw [sp, shiftSP _ 16 (by omega) bound, Nat.add_sub_cancel]
  refine ⟨9, ?_⟩
  rw [advanceC env 0x42010006 b rfl rfl (by decide) (by rfl)]
  let t3 := {C.fall 2 b with memory := m, events := s.events ++ [Event.store (p+12) 4 back]}
  rw [advanceC env 0x42010008 t3 rfl rfl (by decide) (by
    change C.data 2 b (storeResult b (addr b 2 (Int.ofNat 12)) 4 (read b 1)) = _
    rw [stackAddr b p 12 low (by omega), show read b 1 = back from ra]
    unfold storeResult
    rw [put_ok (next b) s.memory (p+12) 4 back rfl ok]
    rfl)]
  let t4 := {write t3 1 0x4201000c with pc := 0x42010000}
  rw [advanceC env 0x4201000a t4 rfl rfl (by decide) (by
    change C.jumpTo t3 2 1 (unsigned (Int.ofNat t3.pc + (-10))) = _
    rw [show t3.pc = 1107361802 from rfl]; rfl)]
  let t5 := C.fall 4 (write t4 10 ((read t4 10) * (read t4 10)))
  rw [advanceC env 0x42010000 t5 rfl rfl (by decide) (by rfl)]
  let t6 := {t5 with pc := 0x4201000c}
  rw [advanceC env 0x42010004 t6 rfl rfl (by decide) (by
    exact retC (s := t5) (back := 0x4201000c) rfl (by decide) (by decide))]
  let t7 := C.fall 2 (write t6 10 (addImm (read t6 10) 1))
  rw [advanceC env 0x4201000c t7 rfl rfl (by decide) (by rfl)]
  let t8 := {C.fall 2 (write t7 1 back) with events := t7.events ++ [Event.load (p+12) 4]}
  rw [advanceC env 0x4201000e t8 rfl rfl (by decide) (by
    change C.data 2 t7 (loadResult t7 (addr t7 2 (Int.ofNat 12)) 4 (fun v => next (write t7 1 v))) = _
    rw [stackAddr t7 p 12 low (by omega)]
    unfold loadResult
    rw [fetch_ok t7 m (p+12) 4 rfl okm, StackSlot.restore _ _ _ ok, mask, Nat.mod_eq_of_lt env.small]
    rfl)]
  let t9 := C.fall 2 (write t8 2 (addImm (read t8 2) 16))
  rw [advanceC env 0x42010010 t9 rfl rfl (by decide) (by rfl)]
  let u := {t9 with pc := back}
  have ra9 : read t9 1 = back := by
    change mask (mask back) = back
    rw [mask_mask]; exact Nat.mod_eq_of_lt env.small
  rw [advanceC env 0x42010012 u rfl rfl (by decide) (by exact retC ra9 env.small env.aligned)]
  have hx : read u 10 = IMCCCaller.call x := by
    change mask (mask (addImm (mask (mask (mask x * mask x))) 1)) = _
    simp only [IMCCCaller.call, IMCCCaller.leaf, mask_mask]
  have hs : read u 2 = read a 2 := by
    change mask (mask (addImm (read b 2) (Int.ofNat 16))) = read s 2
    rw [low, raiseSP p 16 bound, sp]
  have fr : RV2Lean.frame u = RV2Lean.frame a := by
    unfold RV2Lean.frame; rw [List.map_cons, List.map_cons, hs]; rfl
  rw [← hx, show RV2Lean.frame (calledFrom back (enter IMCCCaller.image.entry x y z s)) = RV2Lean.frame u from fr.symm]
  exact arrived rfl rfl

#print axioms cMix
#print axioms imcNested
#print axioms cBump
#print axioms imcCall
#print axioms Return.every_caller
#print axioms Return.leaf_every_caller
end EveryReturnTests
