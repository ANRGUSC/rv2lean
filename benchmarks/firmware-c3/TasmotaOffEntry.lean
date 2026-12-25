import TasmotaOffComplete

/-!
A concrete joint witness for the entry assumptions of executeCommand_off_complete.
The same byte function is used for all five views. In particular the value of
devices_present cannot be chosen independently for dispatch and driver execution.
-/
namespace TasmotaOff.Entry
open RV2Lean Machine.RiscV Tasmota TasmotaOff.Symbolic TasmotaOff.Gpio
open TasmotaOff.Drivers TasmotaOff.Complete

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

private abbrev Bytes := List (Nat × SByte)
private def outside (a : Nat) : Bool := !(0x3fc8fa34 ≤ a && a < 0x3fc8fa50)

private def staticBytes : MemTree :=
  MemTree.ofList (athomGpioPinBytes ++
    wordLit perimanPin5Type 1 ++ wordLit perimanPin5Bus busHandle ++
    wordLit gpioContextPtr gpioHalDevPtr ++ wordLit gpioHalDevPtr gpioRegBase ++
    wordLit 0x3fc9ba48 settings ++ wordLit 0x3fc9b9c8 0x20 ++
    byteLit (globalBase + 0x1b1) 1 ++ byteLit (globalBase + 0x1cf) 0x80)

private def dromBytes : MemTree :=
  MemTree.ofList (frontDromBytes ++ xdrvTableBytes ++ xsnsFuncTableBytes ++ xsnsListBytes)

private def fixedByte (a : Nat) : Byte :=
  if 0x3c1e79c0 ≤ a && a < 0x3c1e79c4 then 0
  else if 0x3c1ffdb0 ≤ a && a < 0x3c1ffdb4 then (if a == 0x3c1ffdb0 then 0x3f else 0)
  else if a < 0x3fc80000 then
    match dromBytes.get a with
    | some (.lit b) => b
    | _ => 0
  else if 0x3fc8fa34 ≤ a && a < 0x3fc8fa50 then 255
  else if settings + 0x794 ≤ a && a < settings + 0x7a4 then 255
  else if 0x3fca0000 ≤ a then 0
  else match staticBytes.get a with
    | some (.lit b) => b
    | _ => 0

private inductive Part where
  | front | power | energy | fixed
  deriving DecidableEq

private def owner (a : Nat) : Part :=
  if reqAddr ≤ a && a < reqAddr + 64 then .front
  else if a == globalBase + 0xb4 || a == globalBase + 0xbc || a == settings + 0x398 then .power
  else if a == energyDriverAddr || (energyPtrAddr ≤ a && a < energyPtrAddr + 4) then .energy
  else .fixed

private def value (cmd : OffCmd) (on inv : Bool) (pos : NormalPos) (energy : Bool) (a : Nat) : Byte :=
  match owner a with
  | .front => C3.tx ((cmd.text.toList.map Char.toNat)[a - reqAddr]?.getD 0)
  | .power =>
    if a == globalBase + 0xb4 then C3.tx on.toNat
    else if a == globalBase + 0xbc then C3.tx inv.toNat
    else C3.tx pos.val
  | .energy =>
    if a == energyDriverAddr then C3.tx (if energy then 2 else 0)
    else if energy then C3.tx (energyStructBase / 256 ^ (a - energyPtrAddr)) else 0
  | .fixed => fixedByte a

private def accepts (part : Part) (v : Nat → Byte) (a : Nat) (sb : SByte) : Bool :=
  match sb with
  | .unk => true
  | .lit b => (owner a == .fixed || owner a == part) && v a == b
  | .sym .. => false

private def check (part : Part) (v : Nat → Byte) (xs : Bytes) : Bool :=
  xs.all fun kv => accepts part v kv.1 kv.2

private theorem frontTables :
    check .fixed fixedByte frontDromBytes = true := by decide +kernel

private theorem checkFront (cmd : OffCmd) :
    check .front (value cmd false false .pos0 false) (frontMem cmd) = true := by
  unfold frontMem check
  rw [List.all_append, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · cases cmd <;> decide +kernel
  · rw [List.all_eq_true]
    intro kv hk
    have ht := List.all_eq_true.mp frontTables kv hk
    cases hs : kv.2 with
    | unk => rfl
    | sym _ _ => simp [accepts, hs] at ht
    | lit b =>
      simp [accepts, hs] at ht
      simp [accepts, value, ht]

private theorem checkDrivers (e : Bool) :
    check .energy (value .power1_OFF false false .pos0 e)
      (xdrvMem spDrv e ++ xsnsMem spDrv e ++ xdrvMem spCall e) = true := by
  cases e <;> decide +kernel

private theorem checkPower (idx on inv : Bool) (pos : NormalPos) :
    check .power (value .power1_OFF on inv pos false)
      ((cmndBaseMem idx on inv pos.val 0).filter fun kv => outside kv.1) = true := by
  cases idx <;> cases on <;> cases inv <;> cases pos <;> decide +kernel

private theorem fromTree {xs : Bytes} {a : Nat} {sb : SByte}
    (h : (MemTree.ofList xs).get a = some sb) : (a, sb) ∈ xs := by
  rw [MemTree.ofList, MemTree.get_putList, List.reverse_reverse] at h
  cases hx : xs.lookup a with
  | none => rw [hx] at h; contradiction
  | some v =>
    rw [hx] at h
    change some v = some sb at h
    obtain rfl := Option.some.inj h
    obtain ⟨l, r, rfl, _⟩ := List.lookup_eq_some_iff.mp hx
    simp

private theorem lookupWrites (v : Nat → Byte) (a : Nat) (xs : Bytes) (sb : SByte)
    (h : (a, sb) ∈ xs) :
    (xs.map fun kv => (kv.1, v kv.1)).lookup a = some (v a) := by
  induction xs with
  | nil => contradiction
  | cons hd tl ih =>
    rcases hd with ⟨k,w⟩
    by_cases he : a = k
    · subst k; simp
    · simp [List.lookup_cons, show (a == k) = false from by simp [he], ih (by simpa [he] using h)]

private theorem accepted {part : Part} {v w : Nat → Byte}
    (hvw : ∀ a, owner a = .fixed ∨ owner a = part → v a = w a)
    {xs : Bytes} (hc : check part v xs = true) (a : Nat) (sb : SByte)
    (hm : (a, sb) ∈ xs) : sb.ok (fun _ => 0) (w a) := by
  have h := List.all_eq_true.mp hc (a,sb) hm
  change accepts part v a sb = true at h
  cases sb with
  | unk => trivial
  | sym _ _ => contradiction
  | lit b =>
    simp only [accepts, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact (hvw a h.1).symm.trans h.2

private def regions : List DataSegment :=
  [⟨⟨0x3fc80000, 0x60000, true⟩, ""⟩, ⟨⟨0x3c170000, 0x90000, false⟩, ""⟩,
   ⟨⟨gpioW1TS, 8, true⟩, ""⟩]

private theorem permissions (b : C3.Board) (h : b.regions = regions) : PermOk b tsPerm := by
  intro p n w hp
  simp [C3.mapped, h, regions, modulus, gpioW1TS]
  simp [tsPerm, gpioW1TS, gpioW1TC] at hp
  cases w <;> simp at hp ⊢ <;> omega

private def cpu (cmd : OffCmd) : State :=
  { pc := 0x42006ef0
    regs := fun r => match (frontInit cmd).rd r with
      | .lit v => v
      | _ => 0
    memory := [] }

private theorem registers (cmd : OffCmd) (r : Reg) :
    ((frontInit cmd).rd r).ok (fun _ => 0) (read (cpu cmd) r) := by
  unfold cpu Machine.RiscV.read
  split
  · subst r; rfl
  · dsimp only; cases (frontInit cmd).rd r <;> first | rfl | trivial

private def fill (cmd : OffCmd) (v : Nat → Byte) (xs : Bytes) : C3.Board :=
  { cpu := cpu cmd, regions := regions, writes := xs.map fun kv => (kv.1, v kv.1) }

private theorem byteKnown (cmd : OffCmd) (v : Nat → Byte) (xs : Bytes)
    (a : Nat) (sb : SByte) (h : (a,sb) ∈ xs) : C3.byteAt (fill cmd v xs) a = some (v a) := by
  simp only [C3.byteAt, fill, lookupWrites v a xs sb h, Option.orElse_some]

private theorem stackMem (lo hi a : Nat) (hl : lo ≤ a) (hh : a < hi) :
    (a, SByte.unk) ∈ unkRegion lo (hi - lo) := by
  unfold unkRegion
  apply List.mem_map.mpr
  exact ⟨a-lo, List.mem_range.mpr (by omega), by simp [Nat.add_sub_of_le hl]⟩

/-- All the premises required simultaneously by executeCommand_off_complete.
No assumption on the initial board or register environment is needed here. -/
theorem entry_exists (cmd : OffCmd) (wasOn inverted : Bool)
    (pos : NormalPos) (energyOn : Bool) :
    ∃ (env : Nat → Nat) (b0 : C3.Board),
      PermOk b0 tsPerm ∧ SymEven env ∧ Matches env b0 b0 (frontInit cmd) ∧
      (∀ a sb, (MemTree.ofList (cmndBaseMem cmd.index0 wasOn inverted pos.val 0)).get a = some sb →
        ¬(0x3fc8fa34 ≤ a ∧ a < 0x3fc8fa50) →
        ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_) ∧
      (∀ a, spDrv - 400 ≤ a → a < spExec cmd.index0 → ∃ by_, C3.byteAt b0 a = some by_) ∧
      (∀ a sb, (MemTree.ofList (xdrvMem spDrv energyOn)).get a = some sb →
        ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_) ∧
      (∀ a sb, (MemTree.ofList (xsnsMem spDrv energyOn)).get a = some sb →
        ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_) ∧
      (∀ a sb, (MemTree.ofList (xdrvMem spCall energyOn)).get a = some sb →
        ∃ by_, C3.byteAt b0 a = some by_ ∧ sb.ok env by_) := by
  let v := value cmd wasOn inverted pos energyOn
  let power := (cmndBaseMem cmd.index0 wasOn inverted pos.val 0).filter (fun kv => outside kv.1)
  let drivers := xdrvMem spDrv energyOn ++ xsnsMem spDrv energyOn ++ xdrvMem spCall energyOn
  let stack := unkRegion (spDrv - 400) (spExec cmd.index0 - (spDrv - 400))
  let xs := frontMem cmd ++ power ++ drivers ++ stack
  let b := fill cmd v xs
  have byte := byteKnown cmd v xs
  have hd (a : Nat) (sb : SByte) (h : (a, sb) ∈ drivers) :
      ∃ by_, C3.byteAt b a = some by_ ∧ sb.ok (fun _ => 0) by_ := by
    refine ⟨v a, byte a sb (by simp only [xs, List.mem_append]; exact .inl (.inr h)),
      accepted (w := v) ?_ (checkDrivers energyOn) a sb h⟩
    intro k hk
    rcases hk with hk | hk <;> simp only [v, value, hk]
  refine ⟨fun _ => 0, b, permissions b rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Matches.init (st := frontInit cmd) (b0 := b) (env := fun _ => 0) rfl rfl rfl (registers cmd) ?_ rfl
    intro a sb h
    dsimp only [frontInit] at h
    have hm : (a, sb) ∈ frontMem cmd := fromTree h
    refine ⟨v a, byte a sb (by simp only [xs, List.mem_append]; exact .inl (.inl (.inl hm))),
      accepted (w := v) ?_ (checkFront cmd) a sb hm⟩
    intro k hk
    rcases hk with hk | hk <;> simp only [v, value, hk]
  · intro a sb h hn
    have hm : (a, sb) ∈ power := List.mem_filter.mpr ⟨fromTree h, by simp [outside]; omega⟩
    refine ⟨v a, byte a sb (by simp only [xs, List.mem_append]; exact .inl (.inl (.inr hm))),
      accepted (w := v) ?_ (checkPower cmd.index0 wasOn inverted pos) a sb hm⟩
    intro k hk
    rcases hk with hk | hk <;> simp only [v, value, hk]
  · intro a lo hi
    refine ⟨v a, byte a .unk (List.mem_append.mpr (.inr ?_))⟩
    exact stackMem _ _ a lo hi
  · intro a sb h
    apply hd
    simp only [drivers, List.mem_append]
    exact .inl (.inl (fromTree h))
  · intro a sb h
    apply hd
    simp only [drivers, List.mem_append]
    exact .inl (.inr (fromTree h))
  · intro a sb h
    apply hd
    exact List.mem_append.mpr (.inr (fromTree h))

/-- The entry witness feeds the actual composed theorem for every one of the
400 combinations, including both polarities and both initial relay states. -/
theorem executeCommand_witness (cmd : OffCmd) (wasOn inverted : Bool)
    (pos : NormalPos) (energyOn : Bool) :
    ∃ (env : Nat → Nat) (b0 b1 : C3.Board),
      Matches env b0 b0 (frontInit cmd) ∧
      tsRun (completeOffSteps cmd wasOn inverted pos energyOn) b0 = some b1 ∧
      b1.cpu.pc = mask (env 1) ∧ b1.cpu.trap = none ∧
      gpioTrace b1 = gpioTrace b0 ++ [.store (if inverted then gpioW1TS else gpioW1TC) 4 0x20] ∧
      C3.load b1 (globalBase + 0xb4) 4 = some 0 := by
  obtain ⟨env, b0, hp, he, hf, hc, hs, hd, hn, hd'⟩ :=
    entry_exists cmd wasOn inverted pos energyOn
  obtain ⟨b1, run, _, trap, pc, _, _, _, trace, _, power, _⟩ :=
    executeCommand_off_complete cmd wasOn inverted pos energyOn hp he hf hc hs hd hn hd'
  exact ⟨env, b0, b1, hf, run, pc, trap, trace, power⟩

#print axioms entry_exists
#print axioms executeCommand_witness

end TasmotaOff.Entry
