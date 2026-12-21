import TasmotaPersist

/-!
Separating two specifications for the TS-D storage model. A successful NVS
commit need not imply that boot consults NVS. The model represents a failed
mount before a *successful* save independently of a failed or torn write.
The negative result depends on this storage contract and the intervening
frame assumptions in TasmotaPersist. It is not a hardware result.
-/
namespace TasmotaPersist
open RV2Lean Tasmota
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

/-- The durable overlays themselves expose these values independently of
the policy observed through the linked setup code. -/
def recordFields (r : Record) :=
  let b := install (blank false) r
  (C3.load b settings 2, C3.load b (settings+2) 2,
   C3.load b (settings+4) 4, C3.load b (settings+0x398) 1,
   C3.load b (settings+4092) 4)

def fields (generation policy : Nat) :=
  (some 0x1209, some 4096, some generation, some policy, some (crc generation policy))

theorem committedValues :
    splitMedia.file.map recordFields = some (fields 1 0) ∧
    splitMedia.nvs.map recordFields = some (fields 2 3) := by constructor <;> rfl

/-- The premise requires a complete successful second NVS commit and a
readable record on the next boot. It never treats a volatile reply as a
commit. Generation values come from the compiled save path. -/
def LatestOnReset (allow : Bool → Bool → Prop) :=
  ∀ (a b : Nat) (first second : Media) (writeFS readFS : Bool) source generation selected,
    a < 6 → b < 6 → allow writeFS readFS →
    saveOne a = some first → saveTwo first writeFS true a b = some second →
    second.nvs.map recordFields = some (fields 2 b) →
    reboot second readFS = some (source,generation,selected) → selected = b

theorem mountNecessary {allow} (valid : LatestOnReset allow) : ¬ allow false true := by
  intro changes
  have readOld : reboot splitMedia true = some (2,1,0) := by
    simpa [twoWrites,firstCommit,secondNVS] using mountChange
  have impossible := valid 0 3 oldBoth splitMedia false true 2 1 0 (by decide) (by decide)
    changes firstCommit secondNVS committedValues.2 readOld
  exact (by decide : (0 : Nat) ≠ 3) impossible

theorem latestRefuted : ¬ LatestOnReset (fun _ _ => True) :=
  fun valid => mountNecessary valid trivial

/-- Two boot observations, exactly one pre-reset state, no failed writes. -/
theorem sameCommittedBytes :
    saveOne 0 = some oldBoth ∧ saveTwo oldBoth false true 0 3 = some splitMedia ∧
    reboot splitMedia true = some (2,1,0) ∧ reboot splitMedia false = some (1,2,3) := by
  refine ⟨firstCommit,secondNVS,?_,?_⟩
  · simpa [twoWrites,firstCommit,secondNVS] using mountChange
  · simpa [twoWrites,firstCommit,secondNVS] using stableFallback

#print axioms latestRefuted
#print axioms sameCommittedBytes
end TasmotaPersist
