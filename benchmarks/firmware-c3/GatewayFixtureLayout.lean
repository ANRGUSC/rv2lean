import FirmwareHeap
import GatewayAdmissionRace
import GatewayCleanupWitness
import GatewayContentHeap
import GatewayMQTTGate
import GatewayPublishWitness
import GatewayRecenter

/-!
Check the initial memory maps used by the gateway execution witnesses.
The GW-D DRAM heap marker ends at 0x3fca2440. Reserve a page-aligned
arena beyond that marker. Regions outside the arena must be known linked
objects. A mapped address alone does not establish a successful allocation.
-/
namespace GatewayFixtureLayout
open RV2Lean GatewayQueueLocal
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def arenaStart : Nat := 0x3fca3000
def arenaEnd : Nat := 0x3fcc0000

private def within (d : DataSegment) (base size : Nat) : Bool :=
  base ≤ d.region.base && d.region.base + d.region.size ≤ base + size

/-- Linked deque, flags, cached depth, counters, mutex pointer, stack
canary and read-only keys. No entire DRAM section is whitelisted. -/
def linked (d : DataSegment) : Bool :=
  within d q 40 || within d GatewayMQTTGate.configBase 4 ||
  within d GatewayGuard.cached 4 || within d GatewayGuard.highWater 24 ||
  within d 0x3fca1c64 4 || within d 0x3fca1d28 4 ||
  (d.region == GatewayPublishImage.originKey.region && d.hex == GatewayPublishImage.originKey.hex) ||
  (d.region == GatewayPublishImage.topicKey.region && d.hex == GatewayPublishImage.topicKey.hex)

def valid (d : DataSegment) : Bool :=
  d.region.base % 4 == 0 && 0 < d.region.size &&
  d.hex.length % 2 == 0 && d.hex.length ≤ 2 * d.region.size &&
  (linked d || (FirmwareHeap.gateway ≤ arenaStart && arenaStart ≤ d.region.base &&
    d.region.base + d.region.size ≤ arenaEnd))

def separate (d e : DataSegment) : Bool :=
  d.region.base + d.region.size ≤ e.region.base ||
  e.region.base + e.region.size ≤ d.region.base

def check : List DataSegment → Bool
  | [] => true
  | d :: ds => valid d && ds.all (separate d) && check ds

theorem sound {ds} (ok : check ds = true) :
    (∀ d ∈ ds, valid d = true) ∧ ds.Pairwise (fun d e => separate d e = true) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
    obtain ⟨rest,pairs⟩ := ih ok.2
    exact ⟨List.forall_mem_cons.mpr ⟨ok.1.1,rest⟩,List.pairwise_cons.mpr ⟨ok.1.2,pairs⟩⟩

/-- Different replays may reuse storage. Within each replay the regions
are checked pairwise, including the eighteen-record race fixture. -/
def boards : List C3.Board :=
  [beforeRead, beforeCopy "31", GatewayQueueScenario.initialQueue,
   GatewayJSON.json.initial, GatewayJSON.changedInput,
   GatewayContent.external, GatewayContentHeap.fixture,
   GatewayEdge.edgeBoard, GatewayRecenter.initial,
   GatewayAdmissionWitness.init, GatewayAdmissionRace.fixture,
   GatewayPublishJoined.fixture.initial,
   GatewayPublishWitness.start "00000000",
   GatewayCleanupWitness.init "00000000" "88410542"]

theorem boardsDisjoint :
    ∀ b ∈ boards, (∀ d ∈ b.regions, valid d = true) ∧
      b.regions.Pairwise (fun d e => separate d e = true) := by
  have ok : boards.all (fun b => check b.regions) = true := by decide +kernel
  intro b hb
  exact sound (List.all_eq_true.mp ok b hb)

theorem stackAlignment :
    FirmwareHeap.gateway ≤ arenaStart ∧ arenaEnd ≤ 0x3fce0000 ∧
    stack % 16 = 0 ∧ GatewayAdmissionWitness.sp % 16 = 0 ∧
    GatewayPublishWitness.sp % 16 = 0 ∧ GatewayCleanupWitness.ramStack % 16 = 0 := by
  decide +kernel

/-- Reject overlapping storage, the DRAM dummy section, allocations
straddling the arena limit, misalignment and oversized initializers. -/
theorem rejectedCollision :
    check (⟨⟨front+4,4,true⟩,""⟩ :: GatewayQueueScenario.initialQueue.regions) = false ∧
    check [⟨⟨0x3fc80000,8,true⟩,""⟩] = false ∧
    check [⟨⟨arenaEnd-4,8,true⟩,""⟩] = false ∧
    check [⟨⟨front+1,4,true⟩,""⟩] = false ∧
    check [⟨⟨front,1,true⟩,"0000"⟩] = false := by
  decide +kernel

#print axioms boardsDisjoint
#print axioms rejectedCollision
end GatewayFixtureLayout
