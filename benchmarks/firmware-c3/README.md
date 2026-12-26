# RV2Lean 0.3 firmware evaluation

The [frozen evaluation](FIRST_TOUCH.md) has six guarantees on three development
images and six more on held-out builds. **No whole-application guarantee is
closed.** Five claims have restricted or conditional evidence.
[TS-PERSIST](Tasmota.md#verdict) is disproved in the storage model.
One held-out image, TS-H, had a [single first-touch comparison](Tasmota.md#held-out-first-touch)
on 2026-12-25. The frozen checker rejected it and no certificate transferred, so
TS-H stays unresolved. The GW-H and EM-H images remain unexamined. A successful
replay means the selected proofs and their input checks passed. It does not
qualify a release.

**A successful write alone is insufficient in the TS-D storage model.**
[Two boots of identical committed bytes](Tasmota.md) select different
power-on policies if filesystem availability changes. The evidence is
conditional on the modeled storage APIs and startup transitions.

## Run the checks

Use a source checkout with Python 3.11 or later and the Lean toolchain in
[lean-toolchain](../../lean-toolchain). Run commands from the repository root.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python tools/check_firmware.py
python -m unittest discover -s tests -p 'test_firmware_*.py'
```

The first command after installation builds the separate `Firmware` Lake target
with warnings treated as errors, checks that every evaluation module is listed,
audits transitive axiom dependencies by source module and replays them with
`leanchecker`. The large Tasmota and ESPHome replays run in sequence to limit peak memory.
The kernel replay defaults to one worker. The checker runs each Lean process
with one thread and defaults to a single glibc allocation arena
(`MALLOC_ARENA_MAX=1`) to limit heap fragmentation. This setting preserves
an explicit caller override and has no effect on systems without glibc.
It does not impose a hard memory limit. On a machine with ample free
memory, set `RV2LEAN_REPLAY_JOBS=2` or `3` to replay independent batches
concurrently. Every batch must pass. Use the default if memory is tight.
The only allowed axioms are `propext`, `Classical.choice` and
`Quot.sound`. The count includes Lean-generated declarations. It does not
measure application coverage. Tests needing the original images skip when the
images are absent. For a faster local iteration use `lake build GatewayExecution`
or `lake build GatewayJSONHistory`.

## Rebind all proof inputs to the original firmware

The schema 2 report records a scope decision and required Lean theorems
for each claim. The evaluator rejects missing claims, unaudited targets,
and changes to the verdict outside the reviewed categories. It hashes the
proofs, generators, mutation tests, frozen protocol and toolchain inputs.
Replaying the earlier schema requires its original source revision.

The [v0.3.0 replay](https://github.com/ANRGUSC/rv2lean/actions/runs/51299284263) used the original pairs from their first source, the artifacts of [Actions run 50679508275](https://github.com/ANRGUSC/rv2lean/actions/runs/50679508275). **Those artifacts expire on January 4, 2027.** The same three archives are kept as assets of release `firmware-originals-run-50679508275`. The release is a draft, so only people with write access to this repository can open it.

The [manual workflow](../../.github/workflows/original-pairs.yml) downloads the archives from that release, checks them against hashes written in the workflow, and repeats the replay. It has three inputs.

- `mode` is `replay` by default, which requires an exact match with the recorded evidence. `record` runs the same checks without that comparison and uploads a new report for review as `development-evidence-new-record`.
- `against` selects the recorded evidence that a replay must match: this directory's v0.3.0 record, or the later one under `evaluation/nfm2027`.
- `ref` selects the sources to check. Use `v0.3.0` to replay the evidence of that release.

The workflow uploads the report only. The firmware never leaves its runner.

To run the checks on your own machine, keep a local copy of the three pairs. With write access, or once the release is published, download them with GitHub CLI.

```sh
set -eu
mkdir -p build/originals build/pairs
gh release download firmware-originals-run-50679508275 \
  --repo ANRGUSC/rv2lean --pattern '*.zip' --dir build/originals
(cd build/originals && sha256sum --strict --check) <<'EOF'
9c1e6d191855d9569f9d340559a824da34f8d86cbdb1d6767a5c075d6ef04b5a  gateway-c3-paired-executables.zip
0a07a2e486075bec64658f088656dd07f1243ade86705e4cf5f4696428a735ac  tasmota-c3-paired-executables.zip
f457847fba8dd4f99ebffeb79113379ed47313104830d49e63005fab711ae4b4  emonwifi-c3-paired-executables.zip
EOF
for app in gateway tasmota emonwifi; do
  unzip "build/originals/$app-c3-paired-executables.zip" -d "build/pairs/$app"
done
```

Each subdirectory must contain `firmware.elf` and the app-only `firmware.bin`.
With the original pairs in place, the following command runs the whole suite,
including paired mutation tests. It writes the JSON result to standard output
only on success. Store it alongside trusted copies of the inputs.

```sh
python tools/firmware_evaluation.py build/pairs > build/development.json
python tools/firmware_evaluation.py build/pairs --replay benchmarks/firmware-c3/development-evidence.json
```

The second command compares a fresh run to the [recorded development
result](development-evidence.json). It requires an exact match, including both
file hashes for every app, toolchain pin, proof sources, binding scripts and
the frozen requirements. This is a comparison to a trusted record. It does
not authenticate a record edited together with its sources. New builds have
separate window comparison commands.

A change to any hashed source makes the comparison fail, by design, until a new
result is recorded. Until then the file holds the result for v0.3.0. The
evaluator reports changed sources before it starts Lean.

A failed or expired download cannot be
replaced by a fresh build in the original-pair evaluation.

## How the example memory maps are checked

For each original ELF the evaluator checks that the linker symbol
`_heap_start` agrees with the end of `.dram0.heap_start` and that no
allocated DRAM section extends beyond it. This includes the IRAM alias
reservation and uninitialized data, neither of which can be inferred from
the initialized app bytes alone. The host regenerates
[the three limits](FirmwareHeap.lean) and compares them byte for byte.

[Lean checks](FixturePlacement.lean) place selected stacks, buffers and
heap objects at or above those limits and below the C3 DRAM ceiling.
[Fourteen gateway boards](GatewayFixtureLayout.lean) also check pairwise
separation in each initial map. The ESPHome binding checks both the
read and write virtual method addresses against the original ELF symbols
and the table bytes in both files. The evaluator checks symbol types,
locations and sizes for eleven gateway objects and eight Tasmota objects,
including the queue and the relay command mailbox. It separately checks
the initial queue-length word in the ELF and app.
These are checks on modeled allocations.
They leave allocator success, stack ownership and task initialization open.

## What is checked

| Claim | Checked evidence | Key obligations still open |
|---|---|---|
| GW-ORDER | [Ordered attempts and removals across map movement](GatewayAdmissionSchedule.lean), [two distinct records from an empty queue](GatewayTwoRecords.lean), [copy to reader](GatewayContentBytes.lean) and [a failed dispatch](GatewayScheduleDispatch.lean) | All caller, allocator, serialization, parser and scheduling paths |
| GW-ACCOUNT | [Every represented prefix](GatewayAdmissionSchedule.lean), [intervals spanning an unfinished callback](GatewayPrefixes.lean), delayed pre-lock checks, [an interrupted measurement](GatewayAdmissionInterleave.lean) and [a failed parse](GatewayScheduleWitness.lean) | Coherence of multiword reads and all task and memory handoffs |
| TS-OFF | [Ten command and source cases](Tasmota.md#compiled-dispatch-and-the-gpio-store-trace) from the command buffer through the compiled driver and sensor callbacks to exactly one GPIO register write, with a [joint entry state](TasmotaOffEntry.lean) for each of 400 combinations of command, relay state, polarity, power-on policy and energy driver. An earlier [checkpoint replay](TasmotaOffWitness.lean) also covers eight token case combinations at recognition. | Fidelity of the modeled service calls, reachability of the entry state from boot, other spellings and sources, unaligned access, scheduling and interrupts, and the physical relay |
| TS-PERSIST | [Model counterexample](TasmotaLatest.lean) with a successful NVS commit and a stale but readable file, [the same outcome with the filesystem always mounted](TasmotaOpenFailure.lean) after one failed open, [that failed open](TasmotaHeapFailure.lean) derived through the linked code from one refused 659-byte allocation, plus [all 36 save decisions](TasmotaMatrix.lean) | **[Disproved in the storage model](Tasmota.md#verdict)**, conditional on [its premises](Tasmota.md#the-verdict-in-the-words-of-the-protocol). An [emulator replay](Tasmota.md#emulator-replay) injects the failed open. The refused allocation is a modeled reply. Occurrence on hardware, the flash contract and omitted setup remain unverified. |
| EM-CHANNEL | [Finite UART report partitions through JSON entry](EmonAvailability.lean), [three routed examples](EmonStream.md) and unsigned publication | General deserialization, other number formats, driver and ROM correspondence |
| EM-RESTART | [Two MSG observations, timer capture and serviced UART command](FirmwareObservation.lean) for supported nonincreasing positive counters, [counter preservation through reception and dispatch](EmonContinuity.lean), and [the version parser, the return from `loop()` and its next entry](EmonLoopReentry.lean) | Interference between calls of `loop()`, logger and JSON handler contracts, ABI and scheduler correspondence |

## Gateway schedules and observable order

The strongest current [schedule theorem](GatewayAdmissionSchedule.lean)
accepts an initially empty queue with the linked cache initializer or a
refreshed zero. Both the ELF and the app store `ff ff ff ff` at
`queueLength` (`0x3fc94d0c`). The signed comparison sees −1. In the
two first-operation examples the producer reaches the push entry after
a successful acquisition, and an empty drain rewrites the word to zero.
These are alternative first operations. Which one runs first depends on
the scheduler. Earlier application code can also change the initializer.

Producers may pause after the compiled slot and capacity checks. A producer can resume
once with that observation after other operations have occurred. A single
consumer may also pause after measuring a nonempty queue. The occurrence
number is assigned by the linked push commit. Waiting order and the
return value of the enqueue function do not assign IDs.

For every finite prefix Lean proves the following equalities of lists.

- **Admissions** equal removals followed by resident records. Admission IDs
  have no duplicates. This implies both multiset conservation and that
  every removal has a prior admission.
- **Removals** equal completed records followed by the optional active
  record. A parse failure completes a removal without a dispatch attempt.
  A failed local dispatch still counts as an attempt.
- **Rejections** equal the rejected events of the prefix, in order.
  Empty input, full cache, an empty drain and failed acquisitions are
  separate from admissions.

The [iterator distance](GatewayAdmissionDistance.lean) and [cache
checks](GatewayAdmission.lean) operate on the linked instructions. The
drainer refreshes the cached word before removal. In the schedule model,
the cache is either the initial all-ones word or a sampled length
at most one greater than the current resident count.
A full rejection implies at least 17 residents. Neither the check nor a
successful pre-lock read reserves space.

[A concrete interleaving](GatewayAdmissionRace.lean) starts with 18
resident occurrences and cached count 17. A producer passes its check.
The drainer refreshes the cache to 18 and removes one, leaving 17
resident. A new producer sees the cached 18 and takes the full-rejection
branch. The earlier producer retains its permission. This checks a suffix
from a preloaded state with register handoffs. It does not establish
that the RTOS reaches that initial state from boot.

[GatewayService](GatewayService.lean) associates each admission with its
string bytes and a fresh ID. Reused slots and equal records remain distinct.
[Relocation](GatewayRelocation.lean) preserves the live sequence for
overlapping map moves in either direction. [The linked commit](GatewayEdgeCommit.lean)
and [a nonempty recentering example](GatewayRecenter.lean) exercise the
moving-map case. The map copy itself must satisfy the transfer contract.

[The string path](GatewayContentBytes.lean) follows a positive count of
scalar byte or word transfers through the constructor, ordinary enqueue
and the parser's input range, starting at a prepared copy loop on an
empty queue. The two ABI transitions preserve memory. A [heap-string
example](GatewayContentHeap.lean) also exercises the unrolled path.
[Allocation request and return](GatewayContentHandoff.lean) and the
[reader](GatewayContent.lean) have separate parametric proofs.
[The guarded witness](GatewayAdmissionWitness.lean) follows a real copy,
admission, removal, modeled parser error and linked no-dispatch result.

[A two-record schedule](GatewayTwoRecords.lean) starts from an empty queue
and has both records resident before the first removal. The payloads differ
in one byte. `compiledOrder` removes and classifies them in admission order.
`onlyFront` shows that no step of the schedule relation can remove the second
record first. Both parses fail in this example, and the serializer, mutex,
parser and task switches are the same models as in the single-record cases.

The schedule requires coherent multiword distance samples, actual return
states for modeled calls, serialized consumer behavior, preservation of
live storage and iterators between observed steps, and a valid initial
queue. These assumptions still require a correspondence proof for all
runtime paths. The examples use selected ABI returns. They do not cover
every allocator, serialization, parse and dispatch path or show that the
RTOS enforces the required atomicity.

### Supporting fixed-map proofs

- [GatewayExecution.compiledQueue](GatewayExecution.lean) handles arbitrary
  finite prefixes on a stable deque map. From actual iterator words, the
  [branch lemmas](GatewayEdgeGuard.lean) select the slot and test whether its
  index is 20. [Four machine lemmas](GatewayDequeMachine.lean) cover ordinary
  commits and switches to another block. [The invariant](GatewayDeque.lean)
  derives removal order and conservation using map entry and index as the
  occurrence ID. It permits nonmonotone block addresses. Intervening code
  must preserve both iterators and provide the correct call returns, map
  entries, stack and memory permissions. This projection checks cursor
  events. It does not classify dispatch outcomes.
  [GatewayPrefixWitness.compiledFourArms](GatewayPrefixWitness.lean)
  constructs a nonempty execution from an actual board fixture. It executes
  both arms of each branch across the four operations, the constructor, inline
  disposal and all four cursor commits. The map points to a lower-address
  block. Allocation and deletion use explicit return models and the parser
  call is skipped after checking its arguments.
- [GatewayOrderedDispatch.ordered](GatewayOrderedDispatch.lean) combines
  the stable-map queue steps with a single serialized consumer. Producers
  may push while the consumer owns a removal. Each completion takes its
  label from the parser return register and, on the dispatch path, a
  sequence of instruction steps through the [linked body](GatewayPublishImage.lean),
  its return and the caller's counter branch. Interrupt and ROM inputs
  cannot stand in for a dispatch return. Interrupted dispatches remain
  outside the proof. Lean proves that the counter update
  preserves all eight iterator words. For every represented prefix,
  classified IDs followed by the optional active ID equal the removals.
  The removal list followed by the residents equals the admissions.
  This requires the correct parser handoff for the active record, both
  iterator frames during omitted calls, and the stated single-consumer
  discipline. It does not prove that every real execution has that shape.
  The four-operation witness above tests the cursor projection only.
- [GatewayPayload.bytes_fifo](GatewayPayload.lean) connects admission bytes to
  the compiled reader stack range on a single non-reusing block. It requires
  protected live strings and correct reader metadata. The [concrete proof](GatewayJSONHistory.lean)
  discharges those checks for two copies of `{"v":1}`, including the linked
  IRAM copy loop and both removals. Here the supplied ABI outcomes are a
  failed attempt followed by a parse error. The [joined topic trace](GatewayPublishJoined.lean)
  executes the failed dispatch itself, with modeled parsing and mutex give.
- The [entry guards](GATEWAY_QUEUE_BOUNDARIES.md) reveal a cached capacity
  decision. Empty input may return true without admission. Both observations
  matter when assigning IDs at push. No atomic capacity or remote delivery
  guarantee follows.

Firmware execution uses explicit C3 board fixtures. TLS initialization, task
switches, flash behavior, allocator contracts and external calls are not
proved merely by inspecting an ELF. The existing proof loader continues to
reject unsupported TLS-bearing images. No device execution is claimed.

## Evidence to freeze before proof tuning

For each application retain its original linked ELF and matching app-only BIN,
complete configuration (never credentials), source and transitive dependency
revisions, compiler identity and optimization, exact build commands, target,
artifact digests and evidence linking the configuration to a real workflow.
The public record may identify upstream GPL/CC files without copying them here;
generated artifacts must respect upstream redistribution terms.

Predeclare finite build and claim matrices, including at least one unseen
configuration per application evaluated only after tool freeze. Record initial
results before any tuning. Keep failures in the denominator and version
subsequent evaluations. Freeze each functional statement, environment contract
(ROM, interrupt nesting and scheduler, flash atomicity, external link semantics),
and proof acceptance conditions with reviewer signoff. Allow no exclusion of
reachable behavior after looking at a failure without withdrawing the original
claim and starting a separately labeled evaluation.

## Pair preflight

After building the original firmware without source edits, run:

```sh
python -m pip install -r requirements.txt
python tools/firmware_preflight.py path/to/app.elf path/to/app.bin > build/preflight.json
```

This inventories exact ELF/app identity, ESP32-C3 chip and image integrity, and
file-mapped executable spans. It fails closed on mismatch and explicitly does
not issue an application proof. It also does not authenticate builder identity,
prove the bootloader mapping, model hardware or certify unexamined sections.
The current low-level `--esp32-c3 --idf-app` selector can be used for scoped
lifts following the separate [firmware guide](../../docs/firmware.md).

## Qualification, not just installation

A clean run by us, using published instructions and stock RV2Lean, must close
every frozen release-critical claim on each designated supported build,
including unseen cases, with proof replay bound to the exact executable and
reviewed specification. A changed executable or stronger statement must not
pass on old evidence. A reported path restriction, state-only certificate,
open obligation, unreviewed property, or a finite simulator trace is not a
closed guarantee. Record those outcomes distinctly. External adoption is
useful follow-up, not an acceptance dependency.

The candidate intake workflow runs the unmodified upstream OpenMQTTGateway
C3 build through PlatformIO 6.1.19 and records the resulting package inventory.
It is a development intake job, not a frozen transitive dependency lock or
held-out evaluation. Source/binary publication and proof replay are separate
from collecting the job's build logs and intake JSON.

## First measured third-party build

[Gateway CI 50643764532](https://github.com/ANRGUSC/rv2lean/actions/runs/50643764532)
compiled the unmodified OpenMQTTGateway v1.9.1 airm2m_core_esp32c3 profile.
Its [intake evidence](https://github.com/ANRGUSC/rv2lean/actions/runs/50643764532/artifacts/17372782811)
matched 1,489,452 executable bytes in two ELF sections to the app BIN.
It records package versions, not a frozen lock for every transitive dependency.
The reported proof status is **not attempted**, not a functional claim.
A later probe records first-pass RV2Lean state-only tool results separately;
even checked state correspondence does not close any application guarantee.

## TLS runtime boundary

The actual emonWiFi build has a PT_TLS segment. The existing static
firmware selector rejects it before instruction decoding. The inspection gate
may identify the pair, but the proof loader still refuses it. The small Lean
TLS allocation model follows the layout described in the pinned
[ESP-IDF 6.1.1 RISC-V port](https://github.com/espressif/esp-idf/blob/v6.1.1/components/freertos/FreeRTOS-Kernel/portable/riscv/port.c#L2437-L2506):
rounded reservation, 16-byte alignment, initialized bytes, zero fill, and
the per-task thread pointer. It does not establish the linked initializer
bytes, compiled runtime behavior, context-switch correctness, or an
application guarantee. Those remain open proof obligations.
