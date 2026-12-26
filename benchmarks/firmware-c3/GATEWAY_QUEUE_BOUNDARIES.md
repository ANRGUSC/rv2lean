# Gateway queue binary observation boundaries

The [earlier intake artifact](https://github.com/ANRGUSC/rv2lean/actions/runs/50650005454/artifacts/17376439496) uses
source `1b28de93a4853020e4ad39c4a25562c23218d818`, profile
`airm2m_core_esp32c3`. The report records executable-section agreement,
ELF SHA-256 `c6ad2ba064bf5b1e65f0d37943a8c5f5e516f297da7e394cdcd900dc34e12283`,
BIN SHA-256 `e9323234788a647bc83a2cfb930b53b7c5c89234f8bb4f5b76cbe9a6dbbad3bd`.
The ZIP contains the consumer disassembly but not the original paired files or
the timed producer's body.

| PC | Consumer observation in that disassembly |
|---|---|
| `0x42054098` / `0x4205409c` | Call semaphore take with handle loaded from `xQueueMutex`. Branch only on nonzero return. |
| `0x420540de` / `0x420540e4` / `0x420540e6` | Load front string object pointer from `jsonQueue+8`, then the string data pointer and length. |
| `0x420540f6` / `0x420540f8` / `0x42054110` | Pass the data-start and computed endpoint to the compiled reader before the parser call. |
| `0x42054132` / `0x42054136` | Load the same queue base and call its deque `pop_front`. |
| `0x42054148` / `0x42054156` | Give the mutex before classifying parser success. |

`python tools/firmware_gateway_queue.py firmware.elf firmware.bin` first
preflights executable bytes across the pair, checks all three recorded consumer
windows, and records the exact timed overload's executable window digest. CI
also collects the timed overload's disassembly. A changed byte in any consumer
window must fail the binding. There is no success result without the paired
files. The digest does not identify the producer's commit point, and neither
the report nor these checks prove anything about a callee's effects.

For GW-ORDER, the proof assigns a fresh occurrence ID on each successful
push. Two identical strings can have different IDs. The producer can also
return true without pushing anything. The guard reads queue length before taking the mutex.
[The schedule invariant](GatewayAdmissionSchedule.lean) links a positive
sample to nonemptiness when the single drainer resumes, even after other
producers finish. Its preconditions include a coherent distance read, the
mutex handoff, and preservation of the queue by omitted code. Proving
these preconditions for all tasks in the linked firmware remains open.
The administrative restart loop that clears the queue lies outside the
ordinary operating interval.

## Fresh paired-byte validation

[Exact-head CI artifact](https://github.com/ANRGUSC/rv2lean/actions/runs/50679508275/artifacts/17398568244)
(expires January 4, 2027, archive kept with the [original pairs](README.md#rebind-all-proof-inputs-to-the-original-firmware))
validated locally: ELF `1c7f1cafd589e27cc12e9e4b1ff834676434189d7925bd8a466976fbf5fce83b`,
BIN `7051d62967dc8622a6ce798fd5e7f7229dc3a5255f77b8d81f88c2ff4c1d402d`. These files differ
from the earlier pair but both complete executable section hashes agree with the earlier report
(1,489,452 bytes). All 110 original consumer-window bytes match.

The same-block binder checks the following linked windows.

- On a same-block push, the queue at `0x3fc9b638` supplies finish.cur at +0x18 and
  finish.last at +0x20. If cur differs from last−24, `0x42055558` calls
  the string copy constructor at `0x420371cc` with destination cur and source
  the serialized string. `0x42055560` stores the incremented cursor. The
  block-edge auxiliary path at `0x42055578` is not covered by this window.
- On a same-block pop, `0x42051e56` reads start.cur at +8 and start.last at +0x10.
  The non-edge arm passes the original start.cur to `_M_dispose` at
  `0x4201c568`, then increments start.cur by 24 at `0x42051e72`.
  The edge arm at `0x42051e7a` is not covered by this window.
- In the linked dispose body, the inline string case data pointer = cur+8
  returns at `0x4201c580`. The other arm passes to the deallocator.

[GatewayEdge.lean](GatewayEdge.lean) separately replays a concrete block
transition with a lower-address second block. It assumes an allocation
result and a return from deallocation. Numeric slot order alone cannot
establish FIFO across blocks.

## Two admissions and two removals

Run `lake build Firmware` to check the same-block proofs from
source. Use the paired-image check below to bind the Lean images to a
particular ELF and BIN.

| Observation | What the replay checks |
|---|---|
| Push | Start at `0x42055544` with an already serialized string. Read the actual constructor destination from `a0`, execute the copy, and check the slot, length, terminator and committed finish cursor. |
| Reader | Execute the caller through parser entry. Read the byte range from `sp+104` and `sp+108`. The address distinguishes two identical strings. |
| Pop | Resume at `0x42054132`. Read the slot from `a0` at the linked destructor and execute the cursor update. Reuse the resulting memory for the next reader. |
| Classification | Execute the compiled branches with supplied ABI values. The first dispatch returns false. The second parser reports an error. Both cursors finish at `0x3fca6030`. |

[GatewayFixtureLayout.lean](GatewayFixtureLayout.lean) checks that the
initial board regions in these replays are disjoint. Stack and buffer
addresses lie in the reserved fixture range `[0x3fca3000, 0x3fcc0000)`,
above the GW-D ELF heap marker at `0x3fca2440`. The linked queue stays at
`0x3fc9b638`. These addresses model storage available to each replay.
They do not establish allocation success or heap availability at runtime.

[GatewayQueueScenario.lean](GatewayQueueScenario.lean) checks the one-byte
case and rejects a stale second occurrence ID or a second removal
without the first classification. [GatewayJSON.lean](GatewayJSON.lean)
repeats the run for two copies of `{"v":1}`. The linked IRAM `memcpy` at
`0x40391e78` copies one word and three trailing bytes. Changing the last
digit exercises the tail, and missing tail code stops the replay.

[GatewayJSONHistory.lean](GatewayJSONHistory.lean) constructs a machine
history using the cursor stores and invokes `GatewayFIFO.compiled_fifo`.
The proof also collects both payloads independently from the compiled
parser caller and verifies that each live slot retains its bytes across
every action. `compiledJSONPayload` applies
[GatewayPayload.bytes_fifo](GatewayPayload.lean) to show the two readings
equal the admitted strings in order, including their occurrence IDs.

The replay supplies the serialized input, caller state, parser and dispatch
results, and memory-preserving handoffs. It does not establish that these
particular results arise from parsing the same JSON twice. Scheduling,
mutex ownership, reset, heap-backed strings and slot reuse still require
separate evidence for a full application guarantee.

## Replay the actual proof images

From a source checkout, install the pinned Lean toolchain and Python dependencies
in `requirements.txt`. With the GW-D ELF and app-only BIN from the artifact
above, use the following commands.

```sh
python tools/firmware_gateway_replay.py firmware.elf firmware.bin --require-original > gateway.json
python tools/firmware_gateway_replay.py firmware.elf firmware.bin --replay gateway.json
```

The first command builds the firmware proofs and generates a temporary Lean
module from **entire selected function bodies**. The host preflights the paired
files, selects the unique symbol extent covering each requested range, and
records both file digests. This resolves the four identically named `getSlot`
clones by address. Lean walks instruction widths from each symbol start,
rejects partial packets, and checks that each slice equals the actual
`C.Image` used in the proofs, including its base, entry, widths and bytes.
Every slice has a negative control that flips a bit in its first byte.
The dispatch data literals are checked separately by the host.

For a fresh build, omit `--require-original` to generate a **new** report.
The second command requires the same pair, generated module digest, toolchain,
gateway proof sources and observation records. It recomputes the checks.
Keep the prior report as a trusted input. A matching report does not
authenticate the build or establish that the modeled paths cover all inputs.

To run the integration control after a successful build, set
`RV2LEAN_GATEWAY_PAIR` to a directory containing `firmware.elf` and
`firmware.bin` and run
`python -m unittest discover -s tests -p 'test_firmware_gateway_replay.py'`.
It changes the copy constructor in both files and regenerates the container
checksums. The changed pair passes preflight but fails both stale-report
reuse and fresh Lean image equality.

## Entry guards and rejected operations

`GatewayGuard.lean` starts at the timed producer entry `0x42055426` and
ordinary consumer entry `0x42054026` with concrete C3 boards. In the
linked producer the capacity guard loads a **cached** signed word at
`gp − 0x2f4` (`queueLength` at `0x3fc94d0c`). It branches to serialization
at 17, rejects at 18, and does not measure the current deque size there.
The consumer calls the actual iterator subtraction routine and refreshes
that cache **before** attempting the mutex. These observations cannot
justify an atomic capacity reservation.

| Observed branch | Tested behavior |
|---|---|
| One member, initialized −1, take succeeds | Reaches the push entry with cache still −1 |
| Equal deque cursors, initialized −1 | Refreshes to zero and returns without removal |
| Empty object, cached 18 | True return with no push, before the capacity check |
| One member, cached 18 | False return, blocked count increments |
| One member, cached 17, take fails | False return after inline string disposal, blocked count increments |
| Equal deque cursors, cached 17 | Cache becomes zero, return without removal |
| One resident, cached zero, take fails | Cache becomes one, return without removal |
| Successful takes | Producer reaches the push caller, consumer reaches the front reader |

The first two checks are [alternative first operations](GatewayAdmissionSchedule.lean)
from the signed initializer in the loaded image. Neither assumes an order
between tasks. The other cases are [entry witnesses](GatewayGuard.lean).
The cases check for writes across the entire 40-byte deque object.
The caller entry, linked slot traversal, distance, guard branches, stack
restoration and observed counters are exercised under explicit handoffs
for logging, JSON operations and synchronization. The fixtures supply only
the document and iterator fields read at these boundaries. They do not
establish callee completeness, scheduler behavior, or consistency of every
concrete record with a serialized payload.

## Interrupted measurement and complete schedule examples

[GatewayAdmissionInterleave.resume](GatewayAdmissionInterleave.lean)
allows the consumer to pause after instruction nine of the 23-instruction
deque subtraction, at `0x420523c8`. It has loaded the two map links and
the back block base. It has yet to read the back cursor. A sequence of
compiled pushes may now change the queue, provided the back cursor stays
in its current block. Lean derives the unchanged links from the cursor
commits and available space. Resuming the saved CPU on the new memory
for 14 instructions gives exactly the board obtained by measuring afresh
on that memory. The subsequent linked refresh stores the post-push count
and updates the high-water word. Separation of live strings from the two
globals supplies the payload frame for the schedule observation.

This establishes coherence at one interruption point under a stable map.
It does not cover moving the back cursor across a block boundary during
that pause, recentering, arbitrary instruction interleavings or processor
context save and restore. A compiled push history alone does not prove
RTOS eligibility.

The following two five-step schedules start with equal cursors and
a refreshed zero cache. Each checks the producer's slot and signed
capacity tests, the push after acquisition, the consumer's count refresh,
the removal after acquisition and the classification. Each assigns ID
zero to the first successful push. Both carry the queue memory across
the change of task. The compiled producer continues from the cursor
store at `0x42055560` into the mutex give at `0x42055562`. Both runs
check the handle, three zero arguments, callee and link. After the
modeled successful give, the producer destroys the inline temporary,
checks the stack canary and returns to its caller with a restored stack
and return value one. Only then does the consumer start.

| Schedule | Last observation |
|---|---|
| [GatewayScheduleWitness.compiledSchedule](GatewayScheduleWitness.lean) | The parser model reports failure for `{"v":1}`. Both compiled error conversions run. The branch skips dispatch. Lean checks the schedule certificate and accounting at each prefix. |
| [GatewayScheduleDispatch.compiledDispatch](GatewayScheduleDispatch.lean) | The restricted parser model reads `{"topic":1}` from the actual reader range. The linked dispatch runs 201 body instructions with publishing disabled. It returns false and reaches `0x420540bc` without incrementing the counter. The classified removal is a failed attempt. |

The second board also passes the linked-region and pairwise separation
checks. These are alternative executions using explicit serializer,
document construction, parser and semaphore contracts. The serialized
bytes are modeled. These examples do not
establish the allowed schedules from boot, general JSON behavior,
successful publication or broker delivery.
