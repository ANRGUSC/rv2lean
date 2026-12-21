# Gateway queue binary observation boundaries

Evidence: [pinned earlier intake artifact](https://github.com/ANRGUSC/rv2lean/actions/runs/50650005454/artifacts/17376439496),
source `1b28de93a4853020e4ad39c4a25562c23218d818`, profile
`airm2m_core_esp32c3`. The report records executable-section agreement,
ELF SHA-256 `c6ad2ba064bf5b1e65f0d37943a8c5f5e516f297da7e394cdcd900dc34e12283`,
BIN SHA-256 `e9323234788a647bc83a2cfb930b53b7c5c89234f8bb4f5b76cbe9a6dbbad3bd`.
The ZIP contains the consumer disassembly but not the original paired files or
the timed producer's body.

| PC | Consumer observation in that disassembly |
|---|---|
| `0x42054098` / `0x4205409c` | Call semaphore take with handle loaded from `xQueueMutex`; branch only on nonzero return. |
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

For GW-ORDER, attach a *ghost occurrence ID* to the successful producer push,
not the string contents or boolean return: identical JSON can occur twice, and
empty JSON returns true without pushing. Then show the held-mutex consumer reads
that occurrence and pops it even on parse failure. The guard reads queue length
before taking the mutex; a mutex-contract proof and a single ordinary drainer
must connect that observation to a nonempty front at acquisition. Exclude the
separate administrative restart loop that clears the queue. The linked
producer/consumer callees, resource/lifecycle conditions, and concrete-to-ledger
relation remain open; no application verdict changes.

## Fresh paired-byte validation

[Exact-head CI artifact](https://github.com/ANRGUSC/rv2lean/actions/runs/50679508275/artifacts/17398568244)
validated locally: ELF `1c7f1cafd589e27cc12e9e4b1ff834676434189d7925bd8a466976fbf5fce83b`,
BIN `7051d62967dc8622a6ce798fd5e7f7229dc3a5255f77b8d81f88c2ff4c1d402d`. These files differ
from the earlier pair but both complete executable section hashes agree with the earlier report
(1,489,452 bytes); all 110 original consumer-window bytes match.

The binder also checks these exact linked windows:

- Same-block push: the queue at `0x3fc9b638` supplies finish.cur at +0x18 and
  finish.last at +0x20. If cur differs from last−24, `0x42055558` calls
  the string copy constructor at `0x420371cc` with destination cur and source
  the serialized string. `0x42055560` stores the incremented cursor. The
  block-edge auxiliary path at `0x42055578` is not covered by this window.
- Same-block pop: `0x42051e56` reads start.cur at +8 and start.last at +0x10;
  the non-edge arm passes the original start.cur to `_M_dispose` at
  `0x4201c568`, then increments start.cur by 24 at `0x42051e72`.
  The edge arm at `0x42051e7a` is not covered by this window.
- In the linked dispose body, the inline string case data pointer = cur+8
  returns at `0x4201c580`; the other arm passes to the deallocator.

These are byte-bound observations, not a semantic proof. Missing: concrete
copy and parser footprints for the same occurrence, a no-interference/mutex
model, both deque block edges, and runtime evidence distinguishing duplicate
payloads and reused storage. Do not generate those observations from the ledger.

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
