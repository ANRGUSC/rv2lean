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
