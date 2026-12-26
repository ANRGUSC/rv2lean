# ESPHome emonWiFi development evidence

These are conditional and path-restricted machine proofs for EM-D. Both frozen claims in
[FIRST_TOUCH.md](FIRST_TOUCH.md) remain open. No EM-H data was used.

## Replay

Extract [the EM-D pair](https://github.com/ANRGUSC/rv2lean/actions/runs/50679508275/artifacts/17399395350).
That artifact expires on January 4, 2027. The same archive is one of the preserved
[original pairs](README.md#rebind-all-proof-inputs-to-the-original-firmware).
From the repository root, with the pinned Lean and Python dependencies installed, run

```sh
python tools/firmware_emon.py path/to/firmware.elf path/to/firmware.bin
RV2LEAN_EMON_PAIR=path/to python -m unittest discover -s tests -p test_firmware_emon.py
python tools/firmware_stream.py path/to/firmware.elf path/to/firmware.bin
lake build EmonEntry EmonStartup EmonHistory FirmwareObservation
lake build EmonContinuity
lake build EmonLoopReentry
lake build EmonStreamRoute
lake build EmonStreamLoop EmonBinary32 EmonAvailability
```

The first command checks both full-file identities, compares executable
sections, verifies the selected constants in ELF and DROM, and regenerates
[EmonWindows.lean](EmonWindows.lean) in memory for an exact comparison.
For a fresh build, `--compare-build` allows different full-file hashes while
checking those same windows at the same addresses. It reports both hash
pairs and cannot establish identity outside the windows. A standalone Lean
build checks the embedded inputs, without establishing their provenance.
The mutation test uses the original pair to check that changing the branch
and recomputing the file identities still changes the required proof input.
No command bypasses RV2Lean's TLS restriction on whole-image proofs.

## Restart

[EmonEntry.supportedObservation](EmonEntry.lean) constructs the parser
layout for either prefix and any suffix within the 1024-byte line limit.
It derives the unsigned bound on the previous counter from its digit
sequence. The single-observation theorem takes the previous word as an input.

[EmonHistory.serialized](EmonHistory.lean) executes two observations.
The first starts at the dispatch site with a zero counter, no retries
outstanding and an arbitrary supported positive MSG reading. After
the linked parser returns, the unsigned branch takes the increasing
path. The byte load and branch at `0x42011072` skip retries. The store at
`0x4201105c` commits the parsed word at object offset 28. The second
observation requires that this word survives until dispatch. Its value
follows from the first execution. Each observation independently allows
either supported prefix. The first trace stops at `0x4201105e`, before
the epilogue. The interval through the next dispatch, including assembly
of the new line, is a frame assumption. This history excludes outstanding
retries during the first reading.

[FirmwareObservation.servicedPair](FirmwareObservation.lean) constructs both
dispatch boards from byte lists and arbitrary register tails. The second
board reloads the value proved stored on the first path. For a positive
second count no larger than the first, the proof supplies a concrete service
state on a different stack and derives the UART command under the ABI.
Reconstructing the second board does not prove that intervening runtime
code preserves the counter or that the scheduler eventually runs the callback.

The [allocation checks](EmonRefresh.lean) place the 1025-byte buffer,
including room for its NUL, at component offset 32. The 16-bit line cursor
at offset `0x422` is distinct from the 32-bit MSG counter at offset 28.
The linked component occupies 1088 bytes ending exactly where the UART
object starts. Both are in BSS, which ends at `0x3fc9a180`. The proof
fixtures use aligned stack frames around `0x3fca5000` and a copied
capture at `0x3fca6000`, above BSS and outside the shared IRAM reservation.
Their actual allocation by the runtime is an assumption.

[EmonEntry.compiledFromCaller](EmonEntry.lean) checks the AUTO test,
handler call and four register saves before following the handler through
the request and serviced callback. It uses the linked object, UART and a
fixed caller stack. Text starts at the opening-brace test at `0x4201130a`.
JSON starts at `0x42011320` after the separate JSON handler returns.
The [earlier JSON handler](https://github.com/esphome/esphome/blob/96ac1ea5ace2297abaa705608b70e30861b324ae/esphome/components/emontx/emontx.cpp#L129-L168)
must return with the line and previous count
intact. A separate handler theorem below allows different stack addresses.

[EmonTimer.compiledRefresh](EmonRefresh.lean) covers the handler at
`0x42011008` after the stack prologue. The caller supplies a complete
observation and the previous nonzero counter. The two prefixes are exactly
`MSG:` and `{"MSG":`. The [prefix proof](EmonRestartPrefix.lean) includes
short text and long text falling back from the JSON test. The
[linked decimal loop](EmonRestartScan.lean) consumes up to nine leading
digits from an arbitrary suffix and stops at a nondigit or the end. The
bound makes overflow impossible. The theorem requires a positive result
no larger than the previous unsigned word at component offset 28.

The [request instructions](EmonTimerRequest.lean) check the pause flag,
issue LF at the UART interface and enter the timeout API at `0x4200e8f4`
with the component, ID 1, delay 250 ms and a pair containing callback
`0x42011522` and the same component. Registration is an observation at
the API. Servicing that timer is a separate premise. The
[callback](EmonTimerCallback.lean) can run at a different time on an
independent stack with a copied capture. For any such service with the
same active component and device, the trace enters the UART method
first with a single byte 118 (`v`) and then with a single byte 10 (LF).

The [ABI](EmonRefresh.lean) allows the logger, UART and ROM calls to change
unrelated memory and caller-save registers. It requires returns through
the actual link, preserved live registers and local words, a readable
`v` followed by NUL and ROM `strlen` returning one. The final UART call
does not have to return. The proof makes no physical transmission claim.
The [checked examples](EmonRestartReading.lean) include 43 to 42, equality
at 42 in JSON, and ten digits truncated to nine. `Checked.nonvacuous`
exhibits a serviced callback with fresh stack and capture addresses.

[The startup replay](EmonStartup.lean) begins at `0x42010492` in compiled
global setup. It decodes through the stores of the UART pointer and AUTO
mode 2, and runs the EmonTx setup branch on this memory. It uses an
initial RAM fixture, models 47 returning calls and implements two packed
halfword stores as byte pairs. It checks the UART vtable
and write method, initial zero MSG counter and zero line length. The ELF
binding checks both static object symbols and sizes, the exact BSS span
and the two BSS boundary symbols. These checks establish that the mode
and device assumptions match the selected build. They do not prove
task initialization or that earlier handling of a JSON line preserves the
input. The timer and device contracts still need runtime validation.

### Consecutive observations on one machine state

[EmonContinuity.consecutive](EmonContinuity.lean) joins the receive loop and
the handler. It starts at the availability call `0x42011254` with an empty
line and no outstanding retry. For any admitted partition of the first line,
the linked code assembles the line, dispatches it and stores an increasing
count. For any later state satisfying `Resumes`, and any admitted partition
of a second line with a positive count no larger than the first, the linked
code reaches the restart branch. The version request is registered, and any
service of it enters the UART method with `v` and then LF.

The second counter is not an input and no board is rebuilt at dispatch.
Unlike `EmonHistory.serialized` and `FirmwareObservation.pair`, this result
proves that the counter survives reception.

- [EmonReceive.reportsKept](EmonReceiveFrame.lean) shows that polls, reads,
  byte appends and line completion change no load outside the line, its
  cursor and the 64-byte read array. The polling window contains no store.
- [EmonDispatch.restart and increasing](EmonDispatch.lean) run dispatch, the
  prologue, both prefix comparisons, the parse and the branch on any board
  with the stated loads and any loop stack above the UART object. At the
  store's successor the return address `0x42011334`, the object, the line
  length and the read cursor are still in the handler's frame.
- [EmonOracle.steps_sound](EmonOracle.lean) justifies the symbolic runs. A
  run that uses only listed loads is a fetched path on every board where
  those loads hold. Stores and unlisted loads are rejected.

**`consecutive` takes `Resumes` as a premise.** It covers the interval from
`0x4201105e` to the next availability call. It requires the component words
from offset 8 through 31, a zero cursor, the UART vtable pointer and the DROM
constants to be unchanged, with the loop's stack and object registers restored.
The old line bytes, the stack contents and all other memory are unconstrained.

[EmonResume](EmonResume.lean) shortens that interval. `handoff` follows eleven
linked instructions: the jump at `0x4201105e`, the epilogue at `0x42011066` with
its four stack reloads, stack adjustment and return, and the four instructions
at `0x42011334` that call `parse_version_line_` at `0x420110ac`. They change no memory, so the stored
counter is kept. `throughVersionCall` restates the theorem for two observations
with `Resumes` starting at that call.

[EmonLoopReentry.acrossCalls](EmonLoopReentry.lean) does not take `Resumes` as a
premise. It runs the linked code of that interval. The handler returns,
`parse_version_line_` rejects the MSG line, the cursor passes the LF, and `loop()`
restores its caller's registers and returns. A later call enters at `0x420111ba`,
saves the registers, checks the pause state and reaches the next poll. Each
availability report is a separate call, so a line may arrive over any number of
calls.

**One premise remains between calls.** `Between` requires that nothing else changes
the memory map, the component from offset 8 through the received bytes, the line
cursor, the UART vtable pointer or the listed DROM constants. Registers, stacks and
other memory may change. The next call must be a call of `loop()` on the same
object, with room for its frame above the UART object (`Called`). Neither condition
is proved of the scheduler or of other tasks.

The theorem starts at a call with an empty line, active version handling, no pause,
no registered line callback, no outstanding retry and a stored count below the first
reading. Each line must end
its availability report. The logger and JSON handler contracts below remain. For
this theorem they must also preserve s2, s4, s5, s11 and the words that `loop()`
saved for its caller (`Nested`), as the calling convention requires. UART reads are
still the device model. `EmonLoopReentry.Checked.serviced` satisfies every premise
together for lines received by one call each, and reaches the serviced command.

The [environment](EmonContinuity.lean) also assumes that the line logger and
the JSON handler return under the calling convention and leave the component,
the line and the listed constants unchanged. They may change caller-save
registers and other memory. The JSON handler assumption is used only for the
JSON prefix. The read model still writes exactly the requested stack bytes.

`EmonContinuity.Checked.serviced` satisfies every premise together, for all
supported pairs of single-report lines, and reaches the serviced command.
EM-RESTART remains conditional. The byte bindings now include the version parser
(`versionLine`), the entry of `loop()` (`loopPrologue`) and the prefix string that
the parser compares (`versionPrefix`). The [v0.3.0 report](development-evidence.json)
includes `EmonContinuity` in its earlier form and `EmonResume`. It predates the
modules for the version parser and for the next call of `loop()`.

### Concrete trace and progress assumptions

[EmonBinary.lean](EmonBinary.lean) checks the unsigned branch at
`0x42011052` for all loaded counter pairs. Its concrete run begins in the
loop at `0x4201130a`, after the complete line `MSG:42` has been assembled
and the previous counter is 43. The linked code checks AUTO mode, calls
the parser, compares the text prefix using IRAM `strncmp`, and executes the
decimal loop. It clears lock support, sets the retry budget, checks pause,
and reaches the UART virtual call with a framing LF. It reaches
`Component::set_timeout` with ID 1, delay 250 ms, callback `0x42011522` and
the object capture. A modeled return lets the caller store 42. Invoking the
captured callback reaches separate UART writes of `v` and LF. Other checks
cover equality, increasing count, non-digit input and pause.

The UART boundary is entry to `IDFUARTComponent::write_array`. Calls to
this method, logging, ROM `strlen` and timer registration have fixture
returns that preserve memory and all registers except the result and PC.
The callback bytes are assumed available when the scheduler runs it.
There is no claim of physical transmission. This case requires serialized
processing, active version handling, unpaused UART, sufficient resources,
and an uncancelled timer that is actually serviced. The
[pinned scheduler](https://github.com/esphome/esphome/blob/96ac1ea5ace2297abaa705608b70e30861b324ae/esphome/core/scheduler.cpp)
cancels an existing timeout with the same owner and numeric ID when
installing a replacement. Two restarts within 250 ms need not produce two
version commands. A pause at first
request suppresses scheduling. A later pause may suppress the callback's
command even if the callback runs. The active-observation contract excludes pause transitions, timer replacement,
boot requests and increasing-counter retries. The
[UART implementation](https://github.com/esphome/esphome/blob/96ac1ea5ace2297abaa705608b70e30861b324ae/esphome/components/uart/uart_component_esp_idf.cpp)
marks a short write as a component failure. That failure is downstream of
the observed call boundary.

## Channel

See [the line, routing and publication proofs](EmonStream.md) for the
driver contract, contiguous read loop, chunk-independent assembly and
the three one-field JSON routing examples.

[EmonChannel.lean](EmonChannel.lean) runs the three setup calls into the
linked registration routine with one initially empty slot table. The
initial registers and the transfers between calls are fixture inputs.
The resulting table is used in the forwarding theorem.

| Tag | Key address | Sensor address |
| --- | --- | --- |
| V1 | `0x3c0b4c88` | `0x3fc94e78` |
| P1 | `0x3c0b4ca0` | `0x3fc94e2c` |
| E1 | `0x3c0b4cb8` | `0x3fc94de0` |

At `0x420117ce` the linked branch skips conversion and publication for
a null lookup. At the conversion return, for **every 32-bit pattern**,
the three instructions starting at `0x420117d6` pass the selected slot's
sensor and those same bits to `Sensor::publish_state` at `0x42017e3e`.
Selection of the correct slot is a premise of this forwarding lemma.
The receive proof now covers arbitrary finite availability partitions up to
JSON entry. General JSON parsing, lookup, unique iteration and conversion
over the full numeric domain remain open.

### Rounding-sensitive integer

The numeric witness begins at `0x42012dd4` with the ASCII token
`16777217` already buffered. Linked `parseNumber` and `setInteger` code
stores the unsigned variant (tag 10) with value 16,777,217. The witness
supplies that variant at the member-lookup return and executes `asFloat`
to the ROM `__floatunsisf` entry at `0x40000810`. Under round-to-nearest
ties-to-even, the expected result is 16,777,216 (binary32 `0x4b800000`).
The test supplies that ROM answer and verifies the return to the forwarding
site with the same bits. Neither the ROM implementation nor an arbitrary
decimal parser is certified by that example.
