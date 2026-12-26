# EM-D line assembly and channel routing

**EM-CHANNEL remains path-restricted.** The results below cover parts of the
input loop and the callback. The frozen [evaluation](FIRST_TOUCH.md) is
unchanged.

## Multiple availability reports

[EmonStream.reportsToJSON](EmonAvailability.lean) proves the receive path
for any finite sequence of word-sized availability reports, including
empty polls, with LF at the end of the last report. For each report the
linked instructions at `0x42011254` load the UART device and virtual
method at `0x3c0c341c`, then enter `available()` at `0x4201808c`. The
artifact check verifies the ELF method symbol and the table entry in both images.
The device model supplies that report's count. The return instructions
move the count to s4. The read loop below consumes that many bytes using
the compiled 64-byte cap. When a report before the last is exhausted,
the linked zero test branches to `0x420111e2`. The scheduler model resumes
at the next poll with memory and stack intact. No intermediate line data,
cursor or callback pointer is supplied by the model.

The proof starts with a concrete initialized fixture. For all admitted
partitions it reaches the JSON handler with the same input after deleting
CR and LF and appending NUL. This requires a leading opening brace, no
earlier LF and at most 1024 non-CR bytes before LF. It assumes successful
device reads, serialized re-entry, and the logger contract. It does not
cover a second line in the final report or the outer loop between polls.
[EmonLoopReentry](EmonEvidence.md#consecutive-observations-on-one-machine-state) runs
the return from `loop()` and its next entry for MSG lines.

## Complete receive batch

[EmonStream.batchCorrect and batchToJSON](EmonStreamLoop.lean) run from
the positive availability check through every byte and chunk on one
board. Start with a pending count equal to the supplied bytes including
one final LF, an initialized device, a writable stack array disjoint from the
component and UART device and a mapped line buffer. The count must fit in a machine word.
Before LF, allow arbitrary bytes other than LF with at most 1024 non-CR
bytes. Each request uses the compiled argument registers and link. The
successful `read_array` model writes that chunk to successive stack
addresses once. The linked loop then reads the actual stack cells, updates
the assembled line, tests the cursor and issues another request as needed.
A multiple of 64 payload bytes with no CRs requires a further read for LF.

This theorem constructs the execution from the input. No per-byte or
between-chunk register reset, line state, sampled length, branch result
or intermediate board is an input. The completed bytes are exactly the
input with CRs and the final LF removed, followed by NUL, with a cleared
length. Every iteration preserves the raw callback pointer. A leading
opening brace and a null raw callback in the initial state give the same
JSON entry and argument guarantees as the general partition theorem below.
The availability report, successful device reads, logger
return and scheduling are assumptions. This batch result covers a line
ending at the end of a single availability report. It does not cover
arbitrary stalls, failures or a second line in that report.

The [concrete board theorem](EmonStreamLoop.lean) instantiates this proof
with a stack at `0x3fca5000`, above the component and UART. It proves the
initial state preconditions for every word-sized pending count. For every
eligible line starting with an opening brace after CR removal, it reaches
the JSON parser with the exact line. The receive method pointer at
`0x3c0c3418` is checked against the linked `read_array` symbol and both
artifacts. The read result and its writes to the stack are still modeled.

## Linked read request and success path

[EmonStream.readArrayRequest and readArrayReturn](EmonStreamDriver.lean)
cover the instructions on both sides of `read_array`. For every positive
pending count `n`, the caller requests `min n 64` bytes at the stack pointer
and installs return address `0x4201128e`. The proof assumes the initialized
device pointer, virtual table and method address. Given a successful return
with preserved object, stack and count registers and space for a 64-byte
chunk without pointer wrap, the caller subtracts exactly the request,
sets the begin and end pointers and reaches the first byte load at
`0x4201129c`. The two proofs leave the device implementation, contents of
the returned array and subsequent loop iterations as separate obligations.

[EmonStream.loopTailCorrect](EmonStreamAdvance.lean) covers the ten linked
instructions after CR or a successful append. For a length at most 1024
and a cursor inside a chunk in low RAM, they bypass the callbacks,
increment the cursor exactly once and branch to another read request
at the end of the chunk or to the next byte load otherwise. Memory, pending
count, object, stack and end pointer are preserved.

## Universal line result

[EmonStream.allChunksToJSON](EmonStreamParser.lean) takes a sequence
of stack-byte observations from `EmonTx::loop`. Group them into reads of
at most 64 bytes in any way. Start with an empty mapped line buffer, allow
at most 1024 non-CR bytes, and end the line with LF. The linked instructions

- load the byte and the halfword length at object offset `0x422`,
- ignore CR, append an ordinary byte at the previous length and increment
  that length, or reset it and terminate the buffer with NUL on LF,
- call the logger on a nonempty line, check the raw callback pointer and,
  for an opening brace with no raw callback registered, enter
  `parse_json_` at `0x42010ef0`.

The parser receives the original object, the assembled buffer address and its
exact length. Every byte of that buffer agrees with the input after deleting
CRs. The theorem covers a 1024-byte payload with a terminator at index 1024.
It applies before JSON validity is known. The proof uses
[the branch and store lemmas](EmonStream.lean) and
[the assembly invariant](EmonStreamChunks.lean).

The interface is precise about what counts as a UART observation.
`Sample` requires the next byte in stack RAM at the pointer register,
the object register and instruction address at `0x4201129c`, and a frame
preserving the buffer, length and memory regions from the previous event.
`anyPartition` constructs a modeled execution for every eligible partition
given an initialized buffer and writable scratch byte. The constructive
model may reuse one stack cell. It does not establish that the actual
driver, outer loop or scheduler supplies these events without losses or
duplication. The logger returns through its link with the register and
memory frame specified by `EmonBinary.resume`. The overflow and paused
paths are outside this result.

## Compiled callback results

[EmonStreamRoute](EmonStreamRoute.lean) checks three complete scans of the
registered table. For each line the resulting call list is a singleton.

| Assembled line | Sensor address | Binary32 bits |
|---|---|---|
| `{"V1":16777217}` | `0x3fc94e78` | `0x4b800000` |
| `{"P1":16777217}` | `0x3fc94e2c` | `0x4b800000` |
| `{"E1":16777217}` | `0x3fc94de0` | `0x4b800000` |

A separate evaluator regression changes V1 to V2 and observes no calls.
The three positive results are kernel-checked theorems. Each scan carries
memory forward through the linked registration calls, UART polls and
reads, per-byte stores, JSON entry, closure construction, numeric token
parser and all three lookups. The first report ends after the first key
byte. An empty report follows. The third report ends after the first
three digits. The last report includes CR and LF. The proof
`shortCorrect` identifies this specialized execution with `reports`.
The stack pointer is checked before the JSON call. The lookup code resolves the pool slot, compares the key bytes
and returns the next slot or null. The compiled iterator decides whether
to convert and publish, advances to the next entry, and exits with the
cursor at the end of the table. Calls are recorded from registers on entry
to `Sensor::publish_state`.

The examples use a modeled allocation and a restricted JSON handoff
in `objectModel`. The handoff checks the assembled syntax, extracts the
two input key bytes and copies eight digits to the numeric buffer. It
constructs a single inline-key object with an adjacent value slot. The
linked number parser stores 16,777,217 in that slot. The conversion
reaches ROM `__floatunsisf` with this value. The ROM model computes the result
from the actual argument using `EmonBinary32.encode`. Round-to-nearest,
ties-to-even gives 16,777,216. These proofs still require the ROM
conversion contract, the two-byte `strlen` contract and a modeled
publication return. General JSON parsing, object representations, numeric
types and runtime environment correspondence remain open. The
[arbitrary-bit forwarding theorem](EmonChannel.lean) is separate.

## Unsigned publication for all 32-bit payloads

[EmonStreamScalar.unsignedToPublication](EmonStreamScalar.lean) starts at
the unsigned dispatch site with ArduinoJson tag 10 in the tag register and
a mapped payload word. For every such word the linked caller loads that
word and passes it unchanged to ROM `__floatunsisf` at `0x40000810`. For
any conversion function supplied at this boundary, the caller returns via
the actual link, restores the saved slot from the stack, loads the sensor
pointer from that slot and calls `publish_state` at `0x42017e3e` with exactly
the returned 32 bits. The frame assumption identifies the saved link, slot,
saved register and sensor field. This result does not prove ROM rounding,
the origin of the tag or the selection of that slot for arbitrary JSON.

[EmonBinary32.publish](EmonBinary32.lean) instantiates that interface
with an integer-only model of binary32 conversion. For nonzero unsigned
input, scale by 2²³ and divide by the largest power of two no greater
than the input. The normalized significand differs from this quotient by
at most half a unit, with an even result at ties. A carry rolls into the
next exponent. The proof covers zero separately and checks both tie
directions at 16,777,217 and 16,777,219 as well as the carry for
4,294,967,295. The ROM implementing this function remains a contract.
The ROM is outside the paired application images. The paired test
also runs [the Lean encoder](../../tests/EmonBinary32Probe.lean) against
Python's binary32 packing for values near each power of two and a
deterministic sample of unsigned integers. This host comparison checks
the specified encoding independently of the ROM.

## Reproduce

With the [development inputs](README.md) and pinned tools, run from the
repository root.

```sh
lake build EmonStreamRoute
lake build EmonStreamLoop EmonBinary32 EmonAvailability
python tools/firmware_stream.py build/pairs/emonwifi/firmware.elf build/pairs/emonwifi/firmware.bin
RV2LEAN_EMON_PAIR=build/pairs/emonwifi python -m unittest discover -s tests -p 'test_firmware_stream.py'
```

The stream checker compares the generated Lean packets for 15 code windows and
two startup windows to the original ELF and app. The code windows include the
restart retry test, the version parser and the entry and exit of `loop()`. They
also include the outer receive and advance windows, whose byte identity alone says nothing about conformance
to `Sample`. The mutation test changes each window separately in both
images and recomputes the enclosing image checksums. The original pair
must reject the replacement and a fresh window comparison must change.
The complete [development replay](README.md) also checks the registration,
number parser, conversion and data windows used by this path.
