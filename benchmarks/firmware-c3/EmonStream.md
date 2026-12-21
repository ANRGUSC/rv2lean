# EM-D line assembly and channel routing

**EM-CHANNEL remains path-restricted.** Two different results cover the input
loop and the callback. They share the linked instructions and an explicit
logger return model. Neither changes the frozen [evaluation](FIRST_TOUCH.md).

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

| Input before LF | Sensor address | Binary32 bits |
|---|---|---|
| `{"V1":16777217}` | `0x3fc94e78` | `0x4b800000` |
| `{"P1":16777217}` | `0x3fc94e2c` | `0x4b800000` |
| `{"E1":16777217}` | `0x3fc94de0` | `0x4b800000` |

A separate evaluator regression changes V1 to V2 and observes no calls.
The three positive results are kernel-checked theorems. Each scan carries
memory forward through the linked registration calls, per-byte stores,
JSON entry, closure construction, numeric token parser and all three
lookups. The lookup code resolves the pool slot, compares the key bytes
and returns the next slot or null. The compiled iterator decides whether
to convert and publish, advances to the next entry, and exits with the
cursor at the end of the table. Calls are recorded from registers on entry
to `Sensor::publish_state`.

The examples use a modeled allocation and a restricted JSON handoff
in `objectModel`. The handoff checks the assembled syntax, extracts the
two input key bytes and copies eight digits to the numeric buffer. It
constructs a single inline-key object with an adjacent value slot. The
linked number parser stores 16,777,217 in that slot. The conversion
reaches ROM `__floatunsisf` with this value. Supplying the round-to-nearest,
ties-to-even result gives 16,777,216. These proofs still require the ROM
conversion contract, the two-byte `strlen` contract and a modeled
publication return. General JSON parsing, object representations, numeric
types and runtime environment correspondence remain open. The
[arbitrary-bit forwarding theorem](EmonChannel.lean) is separate.

## Reproduce

With the [development inputs](README.md) and pinned tools, run from the
repository root.

```sh
lake build EmonStreamRoute
python tools/firmware_stream.py build/pairs/emonwifi/firmware.elf build/pairs/emonwifi/firmware.bin
RV2LEAN_EMON_PAIR=build/pairs/emonwifi python -m unittest discover -s tests -p 'test_firmware_stream.py'
```

The stream checker compares the generated Lean packets for eight code
windows to the original ELF and app. This includes the outer receive and
advance windows, whose byte identity alone says nothing about conformance
to `Sample`. The mutation test changes each window separately in both
images and recomputes the enclosing image checksums. The original pair
must reject the replacement and a fresh window comparison must change.
The complete [development replay](README.md) also checks the registration,
number parser, conversion and data windows used by this path.
