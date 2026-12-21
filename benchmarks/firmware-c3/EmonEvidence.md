# ESPHome emonWiFi development evidence

These are **path-restricted** machine proofs for EM-D. Both frozen claims in
[FIRST_TOUCH.md](FIRST_TOUCH.md) remain open. No EM-H data was used.

## Replay

Extract [the EM-D pair](https://github.com/ANRGUSC/rv2lean/actions/runs/50679508275/artifacts/17399395350).
From the repository root, with the pinned Lean and Python dependencies installed, run

```sh
python tools/firmware_emon.py path/to/firmware.elf path/to/firmware.bin
RV2LEAN_EMON_PAIR=path/to python -m unittest discover -s tests -p test_firmware_emon.py
lake build EmonChannel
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
command even if the callback runs. Do not transfer this result to arbitrary
pause transitions, timer replacement, boot requests, increasing-counter
retries, or other prefixes and counter lengths. The
[UART implementation](https://github.com/esphome/esphome/blob/96ac1ea5ace2297abaa705608b70e30861b324ae/esphome/components/uart/uart_component_esp_idf.cpp)
marks a short write as a component failure. That failure is downstream of
the observed call boundary. A general proof needs a
line-reader invariant and full parser, scheduler, ABI and lifecycle contracts.

## Channel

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
Selection of the correct slot is a premise. UART byte consumption, chunk
boundaries, JSON parsing, lookup, unique iteration and conversion over the
full numeric domain remain open.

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
