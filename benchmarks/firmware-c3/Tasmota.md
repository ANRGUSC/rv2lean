# Tasmota development replay

The [TS-D artifact](https://github.com/ANRGUSC/rv2lean/actions/runs/50679508275/artifacts/17398822617)
contains the unmodified `tasmota32c3` application at
[db3ae7e](https://github.com/arendst/Tasmota/tree/db3ae7e0276fdc38b7aeb241a2a8e33d8ffd6892).
The artifact archive SHA-256 is
`0a07a2e486075bec64658f088656dd07f1243ade86705e4cf5f4696428a735ac`.
The [generated Lean input](TasmotaImage.lean) pins both extracted file hashes.
The artifact expires on January 4, 2027. The [firmware README](README.md#rebind-all-proof-inputs-to-the-original-firmware)
says where the same archive is kept. Keep a local copy for exact replay.

From the repository root, after installing the pinned toolchain and requirements:

```sh
python tools/firmware_tasmota.py /path/to/firmware.elf /path/to/firmware.bin
python -m unittest discover -s tests -p 'test_firmware_tasmota.py'
python tools/firmware_off.py /path/to/firmware.elf /path/to/firmware.bin
python tools/firmware_persist.py /path/to/firmware.elf /path/to/firmware.bin
lake build TasmotaOffWitness
lake build TasmotaMatrix
lake build TasmotaOpenFailure
lake build TasmotaHeapFailure
```

The original relay checker checks the paired image, sized symbols and executable sections. It
regenerates 403 instruction packets in 30 windows, compares the exact Lean
table, and checks the six read-only data excerpts in both ELF and app.
For a fresh development build, `--compare-build` compares these specific
windows, call boundaries and literals while reporting both current hashes
and whether the complete pair matches. A matching subset cannot qualify a
different build. Lean replays the checked-in table without needing the archive.
Neither step proves loading or runtime code immutability. The ELF has a
PT_TLS segment with 24 initialized bytes and 68 bytes total. The static
proof loader still rejects TLS inputs. These replays start with explicit
machine states and do not execute task startup or context switches.

## TS-OFF from the local command buffer

### Compiled dispatch and the GPIO store trace

[The composed proof](TasmotaOffComplete.lean) starts at `ExecuteCommand`
and returns to its caller. It uses the [compiled callbacks](TasmotaOffDrivers.lean)
for 41 drivers and 48 enabled sensors on event 27 (`FUNC_SET_POWER`) and
41 drivers on event 207 (`FUNC_SET_DEVICE_POWER`). It follows the compiled
[GPIO implementation](TasmotaOffGpio.lean) down to a word store.
The original checkpoint proof below remains a separate, narrower result.

For every state satisfying the entry premises, `executeCommand_off_complete`
requires the CPU store log filtered to stores overlapping the GPIO page
`[0x60004000, 0x60005000)` to grow by exactly one event. It stores the mask
`0x20` at `0x6000400c` (clear GPIO5) or, with inverted polarity, at
`0x60004008` (set GPIO5). This rules out intervening modeled CPU writes on
that page even if a later store restores the original contents. The observation
ends at MMIO. No claim about relay contacts follows.

The ten alternatives in `OffCmd` include nine source-0 inputs and one
source-1 input. Six combine `Power`, `Power1` or `Power0` with `OFF` or `0`.
The remaining source-0 inputs are `pOwEr1 oFf`, `Power1 Close` and
`Power1    OFF` with four spaces. Source 1 repeats `Power1 OFF`.
The latter starts with a command buffer, after any network processing.
The canonical local input required by [the refinement note](OTHER_APP_REFINEMENT.md)
is included. These cases cover both initial relay states, both polarities,
policy values 0, 1, 2, 3 and 5, and energy driver 0 or 2. Separate parser
lemmas do not extend the composed result to every possible spelling,
whitespace pattern or source. Lock and always-on contrasts start at
`CmndPower`. The lock case for index 0 covers an initially on relay.

**Joint feasibility.** [The entry witness](TasmotaOffEntry.lean) constructs
one board per parameter combination satisfying the command, driver, sensor,
register, stack and permission assumptions simultaneously. All 400 combinations
use a shared byte value at each address within a given board. For example,
both the command and driver read one device at `0x3fc9077d`. Contradictory
values here would make the conditional command theorem vacuous. This witness
establishes feasibility in the model.

**Entry and service assumptions.** Setup and pin lookup have separate lemmas.
Entry assumes a direct single relay, GPIO5 bus token 6, a zero word at
`settings + 0x5bc`, the specified callback state, memory permissions,
stack and buffer layout. In particular the bytes at `0x3fc8cc40`, `0x3fc8cc51`,
`0x3fc8cc56`, `0x3fc8cc5d`, `0x3fc8cc70` and `0x3fc8cc78` are assumed zero
at runtime although the image initializes them to one. Boot reachability,
task scheduling, interrupts and concurrent commands are outside this result.
The ordinary command path permits the unaligned load at `0x4038ae74`.
The four-space variant has a separate strict-alignment proof.

The 20 service PCs are disjoint from the extracted instruction windows.
That check says nothing about the fidelity of their contracts. The
`tsStepWith` model uses bounded string and memory operations, single-digit
decimal conversion and a shift helper. It assumes successful allocation
at `0x3fca1000`, an empty SettingsText result, an X placeholder for the
fallback topic, and a short inline string for EscapeJSONString. Nine calls
in `zeroServicePcs`, including logging, publishing, time, free and response
operations, return zero without memory effects. Service writes modeled
outside the CPU event log are confined to DRAM. Actual service behavior,
including freedom from GPIO side effects, remains an implementation premise.

**Reproduction.** Use the original TS-D pair from run 50679508275, which is one of the preserved
[original pairs](README.md#rebind-all-proof-inputs-to-the-original-firmware).

| File | SHA-256 |
| --- | --- |
| firmware.elf | `b347df7d4dcb3b747e5e900de74ee0518c387f52791fa2e76912a59be2115434` |
| firmware.bin | `5e092824920caef2b9f2aa335f46fb9ec6341428ef06a5caa5e0f87860826c85` |

From the repository root, set `RV2LEAN_TASMOTA_PAIR` to their directory.

```sh
python3 tools/firmware_off.py "$RV2LEAN_TASMOTA_PAIR/firmware.elf" "$RV2LEAN_TASMOTA_PAIR/firmware.bin"
python3 -m unittest discover -s tests -p test_firmware_off.py
RV2LEAN_REPLAY_JOBS=3 python3 tools/check_firmware.py
```

The extractor checks the initialized pointer chain
`0x3fc8d178 → 0x3fc8cd10 → 0x60004000` in both images. A comparison build
cannot substitute for the original pair. The frozen evidence verdict remains
path-restricted. Held-out TS-H has no certificate from this work.

### Held-out first touch

TS-H was compared once, on 2026-12-25, in [run 51691752540](https://github.com/ANRGUSC/rv2lean/actions/runs/51691752540).
The run built the pinned v15.5.0 source `4561b51` and applied `firmware_off.py`,
frozen beforehand at `62ef89b`, in its `--compare-build` mode. The checker
rejected the image because read-only data at `0x3c1e77ac` differs from TS-D.
[PR 27](https://github.com/ANRGUSC/rv2lean/pull/27) records the image hashes and
reports that the IRAM and flash code sections differ as well. The author and the
reviewer of that pull request reproduced the rejection.

No certificate transferred to TS-H, and no proof was changed in response. Only
the TS-OFF checker was run. TS-OFF and TS-PERSIST are both unresolved on TS-H.
The image is no longer untouched, so a later attempt on it is not a first touch.
The [v0.3.0 evidence](development-evidence.json) predates this run and lists
every held-out case as unattempted.

### Earlier checkpoint proof

[The command theorem](TasmotaOffWitness.lean) starts with the actual eleven
bytes of `Power1 OFF` including NUL. The index and payload fields are initially
`0xffffffff`. The two replays start with the relay on and off. Both reach
the linked command decoder, set the mailbox values, call the relay code
and return with exactly one observed GPIO operation, `digitalWrite(5, 0)`.
An [extension lemma](TasmotaOffFrame.lean) permits arbitrary additional
memory regions when the original state, mappings and defined bytes are
preserved. The proof does not require the rest of RAM to be empty.

The command buffer at `0x3fca0000` and the modeled 64-byte allocation at
`0x3fca1000` are both 16-byte aligned. The TS-D ELF reserves the low
DRAM range for `.dram0.dummy` and its static data. Its `.dram0.heap_start`
section ends at `0x3fc9c3a0`. [`dynamicLayout`](TasmotaOffCommand.lean)
checks that both buffers lie above this boundary, separate from each
other, settings and the modeled stack. Their availability at runtime is
an assumption about the allocator and caller.

There are 3,510 modeled steps starting on and 3,461 starting off, including
service transitions. Each of the 54 [checkpoint proofs](TasmotaOffCheckpoints.lean)
compares the complete machine state and logs. The kernel checks each segment
from its predecessor. To reproduce the proposals independently, run

```sh
mkdir -p build
lake build TasmotaOffSteps
lake env lean --run tools/TasmotaOffProposer.lean > build/off.lean
cmp build/off.lean benchmarks/firmware-c3/TasmotaOffCheckpoints.lean
```

[Service contracts](TasmotaOffCommand.lean) specify the replies of ROM
helpers, formatting, settings, allocation, callbacks and GPIO. Each call
preserves unmentioned memory and registers other than `a0` and `pc`.
The command table now contains 1,003 packets and nine paired literals,
including all 164 bytes of the Xdrv function-pointer table. The host checks
each slot against its named, sized Xdrv symbol. The linked
`XdrvXsnsCall(27)` executes the driver dispatch before calling the modeled
`XsnsCall(27)`. At `0x4200e82c` the caller overwrites the first result.
The second linked dispatch is `XdrvCall(207)`. The caller branches on
its result at `0x4200e83c`. Each individual driver is modeled as returning
zero at the indirect call with return address `0x4207ae9c`, restricted
to these two event numbers and the table's target set. The dispatcher
itself decides whether to stop or continue. [The callback theorem](TasmotaOffWitness.lean)
checks two complete, ordered 41-word scans in the CPU event log and
the pulse-timer store of zero for either initial relay state.

The 2 KiB stack accommodates the linked device-group prologue. The
inactive device-group and null Domoticz branches and the zero-duration
`SetPulseTimer` path execute their own linked returns. The GPIO log
records Arduino `digitalWrite` calls. The proof assumes no GPIO writes
inside individual driver bodies, the sensor dispatcher, MQTT publishing
and the other modeled services. It cannot rule out such writes on a board.

A separate `stateTokenCases` theorem starts at `GetStateNumber` after
the caller removes the separator. All eight ASCII case patterns of
`OFF` return state 0 through the linked token table and `strcasecmp`,
restore the stack and make no service calls. Only the canonical spelling
has the full command-to-GPIO proof.

After skipping the space before `OFF`, the linked `strcmp` at `0x4038ae74`
loads a word at `0x3fcc0fb1`. The normal C3 model rejects this misaligned
read. The replay assumes that the load succeeds and assembles four
readable RAM bytes in little-endian order at this instruction. Lean
checks that this is the only unaligned access in each modeled CPU event
log. The logs exclude service internals. Actual board support for the
load remains unverified.

### Relay configuration and inversion

[`relayOff`](TasmotaReplay.lean) starts at `0x420014fc` in `DecodeCommand`
after the token lookup, with command code 9, one synonym, mailbox index 1
and payload 0. Real table dispatch selects slot 7 and calls `CmndPower`.
The C3 interpreter executes the normal path through `ExecuteCommandPower`,
`SetDevicePower`, `DigitalWrite`, `PinUsed` and both `Pin` searches, including
the linked register-save and restore helpers. The two initial power states
take different device-group notification paths. Each run records precisely
one call to Arduino `digitalWrite(5, 0)`, clears the power word and returns
success with the original stack pointer. Inverting the configured bit
changes that call to `digitalWrite(5, 1)`.

The witness assumes the non-inverted Athom Relay1 role at GPIO5, one device,
POWER_ALL_SAVED, an initialized pin, no lock, blink, interlock, driver
interception, bistable mode or zero-cross delay. RAM, stack and registers
are concrete fixtures. In this shorter relay replay, the listed
callbacks leave RAM unchanged, issue no other GPIO calls and return zero.
Those assumptions cover driver, notification, pulse timer and response
operations. The GPIO boundary is the Arduino call, before hardware effects.
Other spellings, alternative RAM states, provisioning and effects of the
summarized callbacks on other channels are still open.

## TS-PERSIST and the meaning of a successful commit

[The storage proof](TasmotaPersist.lean) models 4,096 bytes with a sparse
overlay on common zero-filled RAM. `completeRecord` proves that installing
a captured record preserves every byte given equal backing data. The
compiled paths check the setting at offset `0x398`, holder `0x1209`,
record size, generation, file and NVS arguments. The model only updates
NVS after successful `nvs_commit`. A failed commit preserves its prior
record. The filesystem contract uses a complete write followed by close.
A separate [fixture test](../../tests/test_firmware_persist.py) reconstructs
the checksums and CRCs for both generations and all six policy values.

### From the policy command to the storage calls

The 651-packet table includes the entire `CmndPowerOnState` and
`SettingsSave` symbols. The replay supplies a mailbox value, runs the
command prologue through return, checks the response argument and,
for policy 4, checks the one-device power-on request. The response and
power-on helper bodies are modeled. A later invocation of `SettingsSave`
is an external scheduling premise. Its pre-save callback, lookup of
empty text field 71, ROM string copy and initial CRC have checked call
arguments and modeled replies. Both settings-location words use their
paired ELF and app initial data. The ordinary save now executes the
change comparison and rotation branches before the header stores.

The [decision check](TasmotaMatrix.lean) covers every ordered pair of the
six supported values at the linked post-CRC branch. With a generation-1
cache, an unchanged value and argument 0 jump to RTC handling, bypassing
both durable backends. Argument 1 forces the save. The two-generation
matrix uses this explicit request on unchanged values and argument 0
on changes. The independent Python test recomputes the pre-save helper
replies, including the checksum of the prior generation. The linked
weighted-sum loop and CRC computation remain summarized.

### Scope of the storage contract

The pinned [ESP32 settings helpers](https://github.com/arendst/Tasmota/blob/db3ae7e0276fdc38b7aeb241a2a8e33d8ffd6892/tasmota/tasmota_support/support_esp32.ino#L181-L198)
try a file read before NVS. The save path calls the file helper, ignores
its Boolean result and calls NVS. With no filesystem mounted,
[the file helper](https://github.com/arendst/Tasmota/blob/db3ae7e0276fdc38b7aeb241a2a8e33d8ffd6892/tasmota/tasmota_xdrv_driver/xdrv_50_filesystem.ino#L429-L441)
returns false before opening the file. This distinction affects the
frozen claim. A successful NVS commit counts as a durable write under the
[recorded decision](#verdict), so the example is in scope.

### Why a newer NVS policy can be missed in this model

Start with generation 1, policy 0 committed to both `/.settings` and
`main/Settings`. Before the second save, let a LittleFS allocation of
132 bytes fail. The registration path tries two partition labels and the
fallback filesystem. With no filesystem mounted, the compiled save code
returns from the file helper without writing and successfully commits
generation 2, policy 3 to NVS. There is no torn write. Take one controlled
reset after that commit.

| Filesystem at save | Filesystem after reset | Boot reads | Selected generation | Policy |
|---|---|---|---:|---:|
| unavailable | available | file | 1 | 0 |
| unavailable | unavailable | NVS | 2 | 3 |
| available | available | file | 2 | 3 |
| available | unavailable | NVS | 2 | 3 |

[The first two rows](TasmotaLatest.lean) share exactly the same durable
records. `filePriority` proves that once file reading succeeds, even the
presence of a newer NVS record cannot change this modeled boot. The
`latestRefuted` theorem rules out the latest-policy specification **in this
model** if it permits the first row. Stable-backend examples are controls.
The older [six-value replay](TasmotaReplay.lean) checks the policy byte only.

[The 24-case matrix](TasmotaMatrix.lean) generalizes the table to all
six values of the second policy. In this two-generation fixture the
selected policy equals the last committed policy exactly when the file
was available during the save, remains unavailable at boot, or the new
value is also 0. In the last case a correct value can conceal a stale
generation. Five of the 24 combinations return a different value. These
are logical combinations. They do not estimate device failure frequency.
An unchanged policy by itself does not establish a save trigger.

### The same outcome with the filesystem always mounted

[TasmotaOpenFailure](TasmotaOpenFailure.lean) removes the change of mount
state. LittleFS is mounted at every boot and at both saves. During the second
save, `FS::open` returns an empty `File` for `/.settings`. The linked
`TfsSaveFile` logs the failure, skips the write and close calls and returns 0.
The caller resumes at `0x42002cde` with the NVS arguments and does not test
the result. NVS set and commit then succeed. After one controlled reset the
file read succeeds and selects generation 1.

- `staleFile` covers all six second values, starting from policy 0. The boot
  policy is always the first one. `latestIff` states that it equals the last
  committed policy only when the new value repeats the old.
- `mountedRefuted` rules out the latest-policy specification for a fixed,
  mounted filesystem when a complete NVS commit counts as durable.
- `bothWritten` is the control. If the file write and the NVS commit both
  succeed, either boot source gives the new policy.

No byte of the old file is written on this path, so this is not a torn write.
The helper writes a log line for the failed open. `SettingsSave` ignores the
returned value, logs its usual completion message and has no return value.

In this theorem the failed open is an environment reply. The
[next section](#the-same-outcome-from-one-refused-allocation) derives it from one
refused allocation. Upstream Arduino
[FS code](https://github.com/espressif/arduino-esp32/blob/master/libraries/FS/src/vfs_api.cpp)
returns an empty file when an allocation or `fopen` fails, for example when
no descriptor is free. That link is the current upstream source, not the
pinned package. Its occurrence on the Athom device is not measured here.

### The same outcome from one refused allocation

[TasmotaHeapFailure](TasmotaHeapFailure.lean) replaces the modeled reply of
`FS::open` with the linked code. A table of 47 linked functions covers the path
from `TfsSaveFile` through the FS, VFS, stdio and LittleFS driver layers to the
call of `heap_caps_malloc_default`, and back. `vfs_littlefs_open` asks for 659
bytes, `strlen("/.settings") + 0x289`. The largest earlier request in the open is
136 bytes. If the allocator refuses the 659 bytes and grants every request of up
to 136, `TfsSaveFile` returns 0. `SettingsSave` ignores that and goes on to the
NVS set and commit, which succeed in this model.

- `everyOpen` and `staleFile` cover all 36 ordered pairs of policies. Boot
  always selects the first one.
- `fragmentedRefuted` rules out the latest-policy specification for every
  allocator whose largest free block stays between 136 and 658 bytes during the
  second save's file open. The first save is assumed to have written the file, and
  the allocations of the NVS code are not subject to this limit. The block
  size may change between requests. Fresh blocks and unused stack may hold any
  bytes.
- `granted` is the control. With 659 bytes the driver goes on to
  `lfs_file_opencfg`, where the proof stops.

Nothing calls the LittleFS library before the refusal. Afterwards the constructor
still calls `stat`, which makes one or two read-only lookups. The helper does not
open or write a file.

**This does not show that a device reaches such a heap.** No emulator run has
produced this refusal. The [replay below](#emulator-replay) injects its failure
later, in `lfs_file_opencfg`. An attempt with about 7 KB of heap free kept the new
policy. The allocator, `free`, `snprintf`, `strlen`,
`memset`, the FreeRTOS queue calls, mutex creation and destruction, the atomic
exchange, the two lookups and logging remain contracts, listed at `request`,
`reply` and `step`. The mounted driver objects are a fixture, set by inspection of
the linked constructors and mount code. Other tasks and interrupts are outside the
proof. The storage and boot contracts are those of the sections above.

### Verdict

**Disproved in the storage model, and replayed in an emulator with an injected
failure. Not shown on a device.** On 2026-12-23 the
maintainer decided that a save which reaches only NVS is a successful durable
write under the [frozen claim](FIRST_TOUCH.md). The claim asks for the latest
durably committed policy. It makes two exclusions. Volatile acknowledgement
alone is not a commit, and a failed or torn write path is outside the claim and
must be reported separately. An NVS commit survives reset. The claim text is
unchanged.

**Why the examples are read as inside the claim.** The save that counts is the
NVS one. Its set and commit both succeed, and flash returns every committed
record intact at the next boot. No write is torn, because no byte of the
older file is written. In the unmounted example the file is never opened. The
firmware ignores the file helper's result and carries on to the NVS commit, and
the protocol forbids narrowing an admitted domain silently.

**Where this is contested.** The file save is one of the two backends that the
save path tries. In the mounted example its open fails. A reader can call that a
failed write path, which would place the example outside the claim, to be reported
separately. The unmounted example is less exposed to this objection, since no
write was attempted on the file, but it needs a change of mount state. The
maintainer did not adopt that reading. If both examples were placed outside the claim, it
would be unresolved, not proved, and the stale policy would still have to be
reported.

### The verdict in the words of the protocol

The evidence uses the label `disproved-in-model`, which is not one of the
verdicts in [FIRST_TOUCH.md](FIRST_TOUCH.md). That list has closed, conditional
on a not-yet-discharged implementation premise, path-restricted, disproved
functional specification, and unresolved.

The label means that Lean proves the refutation from the modeled storage
replies, boot transition and omitted code. In the frozen vocabulary that is
**a conditional result**. Its premises are listed after the table below. We reserve *disproved functional specification* for an admitted
execution of the real firmware that violates the claim. The emulator replay is
not one, because it injects the failed open. This mapping is our reading of the
protocol, which does not define the terms further. It changes neither the
recorded label nor the maintainer's decision.

### What the model shows

| Saves that succeed | Result in the storage model |
|---|---|
| NVS only | Refuted. Boot can select the older file, with a fixed or changed mount state |
| File and NVS | Every checked case selects the new policy: policy 0 followed by any of six values, with either boot source |

The second row is a positive result for a narrower property. It does not
replace the frozen claim. A narrower claim would need its own review.

This is not a confirmed defect report. The mount history is a modeled reply. The
failed open follows from a refused 659-byte allocation, itself still a modeled
reply. Neither is shown to occur on an Athom device. The
[emulator replay](#emulator-replay) injects the failed open. The
available partitions, API durability, checksum helper, memory preserved
across omitted code and the reset-to-boot state also need independent
validation.

### Emulator replay

On 2026-12-23 the original TS-D image (`firmware.bin` SHA-256 `5e092824...`)
ran in Espressif QEMU 9.2.2 (`esp_develop_9.2.2_20250817`), with Relay1 on
GPIO3. The policy changed from 1 (on at power-up) to 0 (off). One
`lfs_file_opencfg` call then returned `LFS_ERR_NOMEM` during the save that
carried policy 0. Power was cut by killing the emulator.

| Run | After the power cut | NVS copy at the cut |
|---|---|---|
| Control, 3 of 3 | File, count 8, policy 0, relay off | count 8, policy 0 |
| One failed open, 3 of 3 | File, count 7, **policy 1, relay on** | count 8, policy 0 |

In the failing runs the firmware logged `TFS: Save failed`, and still reported
policy 0 until the reset. Two further attempts were discarded because the
emulated console stopped answering. In separate single runs, `Restart 1` also
restored the old policy, and a later change to another setting rewrote the file
and kept policy 0.

No natural trigger was found. With all 80 file-system blocks in use the new
policy survived, because the LittleFS port frees the old file's blocks when it
opens the file for writing. It also survived with about 7 KB of heap free.
Lower heap was not reached.

Limits: the open failure is injected. Wi-Fi start-up was skipped once and then
disabled in the settings, and the emulated watchdog was off. The bootloader
and partition table come from the official 15.6.0 factory image, and the relay
pin is not the Athom one. The replay is
[`emulation/ts_persist_qemu.py`](emulation/ts_persist_qemu.py). It is not run
in CI and is not part of the proof.

The ESP8266 branch of `SettingsLoad` compares `save_flag` across the file and
the flash copies and loads the newest valid one. The ESP32 branch does not.
