# Tasmota development replay

The [TS-D artifact](https://github.com/ANRGUSC/rv2lean/actions/runs/50679508275/artifacts/17398822617)
contains the unmodified `tasmota32c3` application at
[db3ae7e](https://github.com/arendst/Tasmota/tree/db3ae7e0276fdc38b7aeb241a2a8e33d8ffd6892).
The artifact archive SHA-256 is
`0a07a2e486075bec64658f088656dd07f1243ade86705e4cf5f4696428a735ac`.
The [generated Lean input](TasmotaImage.lean) pins both extracted file hashes.
The archive has limited retention. Keep a local copy for exact replay.

From the repository root, after installing the pinned toolchain and requirements:

```sh
python tools/firmware_tasmota.py /path/to/firmware.elf /path/to/firmware.bin
python -m unittest discover -s tests -p 'test_firmware_tasmota.py'
python tools/firmware_off.py /path/to/firmware.elf /path/to/firmware.bin
python tools/firmware_persist.py /path/to/firmware.elf /path/to/firmware.bin
lake build TasmotaOffWitness
lake build TasmotaMatrix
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

There are 2,402 modeled steps starting on and 2,391 starting off, including
service transitions. Each of the 22 [checkpoint proofs](TasmotaOffCheckpoints.lean)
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
For example, the model returns zero from `XdrvXsnsCall(27)` and
`XdrvCall(207)` without executing their driver tables. At `0x4200e82c`
the caller overwrites the first result. At `0x4200e83c` it branches
on the second, so reaching the direct relay path requires that the
driver decline to handle the request. The GPIO log records calls at
Arduino `digitalWrite`. The proof assumes that other services make no
GPIO writes. It cannot rule out writes inside those callbacks on a board.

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

### Scope of the storage contract

The pinned [ESP32 settings helpers](https://github.com/arendst/Tasmota/blob/db3ae7e0276fdc38b7aeb241a2a8e33d8ffd6892/tasmota/tasmota_support/support_esp32.ino#L181-L198)
try a file read before NVS. The save path calls the file helper, ignores
its Boolean result and calls NVS. With no filesystem mounted,
[the file helper](https://github.com/arendst/Tasmota/blob/db3ae7e0276fdc38b7aeb241a2a8e33d8ffd6892/tasmota/tasmota_xdrv_driver/xdrv_50_filesystem.ino#L429-L441)
returns false before opening the file. This distinction affects the
frozen claim. The example is in scope for a contract based on a successful
durable NVS commit. It would fall outside a contract that treats a
skipped file save returning false as a failed write. The release verdict
stays conditional pending that interpretation and a reachability check.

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
The replay begins at a save, including for policy 0. It does not establish
that an unchanged policy by itself triggers a save.

This result is conditional. The modeled allocation outcome, available
partitions, API durability, checksum helper, preserved memory across omitted
code, and the reset-to-boot state require independent validation. It does
not establish that this mount history occurs on an Athom device. A release
review needs to establish whether an NVS-only commit followed by a readable
older file is reachable under the frozen settings and reset contract.
Changing the contract to exclude that case would require a separate review.
