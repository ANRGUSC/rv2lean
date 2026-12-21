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
lake build TasmotaReplay
lake env leanchecker --verbose TasmotaImage TasmotaReplay
```

The host checks the paired image, sized symbols and executable sections. It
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

## TS-OFF is path-restricted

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
are concrete fixtures. The listed callback targets have explicit model
returns that leave RAM unchanged, issue no other GPIO calls and return zero.
Those assumptions cover driver, notification, pulse timer and response
operations. The GPIO boundary is the Arduino call, before hardware effects.
Still open are input-to-mailbox parsing, the full admitted state space,
provisioning, callback behavior and absence of interfering operations.

## TS-PERSIST has conditional coverage

[`roundTrip`](TasmotaReplay.lean) checks all six policy bytes and both
backend choices. The compiled setter stores the byte at offset `0x398`.
The save slice passes the 4096-byte buffer first to the filesystem at
`/.settings` and then to NVS at `main/Settings`. A fresh boot fixture takes
the filesystem-success or NVS-fallback path, checks the holder `0x1209` and
selects source 2 or 1 respectively. A later setup slice reads the observed
policy byte at `0x42006790`.

Only the observed byte is carried between these slices. Valid durable
storage, reset, preservation of the buffer between slices and successful
read responses are modeled. No actual flash write, complete CRC validation
or complete reset execution is proved. In a negative control, a readable
file with policy 0 wins over an NVS value of 3. An NVS update alone cannot
justify the latest-policy claim when the file is stale. Failed or torn writes
remain outside the coherent-commit model. Both [frozen claims](FIRST_TOUCH.md)
remain open. No held-out input was used.
