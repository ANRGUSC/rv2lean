# RV2Lean 0.3 firmware evaluation

**In progress: not a release or certification statement.** This directory tracks
the evidence needed to evaluate functional properties of complete third-party
ESP32-C3 firmware images. The original function benchmark is not modified.

[candidates.json](candidates.json) pins three upstream source candidates with
separate hardware/release evidence and draft application-level guarantees.
Source pinning is not build pinning; no release evaluation is frozen yet. The
data logger category remains open: the April Brother UART SD logger is a real
C3 product but no corresponding open firmware source was established; the
ESP32 Gyroflow-compatible project has source but no independently documented
commercial/deployed configuration was established. Neither counts toward
release evidence. Tasmota provides a distinct reset/persistence workload.

## Evidence to freeze before proof tuning

For each application retain its original linked ELF and matching app-only BIN,
complete configuration (never credentials), source and transitive dependency
revisions, compiler identity and optimization, exact build commands, target,
artifact digests and evidence linking the configuration to a real workflow.
The public record may identify upstream GPL/CC files without copying them here;
generated artifacts must respect upstream redistribution terms.

Predeclare finite build and claim matrices, including at least one unseen
configuration per application evaluated only after tool freeze. Record initial
results before any tuning. Keep failures in the denominator and version
subsequent evaluations. Freeze each functional statement, environment contract
(ROM, interrupt nesting and scheduler, flash atomicity, external link semantics),
and proof acceptance conditions with reviewer signoff. Allow no exclusion of
reachable behavior after looking at a failure without withdrawing the original
claim and starting a separately labeled evaluation.

## Pair preflight

After building the original firmware without source edits, run:

```sh
python -m pip install -r requirements.txt
python tools/firmware_preflight.py path/to/app.elf path/to/app.bin > build/preflight.json
```

This inventories exact ELF/app identity, ESP32-C3 chip and image integrity, and
file-mapped executable spans. It fails closed on mismatch and explicitly does
not issue an application proof. It also does not authenticate builder identity,
prove the bootloader mapping, model hardware or certify unexamined sections.
The current low-level `--esp32-c3 --idf-app` selector can be used for scoped
lifts following the separate [firmware guide](../../docs/firmware.md).

## Qualification, not just installation

A clean run by us, using published instructions and stock RV2Lean, must close
every frozen release-critical claim on each designated supported build,
including unseen cases, with proof replay bound to the exact executable and
reviewed specification. A changed executable or stronger statement must not
pass on old evidence. A reported path restriction, state-only certificate,
open obligation, unreviewed property, or a finite simulator trace is not a
closed guarantee. Record those outcomes distinctly. External adoption is
useful follow-up, not an acceptance dependency.

The candidate intake workflow runs the unmodified upstream OpenMQTTGateway
C3 build through PlatformIO 6.1.19 and records the resulting package inventory.
It is a development intake job, not a frozen transitive dependency lock or
held-out evaluation. Source/binary publication and proof replay are separate
from collecting the job's build logs and intake JSON.

## First measured third-party build

[Gateway CI 50643764532](https://github.com/ANRGUSC/rv2lean/actions/runs/50643764532)
compiled the unmodified OpenMQTTGateway v1.9.1 airm2m_core_esp32c3 profile.
Its [intake evidence](https://github.com/ANRGUSC/rv2lean/actions/runs/50643764532/artifacts/17372782811)
matched 1,489,452 executable bytes in two ELF sections to the app BIN.
It records package versions, not a frozen lock for every transitive dependency.
The reported proof status is **not attempted**, not a functional claim.
A later probe records first-pass RV2Lean state-only tool results separately;
even checked state correspondence does not close any application guarantee.

## TLS runtime boundary

The actual emonWiFi build has a PT_TLS segment. The existing static
firmware selector rejects it before instruction decoding. The inspection gate
may identify the pair, but the proof loader still refuses it. The small Lean
TLS allocation model follows the layout described in the pinned
[ESP-IDF 6.1.1 RISC-V port](https://github.com/espressif/esp-idf/blob/v6.1.1/components/freertos/FreeRTOS-Kernel/portable/riscv/port.c#L2437-L2506):
rounded reservation, 16-byte alignment, initialized bytes, zero fill, and
the per-task thread pointer. It does not establish the linked initializer
bytes, compiled runtime behavior, context-switch correctness, or an
application guarantee. Those remain open proof obligations.
