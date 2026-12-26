# Source-to-binary plan for the two other frozen C3 applications

The corresponding linked-image experiments are documented in
[Tasmota development replay](Tasmota.md) and [ESPHome development evidence](EmonEvidence.md).
See the [evidence matrix](README.md#what-is-checked) for the remaining obligations.

These are reviewed source-level obligations for the **same** frozen development
and held-out cases in FIRST_TOUCH.md. Working on these specifications does not
validate the linked RV32 implementation or change any verdict.

## Tasmota v15.6.0 (Athom V3)

The [derived board template](https://templates.blakadder.com/athom_PG03V3-US16A-TAS.html)
maps Relay1 to GPIO5, non-inverted; that is also the documented relay pin of this
[manufacturer's variant](https://www.athom.tech/blank-1/tasmota-esp32-c3-us-plug-v3)
running the vendor's ESP32-C3 board. Treat template/configuration as an explicit
runtime input: the generic `tasmota32c3` source build is neither the vendor's
shipped binary nor evidence of a provisioned template.

- **TS-OFF:** link normal local `Power1 OFF` dispatch to
  [`CmndPower`](https://github.com/arendst/Tasmota/blob/db3ae7e0276fdc38b7aeb241a2a8e33d8ffd6892/tasmota/tasmota_support/support_command.ino#L715)
  and [`ExecuteCommandPower` / `SetDevicePower`](https://github.com/arendst/Tasmota/blob/db3ae7e0276fdc38b7aeb241a2a8e33d8ffd6892/tasmota/tasmota_support/support_tasmota.ino#L253);
  verify role/index 0 resolves to that configured GPIO in
  [`DigitalWrite`](https://github.com/arendst/Tasmota/blob/db3ae7e0276fdc38b7aeb241a2a8e33d8ffd6892/tasmota/tasmota_support/support.ino#L1566).
  Observe a level-zero write to that relay GPIO and no write to another
  relay output in ordinary direct, non-bistable operation. Explicitly
  distinguish normal `POWER_ALL_SAVED` mode from power lock, always-on,
  power-on delay, driver interception and other overrides already excluded by
  scope. Test supported initial ON and OFF states, rather than accepting a
  vacuous "remained off" claim.
- **TS-PERSIST:** trace `CmndPowerOnState` to the actual serialized settings
  field in a durable write. On ESP32, the
  [writer and reader](https://github.com/arendst/Tasmota/blob/db3ae7e0276fdc38b7aeb241a2a8e33d8ffd6892/tasmota/tasmota_support/support_esp32.ino#L181)
  differ in order: the writer attempts optional filesystem and NVS; the
  reader selects filesystem first when compiled and available, then NVS.
  A `SettingsSave` return, volatile response, or only an NVS write is
  not proof that the selected valid-settings backend supplies the intended
  saved policy. Require a successful committed record that the actual boot
  path selects. The restored policy value is not a claim about equivalent
  software-reset and power-on-reset GPIO writes.

  **Note, 2026-12-25.** This plan predates the maintainer's decision of
  2026-12-23, recorded under [Verdict](Tasmota.md#verdict), that a save which
  reaches only NVS is a successful durable write under the frozen claim. The
  two statements answer different questions. The plan says what a proof of the
  claim must show, namely that boot selects the record that was saved. An
  NVS-only write does not show that. The decision says which saves the claim
  is about. An NVS-only save is one of them. The storage model contains such a
  save followed by a boot that selects the older file, so the proof this plan
  asks for cannot be completed there and the claim is refuted in that model.

## ESPHome 2026.12.0 (emon energy adapter)

The pinned [code generator](https://github.com/esphome/esphome/blob/96ac1ea5ace2297abaa705608b70e30861b324ae/esphome/components/emontx/__init__.py#L117)
defaults the frozen configuration to auto mode and defines
`USE_EMONTX_VERSION`, independent of an optional text sensor. Recheck that
the ELF includes the matching path, not just that the YAML can generate it.

- **EM-CHANNEL:** identify UART loop, complete-line assembly, JSON key
  lookup, actual float conversion, and the precise publish boundaries for
  V1/P1/E1 in the linked binary. The configured sensor identity should be
  observed, not inferred from a nonempty publication. External delivery
  and arbitrary floating-point precision are not claimed.
- **EM-RESTART:** in the
  [pinned implementation](https://github.com/esphome/esphome/blob/96ac1ea5ace2297abaa705608b70e30861b324ae/esphome/components/emontx/emontx.cpp#L173),
  the leading MSG field can use supported exact JSON or text prefixes. The
  decimal loop consumes at most nine digits; whitespace or unrelated
  serial text does not automatically count. The restart branch for a
  nonincreasing positive observation after a prior nonzero observation
  emits a framing newline, arms the 250 ms version timer, and emits
  `v\n` only when that scheduled action runs with UART unpaused. Initial
  boot requests and increasing-counter retries do not establish the
  restart-specific claim. The kernel-checked `EmonRestartLedger.lean`
  bounds the digit-based value below 2^32 and separates requesting from
  the eventual UART action in its explicit abstract model. It does not
  provide timer fairness or compiled-to-model correspondence.

All of the above still require the aligned ELF/BIN, address- or symbol-based
observations recovered from that build, and a defensible I/O contract. No
held-out binary was consulted or substituted in writing this plan. Since then
TS-H has had one [first-touch comparison](Tasmota.md#held-out-first-touch), on
2026-12-25, which was rejected. Nothing here was changed in response to it.
