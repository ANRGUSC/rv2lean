# RV2Lean 0.3 first-touch evaluation protocol

This is a **scope and partition freeze**, not a corpus of certified programs.
It fixes the release-critical claims and development/held-out build recipes
before backend tuning. Existing intake and unsuccessful proof attempts on the
development profiles were already observed. Do not call those blind.

## Enrolled builds

| Key | Partition | Pinned source and profile |
|---|---|---|
| GW-D | Development | OpenMQTTGateway `1b28de93a4853020e4ad39c4a25562c23218d818` (v1.9.1), PlatformIO 6.1.19, `airm2m_core_esp32c3` |
| GW-H | Held out | OpenMQTTGateway `5d18112189cda9091561a54d28bc267ba1d40e63` (v1.9.0), same builder and named profile |
| TS-D | Development | Tasmota `db3ae7e0276fdc38b7aeb241a2a8e33d8ffd6892` (v15.6.0), PlatformIO 6.1.19, `tasmota32c3` and documented Athom GPIO configuration |
| TS-H | Held out | Tasmota `4561b51993c873e712db83814cb4b669dd3dbd73` (v15.5.0), same builder, named profile and documented GPIO configuration |
| EM-D | Development | ESPHome `96ac1ea5ace2297abaa705608b70e30861b324ae` (2026.12.0), ESP-IDF 6.1.1, checked-in emonWiFi configuration, ESP-IDF compiler optimization SIZE |
| EM-H | Held out | Same fixed complete ESPHome/ESP-IDF configuration as EM-D with exactly `esp32.framework.advanced.compiler_optimization: PERF` |

The holdout changes are separate release or optimization builds, not
independent unseen project families. None may feed implementation decisions
until the first-touch snapshot is recorded. Freeze dependency resolution and
the exact commands, toolchain versions, config hashes, ELF/loadable app
identities, and evidence for the selected hardware profiles when materializing
the cases. Do not substitute working builds for unavailable originals. An
unavailable upstream build remains a failed materialization in its assigned
partition. An incidental build timestamp difference is not counted as code
diversity; report executable-section identity as well as full-file hashes.

## Frozen claims and scope

Each application contributes two claims on each build, **6 development and
6 held-out obligations**. Each chain starts with bytes from the complete
unmodified linked app. Intermediate abstract obligations may be satisfied
compositionally, but a hand-stated source model does not close a chain.

| Claim | Required behavior and explicit boundary |
|---|---|
| GW-ORDER | For nonempty, admitted telemetry JSON records in the declared ASCII/string-and-integer profile, the serial order of queue removals and corresponding dispatch attempts agrees with the order of successful pushes. Identity is assigned at push, not by `enqueueJsonObject`'s return code. Account for a specified parse/dispatch failure as removal with a failure outcome, not delivery. Assume the scheduler/mutex model stated below; do not assume a producer arrival order. |
| GW-ACCOUNT | On every prefix of allowed producer/consumer runs, admitted records equal resident plus removed records as a multiset and each removed occurrence was previously admitted. Non-admitted and discarded records remain distinguishable. Include queue-full checks, no-op branches and failed acquisition/dispatch; no promise of retry or broker delivery. Scope starts after application initialization and ends before administrative queue-clearing or shutdown, both explicit environment events. |
| TS-OFF | On the fixed Athom-profile complete image, a well-formed local OFF command for the configured relay routed through normal dispatch gives the correct inactive value at the configured GPIO abstraction boundary and no relay-output write for an unrelated channel. Specify inversion and initial policy mode; no concurrent independent commands, overrides, or hardware fault injection in this claim. A GPIO effect is not a physical contact measurement. |
| TS-PERSIST | After the application completes a successful durable write of the supported power-on policy and then takes one controlled reset, the policy selected by the firmware's documented valid-settings boot path equals the latest durably committed policy. Volatile acknowledgement alone is not a commit. Flash returns the documented committed data on that path; a failed/torn-write path is outside this claim and must be reported separately. |
| EM-CHANNEL | With supported bounded serial input (within receive and line capacity), a complete accepted UART measurement carrying one configured field (V1, P1, or E1) publishes the documented value for exactly its selected sensor, regardless of admissible chunking. Include the UART-to-line, parse/lookup, and publish calls; report the semantics of the actual numeric conversion, not decimal exactness when runtime float rounds. Excludes external broker delivery and unrelated scheduled sensor events. |
| EM-RESTART | With the version feature configured and active, after one valid previously seen nonzero MSG counter, a supported nonincreasing positive MSG observation requests version refresh and reaches its modeled UART command boundary if the scheduled command actions run. Include counter parse, request scheduling and command emission; make quiescence/serialized inputs and progress assumptions explicit rather than treating scheduling as immediate. |

A bind between a reviewed high-level claim and Lean must include actual file
and image hashes, precise entry/exit observations, explicit loader and memory
assumptions, and any required actual TLS, scheduler, mutex, peripheral and
flash contracts. Assert and prove the allowed scheduler transitions or
report them as premises; do not collapse hardware nondeterminism into a
single successful trace. Credential handling, cryptography, OTA authorization
and offensive-security behavior are out of scope.

## Verdicts and acceptance

Report each obligation as closed, conditional on a not-yet-discharged
implementation premise, path-restricted, disproved functional specification,
or unresolved (including unsupported decoder/loader, rejected build and
resource exhaustion). Record the exact reason. Closure requires a theorem
for the whole stated domain, Lean replay against the actual artifact, the
reviewed statement, and no missing implementation assumptions. Clearly
separate predeclared environment assumptions from conditional unresolved
implementation behavior. Do not silently narrow an admitted domain or omit
unavailable cases. Changed executable pairs and stronger reviewed contracts
must not pass on stale certificates.

A release qualification report requires 6/6 in each partition under the
declared scope, independent evidence of input/assumption nonvacuity, and
a clean documented rerun using shipped tooling with no application-specific
changes to RV2Lean. These are targets, not present results.
