# Unreleased

Changes since v0.3.0 on the `multi-agent` branch, up to `e447549`. The v0.3.0 text below is unchanged. Still no full application guarantee is closed.

## Firmware

- **Tasmota OFF command** ([PR 27](https://github.com/ANRGUSC/rv2lean/pull/27)). The proof now runs from `ExecuteCommand` through the compiled driver and sensor callbacks to exactly one modeled GPIO register write. It covers ten command and source cases, with a joint entry state for each of 400 combinations. Service calls are modeled. Boot reachability, other spellings, scheduling and the physical relay stay open, and TS-OFF stays path-restricted.
- **First held-out comparison** ([run 51691752540](https://github.com/ANRGUSC/rv2lean/actions/runs/51691752540)). The checker, frozen at `62ef89b`, rejected the held-out Tasmota image TS-H at read-only data. No certificate transferred. The other held-out images are untouched.
- **Tasmota power-on policy in an emulator** ([PR 17](https://github.com/ANRGUSC/rv2lean/pull/17)). The original image restored the older policy in 3 of 3 runs after one injected file-open failure, and the new policy in 3 of 3 controls. No natural trigger was found, and this is not a device result.

The firmware gate now audits 6,402 theorem declarations across 113 modules and has 69 tests, 10 of which skip in CI without the original images ([log](https://github.com/ANRGUSC/rv2lean/actions/runs/51751480215)). The recorded [development report](benchmarks/firmware-c3/development-evidence.json) is still the one for v0.3.0. Its sources have since changed, so an exact replay needs the v0.3.0 tag.

## Certificates

- **Return address** ([PR 26](https://github.com/ANRGUSC/rv2lean/pull/26)). `Correct` and `Total` fix the return address at 0, so a jump through a null pointer also counts as a return. The documentation says so. The new `EveryCaller` requires a return to every aligned address outside the program. The generator does not produce it yet, and no published claim changes.
- **Input coverage** ([PR 25](https://github.com/ANRGUSC/rv2lean/pull/25)). [The audit](benchmarks/corpus/ADMISSION.md) measures how many sampled inputs a certificate admits, and `tools/workload.py` builds additional certificates from sampled runs. The higher figures count inputs admitted by either certificate. On six disclosed projects mean coverage goes from 90.8% to 97.6%. On five unseen projects it goes from 84.6% to 92.1%, which removes 48.8% of the uncovered share and [misses the pass mark of 50%](benchmarks/corpus/UNSEEN-RESULTS.md). Closed counts do not change.

## Checking

- **Independent proof checkers** ([PR 28](https://github.com/ANRGUSC/rv2lean/pull/28), [PR 30](https://github.com/ANRGUSC/rv2lean/pull/30)). A workflow rechecks the whole `RV2Lean` library with four other checkers through [lean-certify](https://github.com/ANRGUSC/lean-certify). Two of the four, Doppio and con-leche, share a design and count as one opinion. Weekly and manual runs fail unless everything is certified. On a pull request the verdict is only reported. The weekly run starts from `main`, which so far has the version of PR 28 that covers nine modules and is advisory. Generated certificates and firmware proofs are not covered.

# RV2Lean v0.3.0

## Check an inline contract against a linked binary

The installed CLI now includes `doctor --prepare`, `scan` and `verify`. The [walkthrough](docs/adoption.md) shows how to apply one unsigned maximum contract to linked C and Rust functions. CI checks both examples and requires a false equality to return `unproved`.

- `scan` lists defined function symbols. Add `--check-scalar` to attempt proofs for candidates. Stripping and inlining can remove symbols.
- `verify` accepts comparisons, conjunctions and min/max over unsigned argument registers `a0`–`a2` and constants. The developer identifies the symbol and arguments. The proof concerns the selected instructions under the RV2Lean entry convention. It does not establish source equivalence.
- The [GitHub Action](examples/contracts/action.yml) checks one contract against an ELF and exposes a JSON report. Existing positional lifter commands remain available.

## Loop and firmware proofs

The rank search can now combine two registers when an inner counter resets. A [seven-instruction regression](tests/test_firmware_ranking.py) checks the resulting proof and rejects an inadequate single-counter rank.

The [firmware evaluation](benchmarks/firmware-c3/README.md) covers three ESP32-C3 applications.

- OpenMQTTGateway preserves FIFO accounting over intervals in the modeled schedule, including splits between removal and callback completion.
- Tasmota can select stale settings in the storage model even when the filesystem stays mounted, if opening the file for writing fails and the NVS commit succeeds. Counting that commit as a durable write disproves TS-PERSIST in the model. The modeled failure has yet to be demonstrated on a device.
- ESPHome carries the counter through reception and dispatch. The linked handoff proof follows eleven instructions into the version parser. The parser and loop continuation remain open.

The [original-pair replay](https://github.com/ANRGUSC/rv2lean/actions/runs/51299284263) audited 4,766 theorem declarations across 107 modules and ran 66 tests. These counts include generated declarations and measure the replay workload. The [development report](benchmarks/firmware-c3/development-evidence.json) records three conditional results, two path-restricted results and one disproof in the storage model. **Zero of six full application guarantees are closed.** The six held-out cases remain unattempted. The report includes the original image hashes and the sources used to reproduce these results.
