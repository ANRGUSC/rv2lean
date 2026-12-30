# Unreleased

Changes since v0.3.0 on the `multi-agent` branch, up to the evaluation freeze in `evaluation/nfm2027`. The v0.3.0 text below is unchanged. Still no full application guarantee is closed.

## Firmware

- **Tasmota OFF command** ([PR 27](https://github.com/ANRGUSC/rv2lean/pull/27)). The proof now runs from `ExecuteCommand` through the compiled driver and sensor callbacks to exactly one modeled GPIO register write. It covers ten command and source cases, with a joint entry state for each of 400 combinations. Service calls are modeled. Boot reachability, other spellings, scheduling and the physical relay stay open, and TS-OFF stays path-restricted.
- **First held-out comparison** ([run 51691752540](https://github.com/ANRGUSC/rv2lean/actions/runs/51691752540)). The checker, frozen at `62ef89b`, rejected the held-out Tasmota image TS-H at read-only data. No certificate transferred. The other held-out images are untouched.
- **Tasmota power-on policy in an emulator** ([PR 17](https://github.com/ANRGUSC/rv2lean/pull/17)). The original image restored the older policy in 3 of 3 runs after one injected file-open failure, and the new policy in 3 of 3 controls. No natural trigger was found, and this is not a device result.

- **Tasmota storage model** ([PR 35](https://github.com/ANRGUSC/rv2lean/pull/35)). The stale policy now follows from one refused 659-byte allocation during the second save. The refusal is assumed. No device or emulator run has produced it, so TS-PERSIST is still disproved in the model only.
- **emonTx counter** ([PR 35](https://github.com/ANRGUSC/rv2lean/pull/35)). The counter is now carried from one call of `loop()` to the next. The premise that nothing else changes the state between calls stays open.
- **Replay of the original images** ([PR 31](https://github.com/ANRGUSC/rv2lean/pull/31)). The replay reads the images from a kept archive instead of artifacts that expire on January 4, 2027. The recorded [development report](benchmarks/firmware-c3/development-evidence.json) is still the one for v0.3.0. The [NFM evaluation](evaluation/nfm2027/REPRODUCE.md) has the current one.

## Certificates

- **Return address** ([PR 26](https://github.com/ANRGUSC/rv2lean/pull/26)). `Correct` and `Total` fix the return address at 0, so a jump through a null pointer also counts as a return. The documentation says so. The new `EveryCaller` requires a return to every aligned address outside the program. `--every-caller` makes the generator prove it ([PR 38](https://github.com/ANRGUSC/rv2lean/pull/38)). All 18 bundled functions have the theorem, two of them proved by hand. So do [191 of 193 adaptive certificates](benchmarks/corpus/CALLERS.md) of the first 200 development functions, 126 of them with an extra premise about the saved return address. No published count changes.
- **Input coverage** ([PR 25](https://github.com/ANRGUSC/rv2lean/pull/25)). [The audit](benchmarks/corpus/ADMISSION.md) measures how many sampled inputs a certificate admits, and `tools/workload.py` builds additional certificates from sampled runs. The higher figures count inputs admitted by either certificate. On six disclosed projects mean coverage goes from 90.8% to 97.6%. On five unseen projects it goes from 84.6% to 92.1%, which removes 48.8% of the uncovered share and [misses the pass mark of 50%](benchmarks/corpus/UNSEEN-RESULTS.md). Closed counts do not change.
- **Joined certificates** ([PR 36](https://github.com/ANRGUSC/rv2lean/pull/36)). `--wide` joins the proofs of several paths into one certificate. On three sets seen before, [mean coverage goes above 99%](benchmarks/corpus/WIDER.md). [A frozen test on ten new projects](benchmarks/corpus/R2-RESULTS.md) closed 262 of 300 functions, against 246 before, and **missed two of its five marks**. Two more marks stay undecided, because 63 functions could not be measured.

## Contracts

- **Prove a written contract.** [`prove-contract`](docs/prove-contract.md) takes a precondition and a postcondition in Lean and looks for a proof about the linked RV32IMC bytes. It proves 27 of 50 shared development contracts in full. The rules were tuned on those functions, so this does not predict new ones.
- **Indirect calls** ([PR 39](https://github.com/ANRGUSC/rv2lean/pull/39)). `--reached` imports the code that an entry can reach, calls through registers included. All 50 development functions import and agree with Unicorn on 200 samples each. Before, 29 did.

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
