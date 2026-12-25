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
