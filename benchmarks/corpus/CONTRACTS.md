# Deterministic contracts on the 800 development functions

[Function results](contracts-results.csv) · [Nonzero memory probes](contracts-nonzero.csv) · [Implementation](https://github.com/ANRGUSC/rv2lean/tree/049ff6c3b5b9b600b0468ffff35b26cb5f2e0271) · [First experiment](RESULTS.md)

The automatic pass produced **326/800 total summaries (40.8%)**, up from 278/800. Including guarded and state-only proofs, checked execution correspondence rose from 411 to 442 functions. This comparison measures development progress. The 200 previously published cases were left out. A generalization claim needs fresh projects.

## Scope of the proofs

| Automatic method | Previous | Contracts |
|---|---:|---:|
| `scalar` | 22 | 22 |
| `read-only` | 3 | 3 |
| `transform` | 202 | 202 |
| `inputs` | 51 | 68 |
| `fields` | 0 | 31 |

The most comparable count excludes the new `fields` method. It is **295/800**, a change of +17 from the previous 278. The other 31 proofs add explicit input memory conditions. A total summary proves termination and agreement with the generated transformer under its own entry conditions. Those conditions can differ between versions, even on the same function. A count of retained summaries does not establish that every previously accepted input still works.

Both the `inputs` and `fields` methods have a checked witness. `inputs` uses the same ABI register assignment as the first experiment and leaves RAM contents arbitrary. `fields` uses that assignment and zero-filled RAM to exhibit one possible input. Its theorem quantifies over all inputs satisfying the generated condition. This may cover only an early return.

### A second memory pattern

The [supplementary probe](Nonzero.lean.in) keeps those registers and fills RAM with the little-endian word 16 repeated throughout 1 MiB. It proves every exposed word is in bounds and nonzero, then checks whether the generated condition holds. Of 31 field summaries, **15 accepted** that pattern and **15 excluded** it. The remaining probe for `lv_dropdown_get_selected_str` failed during checking. A separate single-threaded replay of the identical proof excluded the pattern. The published CSV retains the first outcome. The probe has no effect on the primary score. This is a sensitivity check on one additional input per function. The pattern can be invalid under a library's API.

### A stronger application proof

The [LVGL length theorem](ListLength.lean.in) is hand-written and separate from these scores. The previous lift of `_lv_ll_get_len` had only a state theorem. The automatic pass now recovers a structured loop and can certify an empty list. A concrete three-node example provably falls outside that automatic condition.

The application proof uses the generated loop and register effects to show that the same compiled function returns the exact length of any finite chain described by `Header` and `Chain`. The initial link is zero, the header pointer is nonzero, header and next fields are readable without wrap, and the length fits in 32 bits. The proof preserves all RAM and ABI-preserved registers. Payloads and previous pointers are unconstrained. The invariant states that the running count plus the remaining length equals the specified result.

## Paired results

The left total column comes from the frozen candidate in [dev-results.csv](dev-results.csv). The later columns give outcomes of the contract pass. Every case remains in the denominator.

| Project | N | Total before | Total after | Guarded | State only | Rejected | Errors | Timeouts |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| cJSON | 25 | 14 | 17 | 2 | 5 | 1 | 0 | 0 |
| libyaml | 14 | 14 | 14 | 0 | 0 | 0 | 0 | 0 |
| littlefs | 12 | 1 | 1 | 1 | 1 | 9 | 0 | 0 |
| lua | 82 | 23 | 29 | 22 | 6 | 25 | 0 | 0 |
| lvgl | 240 | 58 | 68 | 5 | 16 | 151 | 0 | 0 |
| lz4 | 39 | 21 | 21 | 10 | 0 | 7 | 1 | 0 |
| mbedtls | 240 | 75 | 97 | 31 | 5 | 107 | 0 | 0 |
| nanopb | 26 | 2 | 2 | 3 | 0 | 21 | 0 | 0 |
| zstd | 122 | 70 | 77 | 5 | 4 | 35 | 0 | 1 |
| **All** | 800 | 278 | 326 | 79 | 37 | 356 | 1 | 1 |

All 278 previous total summaries were retained. Of the 48 gains, 23 had been guarded, 13 had only a state proof and 12 had been rejected. The two unsuccessful checks were `LZ4_compressBound` (exit status 137) and `ZSTD_sequenceBound` (90-second timeout). Both had previously timed out.

| Baseline → candidate | Total | Guarded | State only | Rejected | Error | Timeout |
|---|---:|---:|---:|---:|---:|---:|
| total | 278 | 0 | 0 | 0 | 0 | 0 |
| guarded | 23 | 45 | 0 | 0 | 0 | 0 |
| state | 13 | 21 | 31 | 0 | 0 | 0 |
| rejected | 12 | 12 | 6 | 356 | 0 | 0 |
| error | 0 | 0 | 0 | 0 | 0 | 0 |
| timeout | 0 | 1 | 0 | 0 | 1 | 1 |

The images of all 442 successful lifts matched their linked ELF bytes, including 158 expanded ranges. Of these lifts, 123 contained reusable helper contracts and 136 reported loop ranks. In 20 of the lifts, at least one helper proof was instantiated more than once. There were 30 successful selections wider than 384 bytes, including 12 totals. These groups overlap. The experiment changes several rules together and does not isolate their effects.

The main rejection reasons were the 768-byte expansion limit (250) and unresolved indirect transfers (106). No successful lift used an inferred indirect target. The [checked callback examples](../../tests/contracts.sh) exercise both address inference and explicit targets. No manual targets or layouts were supplied for the corpus.

## Reproduce

Follow the [build instructions](README.md#rebuild) on Debian 13. To reproduce only the list proof from pinned LVGL sources use `benchmarks/corpus/list-length.sh --rebuild` from the repository root. The script checks the complete ELF hash before lifting. Without `--rebuild` it uses the existing corpus image.

Run the following in a scratch checkout. The record command replaces the development contract CSV after comparing the Lean images with the ELFs.

```sh
d=benchmarks/corpus
python3 "$d/run.py" dev contracts --auto --jobs 3
python3 "$d/contracts.py" --record
python3 "$d/nonzero.py"
diff -u "$d/contracts-nonzero.csv" "$d/build/nonzero/probes.csv"
"$d/list-length.sh"
```

Run `python3 benchmarks/corpus/contracts.py` without arguments to validate the checked-in rows against the development manifest and reproduce the transition tables without any local ELFs.

The CLI budget was 90 seconds per case. Supplementary probes had a separate 60-second budget. The machine also ran other Lean builds and development checks during this run. Earlier development scores used four workers. Memory limits, timeouts and scheduler contention make these results unsuitable for speed comparisons.
