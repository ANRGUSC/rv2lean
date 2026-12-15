# RV32IM cross-project results

| Split | Baseline total | Candidate total | Change |
|---|---:|---:|---:|
| [Development](dev-results.csv) | 207/800 (25.9%) | 278/800 (34.8%) | +71 (+8.9 points) |
| [Held-out](test-results.csv) | 54/200 (27.0%) | 66/200 (33.0%) | +12 (+6.0 points) |

[Data lock](https://github.com/ANRGUSC/rv2lean/commit/b44c62b9112d35a364e4aefe65c9395b27169c43) · [Baseline](https://github.com/ANRGUSC/rv2lean/tree/e90fedc26da5c39cd0aa570467037e9d5ebced3c) · [Frozen candidate and scoring rules](https://github.com/ANRGUSC/rv2lean/tree/fd38b37c1ffff8e9d7f977e37535aaad5cb3afcf/benchmarks/corpus)

Both versions were run on the same linked entry functions. Only the candidate used `--auto`. Totals count Lean-checked summaries under generated preconditions. The new `inputs` method also proves a nonempty domain. Neither measure establishes that the generated preconditions cover all legal API inputs or that the code implements an independent functional specification. The remaining columns in each project table are candidate outcomes. The second table in each section pairs outcomes by function.

## Held-out projects

| Project | N | Total before | Total after | Guarded | State only | Rejected | Errors | Timeouts |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| freetype | 43 | 6 | 9 | 7 | 2 | 25 | 0 | 0 |
| libpng | 42 | 26 | 29 | 2 | 1 | 9 | 1 | 0 |
| libtommath | 35 | 8 | 10 | 15 | 10 | 0 | 0 | 0 |
| u8g2 | 42 | 11 | 13 | 0 | 2 | 27 | 0 | 0 |
| zlib | 38 | 3 | 5 | 13 | 6 | 14 | 0 | 0 |
| **All** | 200 | 54 | 66 | 37 | 21 | 75 | 1 | 0 |

All five projects gained total summaries. The candidate retained all 54 baseline totals and added 12. Eight previously rejected functions gained totals after the selection expanded to include direct callees. Three previously guarded functions gained totals under inferred entry conditions. The twelfth, `png_get_uint_32`, timed out on the baseline. Even setting aside this last gain, 11 of 200 entries improved to total.

Counting guarded and state-only lifts as well, the number of entries with a checked execution correspondence rose from 80 to 124. The candidate failed to check `png_gamma_significant` with exit status 137 after a baseline timeout. This case counts against both versions.

| Baseline → candidate | Total | Guarded | State only | Rejected | Error | Timeout |
|---|---:|---:|---:|---:|---:|---:|
| total | 54 | 0 | 0 | 0 | 0 | 0 |
| guarded | 3 | 13 | 0 | 0 | 0 | 0 |
| state | 0 | 0 | 10 | 0 | 0 | 0 |
| rejected | 8 | 24 | 11 | 75 | 0 | 0 |
| error | 0 | 0 | 0 | 0 | 0 | 0 |
| timeout | 1 | 0 | 0 | 0 | 1 | 0 |

The candidate’s total summaries comprise 10 `inputs`, 3 `scalar`, 53 `transform`. Rejection reasons include 52 `direct call span exceeds 384 bytes`, 23 `unsupported indirect transfer`.

## Development projects

| Project | N | Total before | Total after | Guarded | State only | Rejected | Errors | Timeouts |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| cJSON | 25 | 14 | 14 | 0 | 5 | 6 | 0 | 0 |
| libyaml | 14 | 9 | 14 | 0 | 0 | 0 | 0 | 0 |
| littlefs | 12 | 1 | 1 | 1 | 1 | 9 | 0 | 0 |
| lua | 82 | 20 | 23 | 20 | 11 | 28 | 0 | 0 |
| lvgl | 240 | 39 | 58 | 9 | 20 | 153 | 0 | 0 |
| lz4 | 39 | 12 | 21 | 10 | 0 | 7 | 0 | 1 |
| mbedtls | 240 | 56 | 75 | 20 | 23 | 121 | 0 | 1 |
| nanopb | 26 | 2 | 2 | 0 | 0 | 24 | 0 | 0 |
| zstd | 122 | 54 | 70 | 8 | 5 | 38 | 0 | 1 |
| **All** | 800 | 207 | 278 | 68 | 65 | 386 | 0 | 3 |

The candidate retained all 207 baseline totals. Of the 71 gains, 49 were previously rejected, seven were guarded and 15 followed baseline errors or timeouts.

| Baseline → candidate | Total | Guarded | State only | Rejected | Error | Timeout |
|---|---:|---:|---:|---:|---:|---:|
| total | 207 | 0 | 0 | 0 | 0 | 0 |
| guarded | 7 | 22 | 0 | 0 | 0 | 0 |
| state | 0 | 0 | 33 | 0 | 0 | 0 |
| rejected | 49 | 46 | 32 | 386 | 0 | 1 |
| error | 5 | 0 | 0 | 0 | 0 | 2 |
| timeout | 10 | 0 | 0 | 0 | 0 | 0 |

The candidate’s total summaries comprise 51 `inputs`, 3 `read-only`, 22 `scalar`, 202 `transform`. Rejection reasons include 315 `direct call span exceeds 384 bytes`, 71 `unsupported indirect transfer`.

## Reproducibility and interpretation

A second build in a separate directory reproduced the two locked manifests, including all 1,000 ELF hashes. The [byte audit](artifacts.py) matched the selected Lean image bytes to each ELF for all 884 successful lifts across both versions. This includes 127 expanded selections on development and 43 on the held-out set. Of those, 49 development cases and eight held-out cases received total summaries.

The largest remaining source of rejection in both splits was the 384-byte limit on the contiguous span needed to reach direct callees. A useful next experiment is to certify separately selected callees and compose their contracts. Raising the limit alone would also bring unrelated intervening instructions into the proof.

The primary comparison includes every function. Treat timeouts and errors cautiously, especially on development where jobs overlapped. The 90-second limit covers the entire CLI process. Results are observations on this machine and these compiler settings. The projects are disjoint, but common idioms, environments and library routines introduce dependence among samples. With five held-out projects the project-level results are more useful than a significance test assuming 200 independent draws.

See the [protocol](PROTOCOL.md) for the locked sampling procedure and [reproduction steps](README.md) for building the exact binaries. The held-out results are public. This split is now useful for regression testing, and future generalization claims should use fresh projects.
