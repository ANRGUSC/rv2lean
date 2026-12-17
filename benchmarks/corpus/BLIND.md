# Six-project prospective evaluation

At the [pre-outcome freeze](https://github.com/ANRGUSC/rv2lean/commit/2c8c8cabfdcb7c4bb3dba3be4cbb75e6d8ae7e84), RV2Lean automatically extracted **186/200 closed summaries (93%)**. A separate pass produced 11 conditional callback theorems. The remaining three functions were unresolved. All 200 count in the denominator. Later work on these projects is post-disclosure research.

The [protocol](BLIND-PROTOCOL.md) fixes the [manifest](blind.jsonl), [six source revisions](blind-projects.json), compiler, selection and retry schedule. This is a project-disjoint sample of small, globally visible RV32IM C functions. Entry names, object bodies, linked entry bytes and ELF hashes were deduplicated against the earlier 1,200 and within this cohort. Shared callees or idioms can recur. Almost half the cases are from WebP. The figures estimate neither arbitrary firmware coverage nor the fraction of inputs admitted.

| Pass | Attempted | New closed | Cumulative closed | Of these, restricted | Additional conditional |
|---|---:|---:|---:|---:|---:|
| [15 s](blind-15.csv) | 200 | 159 | 159 (79.5%) | 24 | 0 |
| [90 s](blind-90.csv) | 41 | 26 | 185 (92.5%) | 33 | 0 |
| [600 s](blind-600.csv) | 15 | 1 | 186 (93%) | 34 | 0 |
| [Callbacks](blind-callbacks.csv) | 14 | 0 | 186 (93%) | 34 | 11 |

Each retry starts over on earlier misses. The last recovery was WebP’s VP8LHistogramCreate. No last-arm deadline occurred. More time alone would leave the same search failures. The callback pass attempts contiguous then sparse selection with 30 s per attempt, stopping on success. Its results require external contracts and do not contribute to the primary score. They have no separate provider or input-inhabitation claim in this experiment.

| Project | Cases | Closed without explicit refusals | Closed restricted | Conditional only | Unresolved |
|---|---:|---:|---:|---:|---:|
| WebP | 98 | 74 | 22 | 2 | 0 |
| Ogg | 34 | 33 | 1 | 0 | 0 |
| Brotli | 32 | 18 | 6 | 8 | 0 |
| libfixmath | 21 | 13 | 5 | 0 | 3 |
| TOML | 11 | 11 | 0 | 0 | 0 |
| protobuf-c | 4 | 3 | 0 | 1 | 0 |
| Total | 200 | 152 | 34 | 11 | 3 |

All closed results use the witnessed mode. Lean checks a concrete domain inhabitant, execution to return, the result, RAM, event log and frame under the generated predicate. Selected instruction bytes and entry addresses are independently compared with the manifest ELF. Even a proof without explicit refusals can require valid pointers, accepted control flow and other entry conditions. The failed libfixmath functions were fix16_sqrt (no accepted loop layout), fix16_sub and fix16_ssub (checker or generator errors). These are extraction outcomes, with no conclusion about defects in the libraries.

## Resource record

| Pool | Jobs | Wall s | Child CPU s | Peak GiB | GiB s | Winning Lean source bytes |
|---|---:|---:|---:|---:|---:|---:|
| [15 s](blind-15-pool.json) | 4 | 274.23 | 771.36 | 4.125 | 691.41 | 3,683,124 |
| [90 s](blind-90-pool.json) | 4 | 289.42 | 897.07 | 4.811 | 943.69 | 2,941,616 |
| [600 s](blind-600-pool.json) | 2 | 182.86 | 321.66 | 3.629 | 368.28 | 69,865 |
| [Callbacks](blind-callbacks-pool.json) | 2 | 32.05 | 44.36 | 1.848 | 32.97 | 279,766 |

Wall time excludes the source build and Lean preparation, recorded separately for each closed arm. Process-tree RSS is sampled every 100 ms. Sums can double count shared mappings and miss transient peaks. Child CPU uses wait4 and can undercount killed descendants. Worker preparation and audit add overhead outside individual attempt limits. Other experiments shared the host. Cross-campaign wall times should be treated as descriptive. The per-attempt CSVs include diagnostic and timing columns. A repeated case_ms is one entire function time. Sum it once per function per arm.

Reproduce at the frozen revision using the protocol. Run `python benchmarks/corpus/blind_report.py` in the results checkout to verify the cohort, arm membership, winner classification and accounting without rerunning Lean. The raw results and the original score stay separate from later recovery studies.
