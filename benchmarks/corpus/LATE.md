# Development coverage and late witness search

## Historical results

[Recompute counts](history.py) from the checked-in per-function ledgers with
`python3 benchmarks/corpus/history.py`. All rows use the same 800 development
functions. The first three experiments predate explicit refusals. A total
summary can have entry conditions even in the no-refusal column.

| Milestone | Source revision | No explicit refusals | Restricted | Total | Percent |
|---|---|---:|---:|---:|---:|
| Baseline | [5f60876](dev-results.csv), baseline column | 207 | 0 | 207 | 25.875 |
| Automatic | [5f60876](dev-results.csv), candidate column | 278 | 0 | 278 | 34.750 |
| Contracts | [bf1ebe0](contracts-results.csv) | 326 | 0 | 326 | 40.750 |
| Domain exploration | [dec6d1b](dev-domains.csv) | 434 | 147 | 581 | 72.625 |
| Dispatch | [9cdacd4](dispatch.csv) | 455 | 128 | 583 | 72.875 |
| Sparse recovery | [90c03a8](recovery.csv) | 461 | 172 | 633 | 79.125 |
| Adaptive replay | [c30bfc5](adaptive.csv) | 483 | 228 | 711 | 88.875 |
| Late memory and solver retries | [Attempt ledger](late.csv) | 483 | 233 | 716 | 89.500 |
| Stack and field retries | [Failure analysis](DIAGNOSIS.md) | 483 | 245 | 728 | 91.000 |

Dispatch and sparse recovery use the best recorded class per function so far.
Adaptive starts from its own 800-function replay. The later rows extend that
replay with new attempts on unresolved cases. These historical milestones
mix changes in proof rules, search and resource budgets. They do not isolate
the causal effect of individual features. The early ledgers lack comparable
per-attempt CPU and RSS data. The late study used no evaluation functions.

## Incremental cost

| Stage | Attempts | New totals | CPU s | Summed wall s | Peak RSS KiB |
|---|---:|---:|---:|---:|---:|
| Alternative layouts | 40 | 4 | 92.207 | 99.629 | 857496 |
| On-demand regions | 84 | 0 | 133.199 | 146.694 | 857376 |
| Symbolic arguments | 44 | 0 | 49.328 | 55.529 | 774940 |
| Joint arguments and memory | 80 | 1 | 150.059 | 162.823 | 797748 |
| All late attempts | 248 | 5 | 424.793 | 464.675 | 857496 |

We rebuilt and hash-checked the 89 unresolved ELFs. Of these, 40 layout
rejections and 48 unsuccessful probes qualified for retries. One previous
timeout remained unsolved without further work. The policy replay test checks
every decision for the previous 711 successes. None scheduled a late stage.
We did not retime those proofs, so this experiment cannot establish a
percentage bound on end-to-end overhead for solved functions.

The four layout gains are `lv_menu_set_mode_header`, `lv_keyboard_set_popovers`,
`pb_encode_varint` and `pb_encode_svarint`. Joint solving recovered
`pb_field_iter_find_extension`. All five are restricted. They have checked
inhabited entry conditions and explicit refusals outside the selected paths.
The count measures functions with at least one such summary. It says nothing
about the fraction of application inputs covered. The region and argument-only
stages had no marginal successes on this cohort. A stage attempt can end before
Z3 runs, for example when no memory read exists for joint synthesis.

## Reproduction

After the [locked build](README.md#rebuild), use the repository's Lean toolchain.
The measured run used Linux x86-64, Python 3.12, Z3 5.5.0 and five workers.
Resource accounting follows [the adaptive experiment](ADAPTIVE.md#resource-measurements).
The sums include rejections and subprocess startup. The parallel elapsed time
differs from the summed wall time. The two experiments ran separately.

```sh
python3 -m pip install z3-solver==5.5.0.0
lake build
python3 benchmarks/corpus/late.py --jobs 5
python3 benchmarks/corpus/late.py --check
python3 benchmarks/corpus/history.py
```

The runner writes `build/adaptive/late.csv` under this directory, checks the
ELF digest and audits successful sparse selections against the ELF. The
standalone check validates the committed ledger and routing without requiring
Z3. Timings and solver choices can vary. See [usage and bounds](../../docs/contracts.md#late-witness-search).
