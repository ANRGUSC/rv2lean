# Adaptive RV32IM proof budgets

[Attempt ledger](adaptive.csv) · [Runner](adaptive.py) · [Retry policy](../../tools/budget.py) · [Prior sparse experiment](../../docs/binary-analysis.md)

## Development results

The schedule retained all 633 prior successes and recovered 78 of 167 misses,
raising coverage from 79.125% to **88.875%**. Of the 78 new summaries, 14
have no explicit refusals and 64 are restricted. Eight earlier restricted
results also lost all explicit refusals. Gains cluster in LVGL (58 of 78),
including 35 functions in the same `lv_obj_set_style_` family. The 200
evaluation functions were excluded. These are development results.

| Through stage | Attempts at stage | No refusals | Restricted | Any total | Coverage |
|---|---:|---:|---:|---:|---:|
| Standard | 800 | 326 | 0 | 326 | 40.75% |
| Explore | 474 | 462 | 111 | 573 | 71.62% |
| Sparse | 338 | 464 | 154 | 618 | 77.25% |
| Focus | 69 | 464 | 170 | 634 | 79.25% |
| Expanded | 211 | 482 | 163 | 645 | 80.62% |
| Refine | 155 | 483 | 228 | 711 | 88.88% |

| Stage | CPU s | Sum wall s | Median wall s | p95 wall s | p95 RSS MiB | Max RSS MiB |
|---|---:|---:|---:|---:|---:|---:|
| Standard | 1,311.03 | 1,303.61 | 1.176 | 5.399 | 871.05 | 1,602.57 |
| Explore | 2,119.65 | 2,327.16 | 1.861 | 22.017 | 1,081.11 | 1,539.36 |
| Sparse | 1,540.87 | 1,864.19 | 1.862 | 25.570 | 1,015.83 | 1,231.76 |
| Focus | 240.25 | 269.69 | 2.409 | 13.876 | 1,036.96 | 1,075.20 |
| Expanded | 2,693.19 | 3,356.72 | 0.963 | 64.520 | 1,480.07 | 3,256.17 |
| Refine | 637.70 | 1,236.82 | 2.245 | 10.604 | 970.25 | 1,139.53 |

| Project | Functions | Prior any | No refusals | Restricted | Any total | Coverage |
|---|---:|---:|---:|---:|---:|---:|
| cJSON | 25 | 24 | 19 | 5 | 24 | 96.00% |
| libyaml | 14 | 14 | 14 | 0 | 14 | 100.00% |
| littlefs | 12 | 10 | 3 | 8 | 11 | 91.67% |
| lua | 82 | 66 | 55 | 12 | 67 | 81.71% |
| lvgl | 240 | 151 | 78 | 131 | 209 | 87.08% |
| lz4 | 39 | 33 | 30 | 3 | 33 | 84.62% |
| mbedtls | 240 | 212 | 181 | 41 | 222 | 92.50% |
| nanopb | 26 | 17 | 4 | 15 | 19 | 73.08% |
| zstd | 122 | 106 | 99 | 13 | 112 | 91.80% |

| Prior failure | Functions | No refusals | Restricted | Recovered | Still unsolved |
|---|---:|---:|---:|---:|---:|
| no returning sparse probe | 113 | 3 | 54 | 57 | 56 |
| witness reduction failed | 26 | 7 | 5 | 12 | 14 |
| no total summary for this control flow or memory pattern | 19 | 0 | 4 | 4 | 15 |
| sparse proof exceeds 512 instructions | 8 | 4 | 0 | 4 | 4 |
| inner exits require a common continuation | 1 | 0 | 1 | 1 | 0 |

Of 89 remaining misses, 48 had no returning sparse probe at refinement,
40 failed the layout screen and one reached the deadline. The 2,047 attempts
included 825 successful proofs, 1,158 rejections, 62 errors and two timeouts.
Multiple attempts can succeed for the same function.

Across all stages, summed CPU time was 2.37 hours and summed wall time
was 2.88 hours. Per function, median and p95 cumulative wall time were
4.020 and 39.510 seconds. Median and p95 peak process RSS were 803.3
and 1,106.6 MiB. The largest observed process reached 3,256.2 MiB.

### Time versus coverage

The table replays each recorded sequence up to a cumulative wall deadline.
It credits only attempts completed by that deadline and charges partial
time for interrupted attempts. This estimates the tradeoff from one run.
A 30-second cap retains 687 of 711 successes for about 60% of summed wall time.

| Per-function cutoff | No refusals | Restricted | Any total | Sum wall s |
|---|---:|---:|---:|---:|
| 5 s | 363 | 73 | 436 | 2,864.66 |
| 10 s | 420 | 139 | 559 | 4,193.05 |
| 30 s | 459 | 228 | 687 | 6,183.83 |
| 60 s | 469 | 229 | 698 | 7,311.46 |
| 120 s | 475 | 230 | 705 | 8,124.69 |
| 300 s | 481 | 228 | 709 | 9,254.48 |
| 600 s | 483 | 228 | 711 | 9,866.93 |


## What counts

Each of the 800 development functions gets a fresh attempt. A success requires
a Lean-checked total summary under its stated precondition. A **restricted**
summary has at least one explicit refusal. **No explicit refusals** still
permits entry conditions on registers, memory and control flow. A domain can
be narrow, including early returns. None of these measures the proportion
of valid application inputs or proves the intended algorithm. Memory is
the model's flat RAM, so even an accepted pointer layout need not be an
object that an application or board could supply.

Count each function once at each prefix of the schedule, keeping the first
proof in the best available class. We do not compare the logical strength
of the actual preconditions within a class. We also do not infer a domain
inclusion theorem from a change in class. The state correspondence for
sparse certificates covers the selection. Successful returns transfer to
a dense image under the explicit loading premise. The dense passes give
whole-state correspondence on their selected contiguous image.

## Schedule

No stage consults a symbol name, project name or historical outcome to decide
what to try. Stop on a proof with no explicit refusals. On failure, retain
any verified result from earlier attempts.

| Stage | Decision and resources |
|---|---|
| Standard | Start with automatic extraction. Direct calls use the existing 768-byte contiguous window. The input-witness check uses Lean's 1,024 MB setting. Other automatic total proofs get 1,600 MB. |
| Explore | Try the 2,048-byte contiguous discovery window and up to 8,192 instructions per probe. |
| Sparse | Follow disjoint callees in one file-backed executable segment. Prefer the full graph up to 384 instructions when no PCs are refused. Otherwise select a returning trace with at most 512 distinct instructions. |
| Focus | When still unsolved and the sparse attempt did not report an absence of returning probes, try a 512-step trace on the dense graph. A short search can propose a different path. |
| Expanded | Increase the full graph threshold to 2,048 and the selection and fragment budgets to 4,096. Allow 65,536 steps per initial probe, 40 million heartbeats per generated declaration, 64 MiB Lean thread stacks and Lean's 6,144 MB setting for certificate checking. |
| Refine | On remaining misses, try additional pointer and count layouts, comparison boundary values, and bit-field repairs. Prefer shorter returning traces and check up to eight layouts for the selected graph. |

The first four attempts have individual 90-second deadlines. The two
large attempts have 600 seconds each. These are *per attempt*. The probe
bounds constrain discovery. The total theorems do not assume those bounds.
A restricted sparse proof progresses to expansion only if the larger
threshold admits its full graph with no discovery refusals. When an
earlier restricted proof exists, decline an expanded graph with explicit
refusals before spending time checking a tie.

The last stage explores up to 96 distinct combinations of arguments, fill
words and memory patches, with at most 8,192 steps each after the first ten.
If no probe returns within 128 steps, it also tries up to 64 bit-field
proposals of at most 2,048 steps. It tracks loads, masks, shifts and simple
arithmetic back to a candidate input, changes that input and restarts from
entry. Initial argument registers stay nonzero. Neither the trace nor the
proposed repairs become trusted facts.

## Why large attempts are feasible

A balanced tree lets a local instruction proof find its action without
walking the whole list. [Indexed.lean](../../RV2Lean/Indexed.lean) proves that
a successful lookup agrees with ordinary sparse dispatch. Lean checks the
flattened PCs, strict ordering and instruction plan. The tree cannot replace
the code bytes or introduce an unchecked operation.

The expanded stages first evaluate the proposed layout checks in a separate
temporary Lean file. A negative screen discards a proposal. An inconclusive
screen falls back to the ordinary proof. A positive screen only schedules
the full proof, including the kernel-checked witness and correspondence
theorems. The published module contains no evaluation shortcut.
The [regression test](../../tests/adaptive.sh) verifies a branch that fixed
probes miss, excludes a bad argument, and requires rejection of a forged
address index.

## Reproduce

After [building the locked corpus](README.md#rebuild), run from the repository root
on Linux with the pinned Lean toolchain.

```sh
lake build
python3 benchmarks/corpus/adaptive.py --jobs 5
python3 benchmarks/corpus/adaptive.py --check
```

A full run writes per-attempt JSON, Lean modules for successes and logs
under `benchmarks/corpus/build/adaptive/`, then assembles `attempts.csv`.
Use `--stage NAME` to rerun one stage after its predecessors and `--record`
to audit and assemble existing local results. Rerun downstream stages if
the preceding outcomes change. Each attempt checks the locked ELF digest.
The audit compares the emitted bytes to their addresses in the input ELF.
The lightweight CI command `--check` validates the published ledger,
manifest order, escalation rules and outcome metadata without regenerating
the 800 certificates.

## Resource measurements

- `wall_ms` is monotonic elapsed time from launching the CLI subprocess to
  reaping it, including Lake startup, producer work and Lean attempts.
  Polling granularity is 10 ms. The parent driver's independent byte audit
  and time waiting for a worker are excluded.
- `cpu_ms` is user plus system CPU time for the child and children it waited
  for. `rss_kib` is Linux `wait4` peak resident memory in KiB, the largest
  individual process in that tree. It includes shared mappings and differs
  from total simultaneous machine memory. Lean's allocation limits do
  not impose an OS-level resident-memory ceiling. On a forced timeout,
  descendants may be killed before accounting rolls up. Treat those CPU
  and RSS measurements as lower bounds.
- Sum wall and CPU across attempts for a function, and take the maximum
  RSS. The sum of attempt times measures work experienced by independent
  invocations. It is not elapsed duration of the parallel experiment.
- `instructions` counts selected instructions including unexecuted code.
  `steps` describes one probe, `blocked` counts explicit refusal sites
  and `widen` indicates a focused sparse candidate eligible for wider
  discovery. Each failure stays in the ledger. No proof follows from
  timing, simulation or a successful probe alone.
- For the winning probe of each successful exploration, `visited` counts
  distinct instruction addresses and `bytes_written` counts distinct
  byte addresses written, including stack saves. A write may later be
  undone. In refinement, `searched_inputs` and `bit_probes` count
  candidates tried by the two searches, which can overlap. Blank fields
  indicate an inapplicable metric or no successful witness.
- `proof_sha256` identifies the exact generated Lean source for each
  success. The key `(project,symbol)` joins to the ELF hash, entry point
  and size in [dev.jsonl](dev.jsonl). A digest alone cannot establish
  correctness. The full rerun regenerates and checks the modules.

### Measurement conditions

This development run used Clang 19.1.7 at `-Os` targeting RV32IM, Lean
4.35.0, Python 3.12.16 and Linux x86-64 on an AMD EPYC 9V74 host with
nine visible CPUs and 9.7 GiB RAM. We ran the standard stage with two
workers, explore and sparse with up to seven, and the remaining stages
with up to five. The host was shared. Some batches overlapped and the
file cache was warm. Use fewer workers for a limited-memory machine.

An initial pilot exposed unbounded memory use in standalone proofs. We
added the automatic 1,600 MB setting and reran **all 800** first attempts.
Downstream attempts with unchanged options and eligible inputs were
retained. The capped replay added one explore attempt (`luaS_hash`).
The pilot is excluded from all counts and resource sums. These timings
describe the measured workload and include unsuccessful attempts.
Comparisons of stages mix changes to search, proof generation and
resource limits on increasingly difficult subsets. An isolated estimate
of the effect of memory alone would require a separate controlled run.
