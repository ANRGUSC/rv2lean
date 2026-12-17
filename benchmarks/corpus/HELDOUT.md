# Replay of the original 200-function held-out set

Extraction implementation: [7a768c7](https://github.com/ANRGUSC/rv2lean/commit/7a768c70f75a0354bc3080c6c80416d527bc37f6). The original [manifest](test.jsonl) and [protocol](PROTOCOL.md) are unchanged. All 200 full ELF hashes reproduced exactly from the five pinned projects using the original toolchain. No per-case hints, layouts, provider implementations, target addresses (other than the locked entry), prior success tokens or case-specific extractor changes were used. No case was removed. The original holdout was disclosed in [the earlier experiment](RESULTS.md), so this is a regression evaluation on the original out-of-development projects, not a fresh blinded test.

## Automatic extraction

The original primary outcome is a kernel-checked total summary under the generated entry conditions. A closed summary does not require an assumed external callback contract. A restricted summary has explicit path refusals. Even a summary without refusals can have entry conditions. The ordinary totals are checked for nonvacuity in a separate audit below. A conditional callback theorem is not a closed proof of the original machine. It requires a compatible verified callback implementation. It is not counted as closed, and no synthetic provider was added.

Each attempt reruns Lean checking and independently checks selected instruction bytes against the original ELF, requiring the original entry and source SHA-256. The adaptive audit checks certificate classification and refuses generated modules containing unchecked placeholders or new axioms. The solver is a proposal mechanism only. The 90- and 600-second arms are cumulative recovery experiments, not full independent 200-function runs. They run only the misses of preceding arms. The final score is a union of this pre-existing automatic strategy's successes. The historical 90-second CLI score used a different schedule and worker count.

| Campaign | Cases attempted | New closed totals | Cumulative closed | Explicit refusals among cumulative totals |
|---|---:|---:|---:|---:|
| Original baseline | 200 | 54 | 54 (27%) | Not measured |
| Original candidate | 200 | 66 | 66 (33%) | Not measured |
| 15-second adaptive | 200 | 134 | 134 (67%) | 39 |
| 90-second recovery | 66 | 59 | 193 (96.5%) | 75 |
| 600-second recovery | 7 | 2 | 195 (97.5%) | 76 |

Five of the seven misses after the 90-second run received separately checked conditional callback theorems in the fixed two-mode callback pass. The final two closed recoveries, `FT_MulFix` and `u8g2_DrawGlyph`, took 91.843 and 242.301 seconds respectively; the latter uses a restricted descriptor certificate. The five remaining conditional-only cases completed the longer search without a deadline. Simply raising the current budget again is unlikely to help those same deterministic attempts.

| Project | N | Original candidate | Closed without explicit refusals | Closed restricted | Conditional only | No summary |
|---|---:|---:|---:|---:|---:|---:|
| FreeType | 43 | 9 | 20 | 21 | 2 | 0 |
| libpng | 42 | 29 | 33 | 9 | 0 | 0 |
| LibTomMath | 35 | 10 | 27 | 8 | 0 | 0 |
| U8g2 | 42 | 13 | 17 | 22 | 3 | 0 |
| zlib | 38 | 5 | 22 | 16 | 0 | 0 |
| **All** | **200** | **66** | **119** | **76** | **5** | **0** |

This is 195 original-protocol total summaries with nonvacuity evidence (after the separate audit) and 5 conditional summaries (100% combined); it is not a claim of 100% unconditional input coverage, or a proof of each library's intended functional specification. All 66 earlier candidate totals were recovered. The cumulative closed count is 129 higher (+64.5 percentage points). The results do not establish that the five ELF files cannot ever have closed proofs; only that the frozen automatic strategies did not produce them. Their unresolved indirect calls or layout/graph constraints require more than a wall-time extension.

## Nonvacuity audit (separate from coverage timing)

Of the 195 initial closed winners, 141 emit a `domain_inhabited` theorem and one scalar proof quantifies over arbitrary inputs directly. The other 53 ordinary `transform` winners quantify over the generated all-path entry conditions but do not automatically exhibit an inhabitant. These must not be assumed nonvacuous solely because their totality theorem checks.

A uniform audit appended a Lean theorem using the shared 1 MiB, nonzero ABI register layout from `tools/inputs.py` and the existing `rv_domain_bounds` tactic. It succeeded for 38 of the 53. For the other 15, the tactic left unsolved bounds (often on arbitrary loaded values). An unresolved audit does not prove the domain empty. In a separate uniform pass all 15 received new kernel-checked descriptor certificates with explicit `domain_inhabited` using the existing exploration mode, independently checked against their ELF. No case-specific input, additional trusted assumption or changed specification was introduced. These replacement certificates have no explicit path refusals, but can require a memory layout; they do not establish equality of accepted input domains with the original transforms.

Consequently **all 195 closed cases have nonvacuity evidence**, still 119 without explicit refusals and 76 restricted. The five conditional-only proof contracts are not counted as closed or assumed inhabited on their original ELFs. The [audit ledger](heldout-inhabitation.csv) records the 53 uniform checks (143.828 summed wall seconds, 140.875 child CPU seconds, 859,676 KiB peak child RSS). The [witness recovery ledger](heldout-witness-retry.csv) records the 15 additional checks (72.681 pool seconds, 142.682 summed attempt seconds, 89.884 child CPU seconds, 840,636 KiB peak child RSS, 1.791 GiB peak pool RSS, 43.205 GiB·s). Their [pool record](heldout-witness-retry-pool.json) and the 286,516 bytes of replacement proof source are separate from the initial extraction measurements.

## Timing and memory

All new arms ran on the shared host, two Python workers, two Lean threads, no per-case history, warmed library build. Significant shared-machine interference occurred during the first part of the 15-second pass: 63 of 66 misses were deadlines, which subsequently fell to 2 of 7 misses at 90 seconds, and zero at 600. Both additional CPU opportunity and time-budget changes contributed. The experiments do not isolate these effects. CPU reported by POSIX wait4 can undercount descendants that are killed before being reaped; sampled CPU provides supplementary data in the ledgers. Sampled RSS is summed over process trees, can double-count shared pages and can miss peaks between samples. Pool GiB-seconds are integrated sampled RSS. Source size is generated Lean source, not compiled proof-term or .olean size.

| Campaign | Pool wall s | Sum case wall s | Child CPU s | Peak child GiB | Peak pool GiB | Pool GiB·s | Winning source bytes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 15 s | 891.228 | 1,684.096 | 864.571 | 1.001 | 1.874 | 815.831 | 3,296,790 |
| 90 s recovery | 667.329 | 1,242.583 | 1,132.987 | 1.565 | 2.417 | 793.973 | 5,251,754 |
| 600 s recovery | 245.953 | 386.940 | 290.761 | 0.790 | 1.499 | 69.296 | 49,235 |
| Conditional | 23.902 | — | 44.686 | — | 1.836 | 29.885 | — |

The extraction arms took 1,804.510 seconds pool wall time (30.08 minutes), plus 3.421 seconds for shared environment preparation. Their total measured child CPU was 2,288.319 seconds, with 8,597,779 bytes of winning Lean source. Callback checking adds 23.902 pool seconds and 44.686 child CPU seconds. Building the ELF corpus and the separate domain audit are excluded. There is no matched historical runtime/RSS for the old test set, and no speedup is inferred from this experiment.

Raw stage ledgers: [15](heldout-15.csv), [90](heldout-90.csv), [600](heldout-600.csv), [callbacks](heldout-callbacks.csv). Pool records: [15](heldout-15-pool.json), [90](heldout-90-pool.json), [600](heldout-600-pool.json), [callbacks](heldout-callbacks-pool.json).

## Reproduction

Use the frozen implementation and its built Lean environment. The evaluation scripts can be brought into that checkout without modifying the extraction implementation. Set the environment and dependencies following [README](README.md).

```sh
d=benchmarks/corpus
python "$d/heldout.py" --rebuild
python "$d/heldout.py" --seconds 15 --jobs 2
python "$d/heldout.py" --seconds 90 --jobs 2 --label heldout-90 --retry-from "$d/heldout-15.csv"
python "$d/heldout_callbacks.py" --seconds 15 --jobs 2 "$d/heldout-15.csv" "$d/heldout-90.csv"
python "$d/heldout.py" --seconds 600 --jobs 2 --label heldout-600 --retry-from "$d/heldout-15.csv" --retry-from "$d/heldout-90.csv"
python "$d/heldout_inhabitation.py"
python "$d/heldout_witness_retry.py"
python "$d/heldout_report.py"
```

These commands write new result files, so run them in a separate checkout. Timing-dependent outcomes can differ on other hosts. Future generalization claims require a new frozen project-disjoint evaluation split. Preserve this test set as a regression suite rather than developing on its failures.
