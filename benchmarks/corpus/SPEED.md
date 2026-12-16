# Development performance and proof domains

**783 of 800 development functions have at least one checked, inhabited total summary across the recorded campaigns.** Of these, 489 have no explicit path refusals and 294 have explicit restrictions. A summary with no refusals can still require entry conditions. No unconditional-input count is inferred. Eleven additional functions have conditional caller proofs only. The table below separates the historical union from the new fixed-budget comparison. The held-out functions played no part in the search, hints or measurements.

[Implementation and literature](../../docs/proof-performance.md) · [Raw baseline](speed-before.csv) · [Raw optimized](speed-after.csv) · [Paired cases](speed-pairs.csv) · [Stage totals](speed-stages.csv) · [Computed statistics](speed-summary.json)

## Fresh paired measurement

The experiment used the 800 entries of [dev.jsonl](dev.jsonl), the complete ELF SHA-256 for each entry, identical entry addresses and sizes, six concurrent Python workers, and up to 15 seconds of cumulative subprocess wall time per function. Both checkouts were built first. The baseline is [abe1b6c](https://github.com/ANRGUSC/rv2lean/commit/abe1b6c884caadec2df79707f45b920f7b5bd522). The optimized arm is [e6508f8](https://github.com/ANRGUSC/rv2lean/commit/e6508f827b02b1fc34cfa3503d2abf06bdb5ca68). Later changes in [1a9a928](https://github.com/ANRGUSC/rv2lean/commit/1a9a9285858f888f3fe18f94004eddf6a35b179b) have separate focused experiments below. The cap is an experimental design choice. It does not replace the normal tier budgets.

| Measure | Baseline | Optimized |
|---|---:|---:|
| Total within budget | 477 (59.625%) | 657 (82.125%) |
| No explicit refusal | 357 | 434 |
| Restricted | 120 | 223 |
| Final misses at deadline | 316 | 127 |
| Other misses | 7 | 16 |
| Worker pool elapsed, seconds | 1,378.49 | 924.43 |
| Sum of case times, seconds | 8,111.053 | 5,339.283 |
| Recorded child CPU, seconds | 4,335.340 | 4,068.683 |
| Highest child RSS, KiB | 1,026,280 | 1,641,508 |
| Highest sampled per-attempt process tree, KiB | 1,151,148 | 1,772,372 |
| Total winning Lean source bytes | 12,611,844 | 24,401,534 |

The pool completed the same manifest **1.49× faster**. Optimized batch preparation took another 0.235 seconds outside the pool timer. Of 181 additional proofs, 78 have no explicit refusals and 103 are restricted. The only lost result was a deadline on `FSE_getErrorName`. It passed a [separate retry](speed-retry.csv) in isolation. The loss remains in the paired result. All 476 common winners have the same method and restriction class, although these labels do not prove equality of their input predicates.

| Paired population | n | Baseline case-seconds | Optimized case-seconds | Ratio of sums | Bootstrap interval | Median ratio | ≥5× |
|---|---:|---:|---:|---:|---:|---:|---:|
| All attempts grouped by function | 800 | 8,111.053 | 5,339.283 | 1.519 | 1.467–1.577 | 1.737 | 58 |
| Both checked | 476 | 3,273.593 | 1,663.935 | 1.967 | 1.864–2.083 | 2.065 | 31 |
| Slowest baseline decile among common winners | 48 | 709.211 | 379.703 | 1.868 | 1.645–2.170 | 1.962 | 7 |

For common winners CPU fell from 2,640.625 to 1,558.421 seconds. Winning source fell from 12,502,451 to 11,601,981 bytes (7.2%). Maximum sampled tree RSS fell from 1,151,148 to 1,104,728 KiB while peak child RSS rose from 1,026,280 to 1,084,476 KiB. Over the whole cohort the optimized driver reached harder obligations within the cap, and both peak measures **rose**. The overall 2×, expensive-case 5× and general peak reduction goals remain open.

### Sensitivity to project mix

All nine projects gained coverage and reduced summed case time. This [project table](speed-projects.csv) groups paired functions before aggregating. Relative speed uses summed case times within each project.

| Project | Cases | Baseline | Optimized | Ratio |
|---|---:|---:|---:|---:|
| cJSON | 25 | 21 | 25 | 1.85× |
| LibYAML | 14 | 13 | 14 | 3.18× |
| littlefs | 12 | 7 | 11 | 1.62× |
| Lua | 82 | 49 | 67 | 1.62× |
| LVGL | 240 | 110 | 186 | 1.38× |
| LZ4 | 39 | 22 | 31 | 1.38× |
| Mbed TLS | 240 | 157 | 205 | 1.71× |
| nanopb | 26 | 15 | 23 | 1.42× |
| Zstandard | 122 | 83 | 95 | 1.45× |

[Resampling whole projects](speed-clusters.json) in 10,000 paired draws gives a descriptive 95% interval of 1.407–1.674 for all cases and 1.801–2.058 for the 476 shared successes. For the 22.5 percentage point coverage gain the corresponding interval is 15.18–28.87 points. Omitting each project in turn gives 1.452–1.603 overall and a gain of 18.57–24.78 points. These draws retain project sizes and all matched observations. Nine clusters cannot characterize variation across hosts, compiler versions or arbitrary new codebases.

### Measurement limits

* One sequential pair on a shared Linux host, Lean 4.35.0, nine visible processors and 10,206,448 KiB visible RAM. Other activity overlapped the runs. File cache, CPU contention, test order and deadline censoring affect the results. Pool time includes launching workers and excludes independent post-run audits. Case time wraps adaptive search in each worker. It is repeated across its stage rows. Sum it once per case.
* Stage wall time and wait4 CPU and RSS refer to the launched child and collected descendants. Killed workers can miss descendant usage. Treat CPU as a lower bound in the presence of timeouts. The independent 100 ms sample of descendant CPU provides a second diagnostic. Do not add it to wait4. Tree RSS sums simultaneous descendants of one worker, double counts shared pages and can miss peaks. Neither maximum nor sum of per-case peaks measures concurrent pool memory. These first two full runs lack simultaneous pool measurements. Use the pool sampler below on further runs.
* Source bytes refer to emitted Lean text, not the size of kernel expressions or object files. Per-case and per-stage ledgers include statuses, reasons, winner, method, refusal and field counts, resource measurements and proof digests where available. Failure metadata is necessarily partial after termination. Each counted winner passed Lean and a separate audit of its digest, selected ELF bytes and expected theorem interface. Screening, conditional proofs and state-only proofs earn no total credit.
* The seeded percentile intervals resample functions in pairs 2,000 times. Exact two-sided McNemar counts use discordant cases. These are exploratory statistics. Functions from the same project are correlated. Survivor selection affects the common and expensive subsets. Pre-register several interleaved repetitions on a dedicated host with project-clustered analysis before drawing a population-level conclusion.

## Ablations and follow-up experiments

| Experiment | Observations | Interpretation |
|---|---|---|
| [Cold producer](speed-cold.csv), first 64 ELF hashes | 41 vs 49 total, 603.400 vs 509.331 case-seconds | 1.185× for the bundle of batch preparation, cached discovery, fast decoding and associated checks. The prepared side is the matching subset of the full run. |
| [Shared imports](speed-recheck.csv), 32 identical sources in four groups of eight | 65.356 vs 60.109 s wall, 58.520 vs 56.039 s CPU, peak 852,264 vs 1,755,824 KiB | Counterbalanced batch order. Sharing imports saves about 8% wall but doubles peak RSS. Keep this optional. |
| [Resource admission](speed-pool.csv), first 16 hashes | [Pool sampler](speed-pool-pool.json) recorded 58.39 s, peak 1,853,388 KiB and 76,184,285 KiB·s | Four workers, longest estimated cost first, 2,048 MiB target. Use previous peaks as estimates. A large job may run alone. This is a measurement of one setting. |
| [Prior strategy](speed-guided.csv), 123 eligible misses | 16 additional successes, 2 without refusals, 14 restricted. Elapsed 465.598 s, sum 1,806.672 s, recorded CPU 496.168 s | A second 15 s per eligible case with four workers brings fresh coverage across both passes to 673/800. Hints use development history, including the targeted recovery. No hold-out generalization claim. |
| [Strict widening](speed-before-wider.csv) | 46 of 51 eligible cases, 61 attempts, 254.733 case-seconds | 31 no-refusal and 15 restricted summaries gain a strict superset of their initial domain. Five searches produced no strict proof. No new functions counted. |

For widening each alternative keeps the original transformer and admits the old domain. The extra theorem exhibits an accepted input excluded by the old predicate. The earlier certificate stays available even on a failure. This is an increase in input coverage, with no assumption about the frequency of those inputs.

### Resource failures and large programs

[Scalar trials](speed-multipliers.csv) repeat the two historical standard-tier Lean memory errors. Both failed again with the earlier multiplication order. Rewriting the large multiplier with `Nat.mul_comm` recovers both scalar proofs. The existing development total already included other proofs for these functions.

| Case | Earlier outcome | Earlier wall s / peak KiB | Later outcome | Later wall s / peak KiB |
|---|---|---:|---|---:|
| LZ4_compressBound | Lean memory limit | 23.084 / 1,647,200 | scalar | 1.852 / 775,500 |
| ZSTD_sequenceBound | Lean memory limit | 11.782 / 1,640,396 | scalar | 1.860 / 768,968 |
| mbedtls_sha1_ret | [Earlier extended check](frontier.csv) killed | 667.186 / 3,165,936 | [Restricted, 5 refusals](speed-large.csv) | 113.566 / 1,674,064 |
| ZSTD_estimateCCtxSize | Earlier extended check exited 137 | 520.303 / 3,943,300 | [Restricted, 37 refusals](speed-precision.csv) | 93.004 / 1,238,176 |

These are times to different outcomes. They do not enter the matched-success acceleration ratios. Exit 137 alone cannot establish a host OOM. The [first recovery](speed-recovery.csv) still failed on SHA-1. Factoring the large sparse tree and checking declaration groups enabled the 1,849-instruction proof, 3,164 witness steps and 900,667 source bytes. Zstandard still failed the layout screen in 8.403 seconds in that round. Forwarding known bytes through fills and copies enabled a 600-instruction proof, 15,517 witness steps, 88 fields and 370,265 bytes. Its first successful trial used the same Lean sources as the final implementation in an isolated checkout, with a 240 s cap. It retains explicit refusals and bounds.

## Historical development union

Use [history.py](history.py) for per-tier counts and [LATE.md](LATE.md) for provenance. Each row retains the best recorded class for each locked development key. The early experiments and subsequent retries have different budgets. They cannot be compared as fresh runs or combined by adding independent counts.

| Milestone | No explicit refusals | Restricted | Total | Percent |
|---|---:|---:|---:|---:|
| Initial | 207 | 0 | 207 | 25.875 |
| Automatic | 278 | 0 | 278 | 34.750 |
| Contracts | 326 | 0 | 326 | 40.750 |
| Exploration | 434 | 147 | 581 | 72.625 |
| Dispatch | 455 | 128 | 583 | 72.875 |
| Sparse | 461 | 172 | 633 | 79.125 |
| Adaptive | 483 | 228 | 711 | 88.875 |
| Late retries | 483 | 233 | 716 | 89.500 |
| Stack and fields | 483 | 245 | 728 | 91.000 |
| [Frontier](FRONTIER.md) | 489 | 289 | 778 | 97.250 |
| With optimized paired run | 489 | 290 | 779 | 97.375 |
| With 22 targeted retries | 489 | 292 | 781 | 97.625 |
| Large proof factoring | 489 | 293 | 782 | 97.750 |
| Known-byte forwarding | 489 | 294 | 783 | 97.875 |

The five new restricted proofs cover `_lv_txt_set_text_vfmt`, `lfs_fs_size`, `lv_textarea_set_password_bullet`, `mbedtls_sha1_ret` and `ZSTD_estimateCCtxSize`. The first also had a conditional result in the prior study. The [probe stop ledger](speed-probes.csv) shows the remaining 17 functions and the distribution of failed probes. Counts refer to probes, so a function can have several causes.

* Eight functions most often stop at unresolved indirect jumps. Three more hit a target mismatch. All eleven have conditional caller results. Several benchmark images omit the caller-supplied implementation. Target data alone cannot supply it. A useful next experiment is to link real application callbacks and verify their contracts, reporting such changed images separately.
* Four LVGL spinbox searches most often hit descriptor depth while following parent links. Zero-filled alternatives also run into allocator failure loops. A heap model with terminating parent chains and verified allocator metadata is more promising than increasing the step limit in isolation.
* `lv_list_add_text` encounters long paths and explicit self-loops. `mbedtls_ctr_drbg_update` has four returning proposals but fails the abstract layout check. The existing nonzero ABI convention excludes a trivial zero-length bypass. Splitting the cryptographic helpers at memory interfaces and proving the hot loop invariant are the next targets.

## Reproduction

Run in a clean disposable checkout. The scripts write their label's CSV in the corpus directory and keep the generated modules locally under `build/`. Use a distinct label or worktree to preserve published ledgers. Follow the [toolchain instructions](README.md) and install psutil and z3-solver for the measurements. For the exact historical comparison, run the paired driver and optimized arm from e6508f8. A run from a newer revision is a new experiment.

```sh
d=benchmarks/corpus
python3 "$d/build_dev.py"
git worktree add --detach ../rv-base abe1b6c
git worktree add --detach ../rv-first e6508f8
(cd ../rv-base && lake build)
(cd ../rv-first && lake build)
lake build
python3 "$d/paired.py" speed-before --root ../rv-base
python3 "$d/paired.py" speed-after --root ../rv-first
python3 "$d/paired.py" speed-cold --root ../rv-first --sample 64 --cold
python3 "$d/compare_speed.py" > "$d/speed-summary.json"
python3 "$d/cluster_speed.py" > "$d/speed-clusters.json"
python3 "$d/recheck.py"
python3 "$d/broaden.py" speed-before
python3 "$d/remaining.py"
python3 "$d/retry_losses.py"
python3 "$d/multipliers.py" ../rv-first
python3 "$d/retry_large.py" --label forward
python3 "$d/probe_failures.py"
python3 "$d/guided.py"
python3 "$d/paired.py" speed-pool --sample 16 --jobs 4 --monitor-pool \
    --history "$d/speed-after.csv" --memory-mib 2048
python3 "$d/history.py"
```

For an additional monitored run use `python3 benchmarks/corpus/paired.py new-run --monitor-pool`. Do not use `--resume` for a clean timing comparison. The collected data can be analyzed offline with `compare_speed.py` and `history.py`. Budgeted aborts do not prove impossibility. Keep the original ELF digest and report each diagnostic retry separately.
