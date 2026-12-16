# Development coverage after byte forwarding, loop search and callback recovery

**778/800 (97.25%)**, up from 728/800 (91.00%). Six new proofs
lack explicit refusals and 44 have them, giving 489 and 289 respectively.
The 22 outstanding cases comprise 17 indirect or alternate-link misses,
two LVGL probe failures, one rejected memory layout in
`mbedtls_ctr_drbg_update` and two killed checkers. The next priority
is to supply and verify actual callback implementations for the 12
conditional callers, then extend graph selection for the other five.

A counted success has an inhabited entry domain, a total transform for
every input in that domain, a frame theorem and a transfer theorem for
the selected instruction bytes. A restricted proof has explicit blocked
paths that the domain must exclude. Even the other proofs have entry
conditions. These counts measure extraction on the development cohort.
They do not measure correctness on all inputs, coverage of every path,
or generalization to new functions.

## Experiment

The previous [memory experiment](DIAGNOSIS.md) had 483 proofs without
explicit refusals and 245 restricted proofs. We kept those results and
ran new checks only on the 72 unresolved ELF digests from the same 800.
The separate 200 were left untouched. The policy replay checks that
none of the 728 earlier winners would enter the new stages. This is an
incremental study using archived diagnoses and retries during development,
not a fresh end-to-end timing of 800 functions or a controlled speed
comparison on easy cases.

| Stage | Attempts | New totals | Summed wall s | CPU s | Peak KiB |
|---|---:|---:|---:|---:|---:|
| Bytes and ranks | 42 | 35 | 719.789 | 597.975 | 2,373,236 |
| Back-edge ranks | 6 | 5 | 413.033 | 396.635 | 1,467,208 |
| Callees | 21 | 4 | 74.259 | 71.497 | 1,178,368 |
| Wider probes and fill | 7 | 5 | 64.985 | 59.657 | 916,464 |
| Extended checks | 3 | 1 | 1,657.391 | 1,636.994 | 3,943,300 |
| **Total search** | **79** | **50** | **2,929.457** | **2,762.758** | **3,943,300** |
| Separate open contracts | 17 | 0 | 51.694 | 74.771 | 1,022,128 |

The [attempt ledger](frontier.csv) records elapsed and CPU milliseconds,
peak RSS in KiB, exit status, scope and proof hash. Each measured attempt
starts a new lifter process. Wall totals sum per-attempt durations and
can exceed elapsed batch time because some attempts ran concurrently.
CPU uses POSIX wait4 including waited children. Peak RSS is the largest
individual process reported, not aggregate concurrent memory. Killed
descendants can be missing from both CPU and RSS. Timeouts therefore
give incomplete resource measurements. The host had approximately
9.7 GiB RAM and no swap. The earlier experiments have separate ledgers
and were run under different conditions.

## What changed

* Byte-aware certificates preserve narrow writes, reconstruct mixed-width
  loads and retain intact whole-word spills. The first late pass also
  searches register ranks and removes blocked exits from loop join
  selection. These changes ran together, so the 35 gains cannot be
  attributed to byte forwarding alone.
* A second rank search compares actual loop back edges, allowing counters
  to reset between calls. It recovered five more LVGL functions. All
  candidates remain subject to Lean's decrease checks.
* Three alternate-link cases now use verified x5 returns. For
  `lv_textarea_cursor_up`, the witness takes the call at `0x20dcc` to
  `0x270ec`. This proves a domain with that target, not that it is the
  intended callback for every firmware configuration.
* The 17 remaining indirect or alternate-link cases were also tried
  separately with open contracts. Twelve produced conditional caller
  theorems. Four selections did not reach a callback within the bounded
  graph and one failed loop structuring. No open result enters the numerator.
* The wide pass recovered five LZ4 functions. The two LVGL step-limit
  cases still had no returning probe.

## Limits and controls

The following diagnostic trials are separate from the counted attempts.
They give evidence about resource limits without attributing changes
across different builds or host loads to a single cause.

* All five LZ4 cases exceeded 65,536 probe steps. Raising that to
  262,144 alone exposed returning traces but all five checks reached
  150 seconds. A proved byte-fill invariant then checked the same loop
  shape without unrolling the writes during certification. The two reset
  proofs took 4.673 and 4.911 seconds. The three compression proofs took
  13.932 to 20.975 seconds.
* The DES3 key setup previously hit 120 seconds. Using a 900-second
  deadline with the original Lean limits succeeded in 469.902 seconds
  at 1,287,196 KiB peak RSS. A separate run on `15904a7` with the screen
  raised from 1,600 to 4,096 MiB and a doubled stack took 316.031 seconds,
  308.551 CPU seconds and 1,455,812 KiB. More memory was unnecessary
  for this success.
* The SHA-1 case previously timed out at 600 seconds in refinement.
  An exploratory run with a larger screen and concurrent jobs hit
  checker exit 137 at 432.720 seconds and 2,276,336 KiB. Retrying
  without other benchmark workers, with a 7,680 MiB Lean limit and
  131,072 KiB stack, still ended in 137 after 667.186 seconds and
  3,165,936 KiB. The wrapper reported exit 1. Exit 137 is consistent
  with a kill. No host OOM evidence was available to identify its cause.
* ZSTD_estimateCCtxSize hit 120 seconds in the deep pass. With a
  900-second allowance it reached the full Lean checker and exited
  with the same 137 status after 520.303 seconds, at 3,943,300 KiB.
  The two kills motivate a higher-memory host comparison with process
  tree sampling and a split of large proof obligations. Increasing only
  the wall deadline cannot resolve these exits.

## Reproduction

With the development images restored under `build/<project>/images/`,
run the following from the repository root. The run command replaces
the ledger. The check command only reads the repository data.

```sh
python3 benchmarks/corpus/frontier.py --run
python3 benchmarks/corpus/frontier.py --check
python3 benchmarks/corpus/history.py
```

The collector checks the ELF hashes and compares selected bytes, entry
addresses, theorem names and restriction counts against the saved results.
The offline ledger check validates routing, cohort, recorded scope,
resource fields and digest format. It does not rerun Lean. Proof sources
and full logs are generated locally under `build/adaptive/`. Timing,
timeouts and proof hashes may vary with host and generator revision.
See [adaptive stages](../../docs/contracts.md#late-byte-loop-and-callback-checks).
