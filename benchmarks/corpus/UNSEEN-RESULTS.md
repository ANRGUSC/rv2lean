# Coverage test on five unseen projects: results

**The pre-set pass mark was missed.** Guided certificates removed 48.8% of the
uncovered share. The mark in the [protocol](UNSEEN-PROTOCOL.md) was 50%. The
protocol was pushed at `b1bf0df`, before any RV2Lean run on these projects.

| Adaptive → with guided | Functions | Inputs covered | Uncovered share removed | Path-weighted | Below half |
|---|---:|---:|---:|---:|---:|
| **Seed 0, primary** | 173 | 84.6% → 92.1% | **48.8%** | 73.9% → 85.0% | 22 → 12 |
| Seed 1 | 174 | 84.5% → 91.9% | 48% | 74.3% → 85.1% | 22 → 13 |
| Restricted only, seed 0 | 67 | 64.8% → 81.4% | 47% | 47.0% → 70.1% | 20 → 11 |

Resampling the 173 functions gives a 95% interval of 34% to 65% for the primary
figure. The result does not show a gain as large as on the six-project set (74%)
or the development set (60%). Coverage still rose on every project except
Monocypher.

| Project | Measured of sampled | Inputs covered, seed 0 |
|---|---:|---:|
| Expat | 44 of 47 | 94.0% → 99.9% |
| lwIP | 45 of 46 | 86.5% → 95.7% |
| Opus | 42 of 46 | 82.9% → 95.5% |
| TinyCBOR | 30 of 30 | 64.4% → 67.5% |
| Monocypher | 12 of 31 | 99.8% → 99.8% |

## What limited it

TinyCBOR holds 72% of the share that remains uncovered. Six of its functions
stay at zero and a seventh is close to it. For the six, the guided producer found
no layout that the checker accepts, even for a single sampled path. This was
examined after the result was known, so it is a lead and not a second test.

At seed 1, 14.6 of 16.9 functions of loss at refused paths come from the
producer's own narrowing. That matches the earlier sets.

## Not measured, seed 0

27 of 200. 18 had no adaptive certificate, 15 of them in Monocypher. Eight had no
sampled input that returns cleanly. One reached the evaluation limit.

Two Expat functions gained a first certificate. Each covers one sampled path of
two instructions and adds nothing to closed counts.

## Checks

- All 60 guided certificates match their ELF bytes and use standard axioms only.
- None of 2,840 faulting or null-transfer states at seed 0, or 3,004 at seed 1,
  was admitted by an adaptive certificate.
- QEMU matched all 1,751 replayed runs on the 200 images.
- Three guided certificates admit fewer inputs than the adaptive one when used
  alone: `ip6_chksum_pseudo_partial`, `pbuf_try_get_at` and `pbuf_get_at`.

## Deviation from the protocol

Preview screening in `tools/workload.py` has no time limit. On
`is_digital_silence` it ran for over an hour, past the stated 90 s. It was
stopped by hand and the function was scored as having no guided certificate, the
outcome least favorable to the method. Neither table row changes: the function
is undecided at seed 0 and fully covered by its adaptive certificate at seed 1.

Two early batches were cut off by a ten-minute limit. Unfinished functions were
started again. No function ended in an error, so the retry rule was not used. No
code or setting changed after the first run.

## Tables

[Coverage, seed 0](admission-unseen.csv) · [seed 1](admission-unseen-seed1.csv) ·
[guided comparison](workload-unseen.csv). Run
`python3 benchmarks/corpus/workload_report.py unseen` to recompute the totals.
