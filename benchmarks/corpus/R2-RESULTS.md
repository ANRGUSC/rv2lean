# Held-out test on ten new projects: results

**The test does not pass.** Two of its five marks were missed, two are incomplete and one was
met. The [protocol](R2-PROTOCOL.md) and the marks were frozen at `32d29d9`, before any
RV2Lean run on these projects. [The run](https://github.com/ANRGUSC/rv2lean/actions/runs/51923388048)
is the only one that scored a function.

| | Mark | Result, seed 10 | 95% interval by project | |
|---|---:|---:|---:|---|
| **P1** Uncovered share removed | 80% | 99.7% | 99.3% to 100.0% | incomplete |
| **P2** Closed | 93% | **262/300 (87.3%)** | 74.0% to 98.0% | **missed** |
| **P3** Closed without refusals | 70% | **197/300 (65.7%)** | 49.0% to 80.0% | **missed** |
| **P4** Inputs covered, no certificate as zero | 90% | 100.0% (rounded) | 99.9% to 100.0% | incomplete |
| **P5** Unsafe states admitted, inputs lost | 0 and 0 | 0 and 0, with 73 states not decided | | met |

P1 and P4 count as incomplete, because 63 of the 300 functions could not be measured. The
limit was 60. They say nothing about those 63.

| | Closed | Without refusals | Restricted | None |
|---|---:|---:|---:|---:|
| Adaptive, the baseline | 246 | 180 | 66 | 54 |
| **Joined, the candidate** | **262** | **197** | 65 | 38 |

In 6 of the 197 a loop may not repeat. No function got worse. On the 223 functions decided in both
arms, inputs covered rose from 91.0% to 100.0%, and with fixed word lists only to 98.3%. Seed 11
gives the same closed counts, 94.7% for P1 and 99.5% for P4.

## By project, seed 10

| Project | Closed, of 30 | Measured | Inputs covered |
|---|---:|---:|---:|
| coreMQTT | 30 | 30 | 91.9% → 99.9% |
| PCRE2 | 30 | 30 | 73.0% → 100.0% |
| Jansson | 30 | 29 | 88.0% → 100.0% |
| liquid-dsp | 30 | 27 | 83.9% → 99.9% |
| nghttp2 | 29 | 29 | 83.3% → 100.0% |
| OpenJPEG | 29 | 29 | 93.7% → 100.0% |
| xz | 29 | 29 | 83.4% → 100.0% |
| libsodium | 24 | 17 | 81.9% → 100.0% |
| Wren | 19 | 15 | 92.1% → 100.0% |
| libjpeg-turbo | 12 | 2 | 100.0% → 100.0% |

"Inputs covered" is over all measurable functions, with a missing certificate as zero.

## What limited it

Of the 38 functions without a certificate, 37 return on none of the sampled inputs, so the method has no path
to start from. 18 are in libjpeg-turbo, 11 in Wren and 5 in libsodium. The 38th is libsodium's
`crypto_hash_sha3256`, with 14,060 instructions too long for the limits. This was read from the table after the
result was known, so it is a lead and not a second test.

The set is spent. Later changes give development results on it.

## Files

[wide-r2-baseline.csv](wide-r2-baseline.csv) and [wide-r2-candidate.csv](wide-r2-candidate.csv) have a row for each function and seed,
[wide-r2-report.txt](wide-r2-report.txt) the output of `r2_report.py` with all unmeasured functions, and
[wide-r2-run.json](wide-r2-run.json) the commits and limits. They come from the log of the job `tables`. To reproduce the scoring, use
`32d29d9`, because `tools/admission.py` has changed since.
