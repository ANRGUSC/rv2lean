# Held-out test of joined certificates on ten new projects

**[Results](R2-RESULTS.md): the test does not pass.** The text below is the protocol as it was frozen.

Written before any RV2Lean tool ran on these projects. Their code has been
fetched, configured, compiled and linked, and nothing else. No disassembly of the
images was read.

**Question.** Joined certificates cover nearly all sampled inputs on [three
disclosed sets](WIDER.md). Do they on projects that had no part in their
development?

## Projects

**Excluded:** every repository of an earlier split, code used elsewhere in this
repository, their forks, and projects whose main code one of those vendors.
[r2-candidates.json](r2-candidates.json) lists them.

Ten domains have three candidates each, at the latest stable release tag, or at
the head of the default branch where there is no tag. Within a domain the order is
the SHA-256 of `rv2lean-r2-v1/<owner/repo>`, with the repository name in lower
case. The first candidate that builds and has at least 30 eligible functions is
taken. A domain without one is filled by the next unused candidate of any domain,
in the same order.

A candidate **builds** if every C file in its own library list compiles with the
fixed flags. A recipe may add include paths, documented build options and the
configuration headers that the project fills in or asks its user for. It never edits a
source file, supplies a missing system header or runs a build program of the project.

| Taken | Domain | Release | Eligible |
|---|---|---|---:|
| xz (liblzma) | compression | v5.8.5 | 65 |
| libsodium | cryptography | 1.0.23 | 90 |
| Jansson | data encoding | v2.15.1 | 33 |
| coreMQTT | network protocols | v5.0.2 | 75 |
| nghttp2 | name resolution and web | v1.72.0 | 233 |
| PCRE2 | text and patterns | 10.50 | 43 |
| liquid-dsp | signal processing | v1.8.4 | 453 |
| OpenJPEG | audio and image | v2.5.4 | 94 |
| Wren | language runtimes and storage | 0.4.0 | 93 |
| libjpeg-turbo | audio and image, filling control and field buses | 3.2.2 | 54 |

[r2-projects.json](r2-projects.json) has the commits, the licences and all 15
skipped candidates with reasons. No control or field bus library qualified:
libmodbus needs a header that picolibc lacks, and libcanard and CANopenNode have
22 and 26 eligible functions.

Four candidates were replaced before any candidate was built, because an excluded
project vendors them: http-parser, micro-ecc, KISS FFT and FLAC.

## Build and sample

- **Build:** [r2_build.py](r2_build.py), with the compiler, flags and linking of
  the earlier splits: Clang and LLD 19.1.1, RV32IM ILP32, `-Os`, picolibc, and one
  garbage-collected static ELF per function.
- **Eligible:** global functions of 16 to 256 bytes, both in the object file and
  after linking, as before. Functions with an unresolved symbol or thread-local
  storage are excluded, so most callers of `malloc`, `abort` and `errno` are out.
- **Sample:** 300 functions in [r2.jsonl](r2.jsonl), 30 per project, in the
  SHA-256 order of `rv2lean-r2-v1/<project>/<symbol>`. A function is dropped if its
  symbol, object code, linked code or ELF hash occurs in the sample or an earlier split.
- SHA-256 of `r2.jsonl`:
  `0077bf0501b1ce7be82516a17092c69dd5b465c6ea724e59c6f65c74fefea71a`.

## Arms and limits

- **Baseline:** the adaptive certificate from commit `054741e`.
- **Candidate:** the joined certificate from the frozen commit. That is the commit
  that the branch `run/r2-heldout-2` is created at.
- **Inputs:** 200 clean sampled inputs per function, from at most 4,000 draws of at
  most 2,048 steps. Training seed 301. Scoring seeds 10, which is primary, and 11.
- **Limits:** those in [score_wide.py](score_wide.py). 90 s for the adaptive proof,
  90 s for each preview and Lean check, 300 s for starting new arms, at most four
  arms, 120 s for each scoring run, and hard step limits of 600, 1,200 and 900 s.
- **Solver:** Z3 5.5.0.0 proposes loop measures in both arms, as on the disclosed sets.
  Lean checks them. The runner stops if it is missing and records its version.
- **Machine:** GitHub `ubuntu-24.04` runners, 25 shards, two functions at a time.
  [The workflow](../../.github/workflows/r2-heldout.yml) starts once, when
  that branch is created. It
  rebuilds the images and stops if one differs from `r2.jsonl`.

## Measures

A function is **measured** if at least one clean input was decided. Its coverage is
the share of decided inputs that its certificate admits, and zero without a
certificate. **Closed** means a total proof on the original bytes, with or without
refusals. [r2_report.py](r2_report.py) computes everything below.

Reported apart, for each seed: closed, closed without refusals, restricted,
conditional, input coverage over functions decided in both arms, input coverage
over all measurable functions with a missing certificate as zero, unmeasured functions
by reason, functions that got worse, and faulting or null-transfer states admitted.
"Decided in both arms" means a certificate in each arm and a decided input.

## Pass marks

| | Mark, on seed 10 |
|---|---|
| **P1** | The candidate removes at least 80% of the baseline's uncovered share, over functions decided in both arms |
| **P2** | Closed: at least 93% of the 300 |
| **P3** | Closed without refusals: at least 70% of the 300 |
| **P4** | Input coverage over all measurable functions, a missing certificate as zero: at least 90% |
| **P5** | Zero faulting or null-transfer states admitted, by either arm, and zero inputs lost |

The test passes only if all five are met. Point estimates decide. 95% percentile
intervals from 10,000 resamplings are given by function and by project.

If more than 20% of the 300 functions are unmeasured, P1 and P4 are reported as
incomplete and do not count as met. Seed 11 decides nothing.
The limit is 20% because the disclosed sets had 5.5%, 12.5% and 24.5% unmeasured,
mostly functions that return on no sampled input. An earlier draft of this protocol
said 10%. It was changed before any run.

## Rules

- After the first lift nothing changes: no code, setting, seed, function, measure
  or mark. A later fix is reported separately and does not replace the result.
- Time and memory limits are results. They are not repeated.
- A machine failure is rerun once: a lost runner, a full disk, or a process killed from outside.
  Killed processes are found by a fixed pattern in the runner, run again alone, and
  the first files are kept. The second outcome stands.
- The result is published whether it passes or not, with both tables and the list
  of unmeasured functions.
- Where an agent reviews this protocol or the result, the label is "AI-reviewed".

## A void first start

The [first start](https://github.com/ANRGUSC/rv2lean/actions/runs/51904961279), at
`8be54a9`, scored nothing. The runner looked for all 300 images in a shard that builds
12, so three shards stopped before their first proof attempt and the others were
cancelled. No result was seen. Only that check, the name of the run branch and
this text changed afterwards. Projects, sample, hashes, seeds, limits, measures and
marks did not.

## Known limits

- The baseline is scored on its published domain, with fixed word lists. The candidate
  is scored on its exported domain, which allows any finite list. The totals print both
  forms, and the marks use the exported domains. With any list in both arms, P1 on the
  disclosed sets moves by about one point. With fixed lists in both, it is 79.6% and 79.0%
  on the blind set and 80.2% on the first development seed, so there it would sit at the mark.
- A function whose scoring fails, or reaches the limit with no input decided, counts as
  unmeasured. It is named, and the 20% limit bounds how many there can be.
- An agent of the same campaign that developed the method picked the candidates and
  wrote the recipes. The choice was blind to outcomes and not blind to the projects.
- Exact hashes cannot find rewritten copies. libsodium shares its curve arithmetic's
  origin with Monocypher, and OpenJPEG and libjpeg-turbo are both image codecs.
- Ten projects give wide project intervals.
- Input rates describe the sampler, not real use.
- On two of the three disclosed sets, 12% and 25% of functions were unmeasured at
  the primary seed. P1 and P4 may therefore end as incomplete here.
