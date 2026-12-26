# Coverage test on five unseen projects

Written and pushed before any RV2Lean run on these projects.

**Question.** Do guided certificates widen input coverage on projects that had
no part in developing them?

## Fixed in advance

- **Projects:** lwIP, Opus, Monocypher, TinyCBOR and Expat, each at its latest
  stable release. They cover networking, audio, cryptography, data encoding and
  XML. None appears in an earlier split. Choosing them was a judgment, made
  before any lifting. Repositories and commits are in
  [unseen-projects.json](unseen-projects.json).
- **Build:** [unseen_build.py](unseen_build.py), RV32IM at `-Os`, the same
  compiler flags and size limits as earlier splits. Built with Clang 19.1.1.
- **Sample:** 200 functions in [unseen.jsonl](unseen.jsonl), drawn round-robin
  across projects in SHA-256 order. Duplicates within the sample or of any
  earlier split are removed.
- **Producer, audit and runner:** the code at the commit adding this file.
- **Settings:** 200 sampled inputs per function, at most 4,000 draws and 2,048
  steps. Training seed 101, scoring seeds 0 and 1. Limits are 90 s for the
  adaptive proof, 60 s for each audit and 90 s for each guided check.

## Measures

**Primary, seed 0:** mean share of clean sampled inputs covered, first by the
adaptive certificate and then by either certificate. The mean is over functions
with an adaptive certificate and a decided sample.

**Pass mark:** guided certificates remove at least half of the uncovered share.
A gain above zero is not enough, because adding a certificate cannot lower the
combined figure. Earlier sets removed 74% (six projects) and 60% (development).

**Also reported:** seed 1, path-weighted coverage, functions below half, results
by project, restricted certificates alone, guided certificates that are weaker
alone, and every unmeasured function with its reason.

## Rules

- No code or setting changes after the first run. A fix found necessary later is
  reported separately and does not replace these results.
- Functions may run in batches. A function that ends in an error is rerun once,
  alone, and the second result stands.
- The result is published whether or not it passes.

The sampler author also wrote the producer, and no one else has reviewed this
plan. The test covers new projects, not new kinds of input.
