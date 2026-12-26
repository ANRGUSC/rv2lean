# Joined certificates on three disclosed sets

**This is a development result.** All three sets were disclosed before this work,
and the method was adjusted on functions from each of them. It does not replace
the [missed pass mark](UNSEEN-RESULTS.md) on five unseen projects. Only a new
project-disjoint set can show whether the gain carries over.

One joined certificate per function keeps the adaptive certificate as its first
arm and adds arms found from sampled runs. Training used seed 101. Scoring used
seeds 0 and 1.

## Input coverage

| Set, 200 functions each | Seed | Decided | Inputs covered | Uncovered share removed | By path | Complete | Below half |
|---|---:|---:|---:|---:|---:|---:|---:|
| Five projects of the unseen test | 0 | 173 | 84.6% → **99.9%** | 99.5% | 73.9% → 99.4% | 105 → 166 | 22 → 0 |
| | 1 | 174 | 84.5% → **99.9%** | 99.4% | 74.3% → 99.3% | 105 → 168 | 22 → 0 |
| Six projects | 0 | 185 | 90.8% → **100.0%** | 100.0% | 83.1% → 100.0% | 132 → 185 | 13 → 0 |
| | 1 | 186 | 90.7% → **100.0%** | 99.9% | 83.0% → 99.6% | 133 → 183 | 13 → 0 |
| Development, first 200 | 0 | 151 | 83.7% → **99.6%** | 97.4% | 73.8% → 99.4% | 95 → 147 | 23 → 0 |
| | 1 | 148 | 84.8% → **100.0%** | 100.0% | 74.2% → 100.0% | 93 → 147 | 20 → 0 |

**Read the figure this way.** Only sampled runs that return cleanly are scored. So it
says how many returning inputs the certificate accepts. Acceptance is a computation on
the function's abstract semantics, so it says little about a whole class of inputs.
Undecided inputs are left out of the mean. If every undecided input counts as
uncovered, over all functions with a clean run, the joined figures at seed 0 are 97.8%,
98.1% and 95.9%, against 82.2%, 87.1% and 80.6%.

The mean is over functions with an adaptive certificate and at least one decided
input. Percentages are rounded: over both seeds, 53, 4 and 5 decided states stay
outside the joined domain. The same mean for the joined test with a fixed list of
words is 99.1%, 98.1% and 96.8% at seed 0.

## Certificates

| Set | Arm | Closed | Without refusals | Of these, every loop can repeat | Restricted | Conditional | None |
|---|---|---:|---:|---:|---:|---:|---:|
| Five projects | Adaptive | 181 | 112 | 112 | 69 | 0 | 19 |
| | Joined | **185** | **129** | 125 | 56 | 0 | 15 |
| Six projects | Adaptive | 189 | 154 | 154 | 35 | 0 | 11 |
| | Joined | **193** | **174** | 168 | 19 | 0 | 7 |
| Development | Adaptive | 193 | 106 | 105 | 87 | 0 | 7 |
| | Joined | **194** | **126** | 118 | 68 | 0 | 6 |

- **Closed** counts total proofs on the original bytes. It is the sum of the next
  two columns.
- **Without refusals** means that at least one arm has no explicitly blocked path.
  In 4, 6 and 8 of these, a loop in every such arm has a measure that rules out a
  second pass. No refusal is written, but the effect is similar, so the next
  column leaves them out. For the adaptive arm that column comes from a text count
  made during review. `lv_tlsf_check_pool` in the development set also counts as
  without refusals, although its indirect call accepts only the target seen in sampling.
- **Restricted** says nothing about how many sampled inputs are covered. Most
  restricted functions here cover all of them.
- **Conditional** is zero because this pipeline assumes no contract for an
  unknown callee. Callback studies are reported [elsewhere](COMPOSITION.md).

## What the joined theorem says

With `v` a full machine state, each module proves:

```lean
theorem preserve (v) (h : Old.entryConditions …) : entryConditions v
theorem retain (v) (h : Old.entryConditions …) : transform v = Old.transform v h
theorem domain_inhabited : ∃ v, entryConditions v
theorem transform_correct (rom) (l0 : Sparse.Loaded Old.image rom) (l1 : …) (v) (h : entryConditions v) :
    Total (machine rom) (v.atPC entry) ((transform v).get 10) (transform v).ram (transform v).log
```

`transform_frame` bounds the memory that can change. The premises are that the
instruction bytes of each arm are loaded, so a wider arm needs its own bytes
present. The tool compares them with the ELF. No premise about RAM, execution or a
callee is added. Every module was checked to use at most `propext`,
`Classical.choice` and `Quot.sound`.

`entryConditions` asks that *some* arm accepts *some* finite list of initial
words. `test` is a Boolean condition that suffices and needs no proposed list. See
[Covering more inputs](../../docs/contracts.md#covering-more-inputs).

## Checks

- No sampled state accepted by an adaptive certificate was lost, on any function.
- None of 19,771 faulting or null-transfer controls was admitted. Another 486
  were not decided within the time limit.
- The [null-return gap](ADMISSION.md#a-boundary-found-by-the-replay) of ordinary
  certificates applies to joined ones as well.

## What limits it

- **Unresolved indirect calls** keep 53 of 56, 18 of 19 and 29 of 68 functions
  restricted. Closing them needs a contract for the callee.
- **No sampled return in training** leaves 2, 0 and 34 further restricted
  functions as they were. 13, 7 and 6 functions have no certificate for the same
  reason. The 13 are Monocypher routines, most of which run for more than 40,000
  steps.
- **Size.** Above 1,200 instructions the whole graph is not tried, and two BLAKE2b
  functions exceed the 4,096-instruction limit for a proof. Size alone explains 1, 0 and 5
  restricted functions.
- **Unmeasured inputs.** 24, 9 and 45 functions have no sampled return within
  2,048 steps at seed 0. 4, 4 and 6 more were cut off by the 120 s limit, some
  with no input decided. They are named in the output below and are left out
  of the mean.
- **The sampler.** Rates describe its input distribution, not real use.

## Time

| Seconds per function | Mean | Median | 90th percentile | Longest |
|---|---:|---:|---:|---:|
| Adaptive certificate | 6.6 to 12.5 | 2.6 to 6.8 | 16 to 31 | 90 |
| Joined certificate | 17 to 22 | 4 to 6 | 33 to 60 | 308 |
| Scoring both arms, two seeds | 8 to 13 | 2.4 to 2.8 | 7 to 12 | 242 |

Ranges are over the three sets, on a shared 4-core machine with three jobs. That
is about 35 to 45 s per function and job.

## Procedure

- The adaptive modules were made earlier and reused. On the unseen set, all 181
  match the published hashes.
- 195 of the 600 joined results come from commit `ee27854` and the rest from
  `0db1fcf`. The later code differs only where no training run returns within
  2,048 steps, and in reporting.
- Four development functions were run again at the final training rule. Two rarely
  return, and the rule was added for them. The other two overlapped with a memory
  shortage on the machine and still reached the evaluation limit.
- Images of the six-project and development sets were rebuilt with Clang 19.1.1.
  Their full ELF hashes differ from the manifests.
- Only 200 of the 800 development functions were run.

## Tables and commands

[Unseen test, adaptive](wide-unseen-baseline.csv) and [joined](wide-unseen-candidate.csv) ·
[six projects, adaptive](wide-blind-baseline.csv) and [joined](wide-blind-candidate.csv) ·
[development, adaptive](wide-dev-baseline.csv) and [joined](wide-dev-candidate.csv)

```sh
# Recompute the totals. This needs no Lean.
python3 benchmarks/corpus/score_wide.py unseen --read benchmarks/corpus/wide-unseen

# Score a frozen set. Its manifest is SET.jsonl and its images are in build/.
python3 benchmarks/corpus/score_wide.py SET --output build/score-SET --jobs 3
```

[The runner](score_wide.py) makes the adaptive arm at commit `054741e`, so the
clone needs that commit. Limits are fixed in the file. It refuses changed code
and images that differ from the manifest. Repeat the command to resume. For
several machines, add `--shard 1/4` and so on, copy the output folders together
and run it once more with `--tables`. The tables hold every function, and the
command ends with status 1 if one is missing, failed, lost an input or admitted a
control.
