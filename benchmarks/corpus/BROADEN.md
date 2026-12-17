# Strictly extending the accepted input domain

Of 377 restricted proofs in the original 1,000-function historical union, **201 (53.3%)** now have Lean proofs that their domains are strictly larger. This counts distinct functions, once each. The old 985 closed and 15 conditional counts do not change. We keep all 377 in the restricted category. One new input witnesses strict inclusion and gives no estimate of the fraction of application inputs gained.

## What Lean checks

[Portfolio.lean](../../RV2Lean/Portfolio.lean) packages a verified fragment, a layout certificate, descriptors, a machine step and a soundness theorem as an arm indexed by the entry PC. Two arms can have different instruction selections. Both must execute on one common ROM. A contiguous selection uses Covers.step and a sparse selection uses Sparse.Loaded.step. The producer independently checks original entry, RX locations and bytes against the ELF and matches the full ELF hash. The association of the manifest and ELF is outside the kernel.

The [emitter](../../tools/portfolio.py) keeps the old first arm and adds an independently checked second one. The domain is their disjunction. On overlap, the original arm has priority. Combined.preserve proves inclusion. Combined.retain proves equality of the returned state and write footprint on the old domain. Combined.strict exhibits a memory and registers whose original check fails and whose second check passes. Combined.transform_correct establishes termination, return value, RAM and event log for every admitted input. Combined.transform_frame proves byte preservation outside the selected footprint. Strictness, totality, inclusion and framing are checked even if branch proposals originated from the untrusted decoder or probe.

The separate [observation rule](../../RV2Lean/Widen.lean) reuses a single code selection. It chooses the original descriptor layout whenever it succeeds. A new descriptor list must also yield a strict witness. Its audit checks preservation, strictness, totality and the memory frame. No added callback or provider is used in the widening experiments.

## Cost and coverage

| Search | Functions with candidates | Strict successes | Lean attempts | Wall s | Child CPU s | Peak pool GiB | GiB s |
|---|---:|---:|---:|---:|---:|---:|---:|
| [Regenerated sources](extensions.csv) | 148 | 110 | 180 | 575.02 | 1,530.625 | 3.106 | 1,368.73 |
| [Historical emitters](recovered.csv) | 22 | 18 | 30 | 314.85 | 770.72 | 2.957 | 743.17 |
| [Restarted branch search](branches.csv) | 91 | 73 | 105 | 1,003.96 | 2,773.90 | 4.829 | 2,918.64 |

The 201 successful extensions comprise 173/301 development cases and 28/76 original test cases. There are 168 two-selection proofs and 33 observation-policy extensions. Fourteen functions overlap the [earlier strict widening study](speed-before-wider.csv), whose baseline was different. We therefore report 201 comparisons against the selected historical digests and do not add earlier successes to this count.

Of 261 functions with generated candidates, 35 ended with a rejected witness, 24 with a failed check or other unresolved diagnostic, and one with a timeout. These counts classify the last attempt on each unsuccessful function. Across all three ledgers, 315 candidates were checked. The remaining 116 functions had no candidate, including the fixtures and digest mismatches below. All 176 functions without a reported strict extension retain their earlier certificates.

These are disjoint checking cohorts. The [first inventory](extensions-inventory.csv) covers all 377. It reconstructs 295 prior source digests with the current renderer. Seven manually supplied fixtures are outside this renderer. Of 75 mismatches, [historical replay](recovered-inventory.csv) recovers 69 by running archived producer code in a separate process and requiring an exact SHA-256 match. The current Lean kernel rechecks the merged source. Six mismatches remain uncredited. Of the 364 exact reconstructions, 170 got candidates immediately. The [branch pass](branches-inventory.csv) targets the other 194, yielding 91 further candidates and 103 without one.

The initial search tries up to three distinct path or descriptor proposals. The follow-up restarts feedback even if an earlier run found a short returning path. It explores nonzero arguments, alternative filled RAM and mutated register or memory sources of comparisons. It retains the actual fill, stack and field descriptors and requires a visited PC at an original refusal. The study tests up to two such alternatives per case. On descriptor candidates it can reuse the checked second-arm witness in the strictness proof. A hit in simulation alone earns no credit.

Each [checker run](check_extensions.py) uses three workers, one Lean thread per check, 2,400 MiB per Lean process and 90 seconds per candidate. Each worker stops after the first strict success. [First](extensions-pool.json), [historical](recovered-pool.json) and [branch](branches-pool.json) pool records measure checking, including selection validation and theorem audits. Proposal search and reconstruction are excluded. Pools can overlap and share CPU. RSS is sampled every 100 ms and can double count mapped libraries. A rejected witness or failed check says nothing about the existence of a stronger proof.

## Using the tool

For a trusted, locally generated restricted summary at the ELF entry, pass its original Lean file and matching report to the [optional command](../../tools/broaden.py). The CLI targets additional paths. It requires a fresh output and publishes only after successful checking and a transitive axiom audit. It never changes the prior certificate. Use `--size N` for a stripped entry. The tool assumes one executable segment and does not handle windowed witnesses. The script executes Lean source and is not a sandbox.

```sh
python tools/broaden.py input.elf Prior.lean report.json Joined.lean
bash tests/broaden.sh
```

The regression generates both sides of a branch, checks a strict union, then requires rejection when the proof uses the original arm twice. It also checks declaration isolation and changed-header rejection in the batch frontend.

## Reproduction

Use a full-history checkout and rebuild the original locked dev and test ELFs following [the replay guide](ADVANCES.md). The following writes fresh ledgers, so use a separate checkout. Each verification command should follow its own proposal pass. The [summary checker](advances_report.py) checks previously published ledgers without rebuilding the ELF files. Pass `--check-sources` if the proposal directories are present to recompute every attempted source hash and compare the selections to the ELF files again.

```sh
d=benchmarks/corpus
lake build RV2Lean
python "$d/generalize.py"
lake env python "$d/check_extensions.py" extensions
python "$d/recover_sources.py"
lake env python "$d/check_extensions.py" recovered
python "$d/branch_study.py"
lake env python "$d/check_extensions.py" branches
python "$d/advances_report.py"
```
