# Prospective cross-project replay

Lock the six repository revisions and build configuration in blind-projects.json
and blind_build.py. Sample 200 eligible linked global functions (16–256 bytes,
RV32IM Clang 19 -Os) round-robin in SHA-256 order, filtering duplicates of
symbol, unrelocated body, entry bytes and full ELF within the cohort and
against dev, test and fresh. Sampling precedes any RV2Lean outcomes. No
per-case parameters, strategy hints, layouts, external providers or edits to
extraction after the freeze. Observers can see the project mix. This is an
outcome-blind experiment, not a double-blind study. The extractor and
harness at the commit introducing this file define the candidate.

Primary score is the fraction of 200 with at least one checked, inhabited,
framed total summary on original bytes after the following fixed schedule.
Report the first arm and each cumulative recovery separately. Distinguish
explicit refusal counts, callback assumptions and failures. No substitution
of guarded proofs for total ones. No manual retries. Fatal driver errors
remain in the denominator. Summarize measured CPU, RSS and wall time from
paired.py. Report conditional callback theorems on the residual cases
separately. This is not a sample of arbitrary firmware.

From the repository root on a warmed Lean build, with the original compiler
suite, pyelftools, psutil and z3-solver installed, run

```sh
d=benchmarks/corpus
python "$d/blind_build.py"
export LEAN_NUM_THREADS=2
python "$d/heldout.py" --blind --label blind-15 --jobs 4 --seconds 15
python "$d/heldout.py" --blind --label blind-90 --jobs 4 --seconds 90 --retry-from "$d/blind-15.csv"
python "$d/heldout.py" --blind --label blind-600 --jobs 2 --seconds 600 --retry-from "$d/blind-15.csv" --retry-from "$d/blind-90.csv"
python "$d/heldout_callbacks.py" --blind --jobs 2 --seconds 30 "$d/blind-15.csv" "$d/blind-90.csv" "$d/blind-600.csv"
```

Omit arms with zero remaining cases. As in the earlier paired evaluation,
the per-case cap is cumulative subprocess wall time within one arm.
Preparation, audit and worker orchestration can add overhead. The host is
shared. A recovery is a fresh attempt and time can vary between arms.
