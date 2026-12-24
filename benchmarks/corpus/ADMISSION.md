# How many realistic inputs does a certificate cover?

A closed summary is correct for every input satisfying `entryConditions`. The
[six-project study](BLIND.md) counts such summaries. It does not say how often
an input satisfies the condition. This audit estimates that, then uses the
result to build wider certificates.

[Coverage, seed 0](admission-blind.csv) · [Coverage, seed 1](admission-blind-seed1.csv) ·
[Guided comparison](workload-blind.csv) · [Audit](../../tools/admission.py) ·
[Guided producer](../../tools/workload.py) · [Lean lemmas](../../RV2Lean/Admission.lean)

## Results

| Adaptive certificates | Functions | Inputs covered | Path-weighted | Distinct paths reached | Fully covered |
|---|---:|---:|---:|---:|---:|
| All, seed 0 | 185 | 90.8% | 83.1% | 454/657 | 132 |
| Without explicit refusals | 151 | 97.7% | 92.1% | 412/512 | 124 |
| Restricted | 34 | 60.0% | 43.2% | 42/145 | 8 |
| All, seed 1 | 186 | 90.7% | 83.0% | 448/652 | 133 |

Inputs covered is the mean over functions. Path-weighted gives each distinct
set of branch edges in a function the same weight, so a common early exit
cannot hide an uncovered path.

| With guided certificates | Inputs covered | Path-weighted | Distinct paths reached | Fully covered | Below half |
|---|---:|---:|---:|---:|---:|
| Seed 0 | 90.8% → **97.6%** | 83.1% → **93.7%** | 454 → 605 of 657 | 132 → 153 | 13 → 4 |
| Seed 1 | 90.7% → **97.6%** | 83.0% → **92.7%** | 448 → 587 of 652 | 133 → 154 | 13 → 4 |
| Restricted only, seed 0 | 60.0% → **91.1%** | 43.2% → **83.6%** | 42 → 127 of 145 | 8 → 21 | 11 → 3 |

Training states used seed 101. The arrow compares the adaptive certificate with
the inputs admitted by either theorem. The two theorems remain separate.

**This is a development result.** The six projects were already disclosed, and
the method was adjusted on some of these functions. A claim about new projects
needs a new frozen split. The 800 development functions were not rerun.

## Where inputs are lost

| Cause, seed 0 | Loss in functions |
|---|---:|
| Refused path | 9.4 |
| Memory word missing from the published descriptor list | 5.4 |
| Checker precision, including loop measures | 2.3 |

Of the first row, 8.1 comes from "outside explored path" and "outside sparse
selection". Those are choices of the producer. Unresolved indirect calls
account for 0.6. They matter more for functions without any certificate, which
this table leaves out.

The second row needs no new proof. `observable_total` shows that the existing
argument covers any state for which *some* finite list of observed words is
accepted. Using it alone gives 93.7% of inputs.

## Method

1. [The sampler](../../tools/admission.py) loads the linked data segments and
   draws arguments, 16 objects and stack arguments without looking at the
   function. Objects mix pointers, small integers, text, zeros and random words.
2. An emulator runs the linked bytes. A state counts when it returns within
   2,048 steps with the ABI frame intact, natural alignment, and every access
   inside the stack, a sampled object or linked data. Each function gets up to
   200 such states from at most 4,000 draws.
3. Lean decides the predicate for each state. Each run first proves `faithful`,
   that the evaluated Boolean is the module's own `entryConditions`.
4. The guided producer replays training states, keeps the union of their paths,
   unions the memory words they needed and infers loop measures from several
   run lengths. The usual kernel checks apply to the result.

## Checks on the measurement

- [QEMU replay](../../tests/admission_qemu.py) of 1,892 runs on all 200 images
  matched a0, the sampled objects and writable data exactly.
- States that fault, or jump through a null pointer, serve as controls. None of
  the 2,745 in seed 0 or 2,972 in seed 1 was admitted.
- All 57 guided modules were compared with their ELF bytes and depend only on
  `propext`, `Classical.choice` and `Quot.sound`.

## A boundary found by the replay

The first replay disagreed on 31 runs. Each jumped through a zero function
pointer. The machine stops at PC 0, the return sentinel, so it reports a return
where QEMU faults. [NullReturn.lean](../../tests/NullReturn.lean) proves
`Correct` for the single instruction `jr t1` with `t1 = 0`.

Generated certificates can have the same gap. They guard each indirect target,
but the guard for a return compares it with 0, the sentinel itself. The
generator certifies the handwritten program `mv ra, a1; ret`, and its entry
conditions admit `a1 = 0`. No certificate in this study admitted a sampled state
that jumps through a null pointer, and compilers are unlikely to emit that
program. See [issue 20](https://github.com/ANRGUSC/rv2lean/issues/20) for the
stronger definition that rejects it.

## Limits

- The rates depend on this input distribution. They do not estimate use in a
  real application, and API preconditions are not modeled.
- Intervals in the tables reflect sampling only.
- The sampler supplies no callable function pointers, so callback paths are
  mostly unmeasured. Four guided certificates for Brotli destructors cover just
  a two-instruction null-argument exit and add nothing to closed counts.
- `toml_bool_in` is covered less by its guided certificate alone. Keep both.
- `BrotliSetDepth`, `VP8IteratorRotateI4`, `VP8ExitCritical` and `fix16_log`
  stay below half.
- Images were rebuilt with Clang 19.1.1 in place of 19.1.7. Entry bytes match
  the manifest for 193 of 200 functions. Full ELF hashes differ.
- Only RV32IM images are supported.

## Reproduce

```sh
d=benchmarks/corpus
python3 "$d/blind_build.py"
python3 "$d/admission.py" --folder build/adaptive --output build/seed0.csv
python3 "$d/admission.py" --folder build/adaptive --output build/seed1.csv --seed 1
python3 "$d/workload.py" --audit build/seed0.csv --folder build/adaptive \
  --output-folder build/guided --output build/guided.csv
python3 tests/admission_qemu.py "$d"/build/{webp,brotli,fixmath,protobuf,ogg,toml}/images/*.elf
python3 "$d/workload_report.py"
```

The last command checks the committed tables and needs no Lean. For one
function, run

```sh
python3 tools/workload.py input.elf build/Wide.lean
python3 tools/admission.py input.elf build/Wide.lean
```
