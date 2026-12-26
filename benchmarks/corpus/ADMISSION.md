# How many realistic inputs does a certificate cover?

A closed summary is correct for every input satisfying `entryConditions`. The
[six-project study](BLIND.md) counts such summaries. It does not say how often
an input satisfies the condition. This audit estimates that, then uses the
result to build wider certificates.

[Coverage, seed 0](admission-blind.csv) · [Coverage, seed 1](admission-blind-seed1.csv) ·
[Guided comparison](workload-blind.csv) ·
Development set: [seed 0](admission-dev.csv), [seed 1](admission-dev-seed1.csv), [guided](workload-dev.csv) · [Audit](../../tools/admission.py) ·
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
needs a new frozen split. The next section reports one.

## Unseen projects: pass mark missed

A test on 200 functions from lwIP, Opus, Monocypher, TinyCBOR and Expat was
[locked](UNSEEN-PROTOCOL.md) and pushed before any lifting. Coverage rose
from 84.6% to 92.1% over 173 measured functions. That removes **48.8%** of the
uncovered share, below the pre-set mark of 50%. The 95% interval is 34% to 65%.
The six-project and development sets gave 74% and 60%, so expect about half on
new projects. TinyCBOR holds 72% of what remains uncovered. See the
[full results](UNSEEN-RESULTS.md).

## Later: joined certificates

Both theorems are now [joined into one](WIDER.md) that keeps the adaptive domain.
On the same disclosed sets it covers nearly all sampled inputs. That is again a
development result, and a new unseen set has not been scored.

## Development set, all 800 functions

The same settings were then applied to the whole
[development manifest](dev.jsonl).

| Adaptive → with guided | Functions | Inputs covered | Path-weighted | Fully covered | Below half |
|---|---:|---:|---:|---:|---:|
| Seed 0 | 665 | 83.6% → **93.4%** | 75.5% → **87.7%** | 414 → 489 | 97 → 38 |
| Seed 1 | 660 | 83.6% → **93.7%** | 76.0% → **88.4%** | 416 → 491 | 94 → 38 |
| Restricted only, seed 0 | 211 | 64.0% → **84.5%** | 48.4% → **73.6%** | 62 → 105 | 72 → 30 |

- **Not measured:** 135 of the 800 at seed 0. For 108 of them, 62 from LVGL, no
  sampled input returned cleanly. Another 22 had no adaptive certificate, two
  reached the evaluation limit and three failed in the audit.
- **Guided certificates:** 227 were reported built, and all were reported to
  match their ELF bytes and use standard axioms only. The
  [table](workload-dev.csv) has 224. Four further functions have an `error` row,
  which replaces the build result. One failed before any build, because its image
  overlaps the sampled objects. The other three failed in evaluation, which comes
  after the build, and account for the difference if their builds succeeded. The
  table does not record that. Three of the 224 belong to functions without an
  adaptive certificate. Each covers a single sampled path and adds nothing to
  closed counts.
- **Dropped at seed 1:** `psa_export_key_internal` and
  `psa_driver_wrapper_export_key` from Mbed TLS were measured at seed 1, each on
  one input that its adaptive certificate admits. The guided comparison then hit
  the evaluator's recursion limit on both, so they are left out. That is why the
  seed 1 row has 660 functions and [its table](admission-dev-seed1.csv) has 662
  measured. At seed 0 they are two of the three that failed in the audit.
- **Weaker alone:** ten guided certificates admit fewer inputs than the adaptive
  one. `ZSTD_CCtxParams_init_advanced` drops from 188 to 25 of 200. Keep both.
- **Cause:** at seed 1, 53.8 of 58.7 functions of loss at refused paths come
  from the producer's own narrowing, and 0.1 from unresolved indirect calls.
- **Controls:** none of the 12,843 faulting or null-transfer states at seed 0, or
  13,667 at seed 1, was admitted by an adaptive certificate. None of those
  rechecked with guided certificates was admitted either.
- **Emulator:** 3,310 runs on 799 development images matched QEMU. The remaining
  image is too large for the sampled memory layout.
- **Build:** entry bytes match the manifest for 786 of the 800 functions.
- **Procedure:** the run was split into batches. Three functions affected by a
  memory shortage were rerun alone. No setting changed between batches.

The adaptive producer is unchanged, so its closed counts cannot change here.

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
- **What the null-transfer control misses.** The emulator starts with `ra = 0`
  and counts every `ret` that reaches address 0 as a clean return. It flags a
  jump to 0 only through another instruction. So it cannot see `mv ra, a1; ret`
  with `a1 = 0`, the case described below. The QEMU replay can, because its stub
  supplies a nonzero return address, but it runs only a sample of the inputs.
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
that the control flags, and compilers are unlikely to emit that program.

[`EveryCaller`](../../RV2Lean/Caller.lean) is a stronger statement that requires
a return to every aligned address outside the program. [Lean proves](../../tests/EveryCaller.lean)
that it rejects both programs and holds for two compiled C functions. The
certificates counted here do not have that form. The generator can now
[require it](../../docs/contracts.md#returning-to-every-caller). The audit's emulator now
starts with a nonzero return address, so it reports `mv ra, a1; ret` with `a1 = 0`
as a null transfer. The tables above were made before that change. See
[issue 20](https://github.com/ANRGUSC/rv2lean/issues/20).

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
python3 "$d/workload_report.py" dev
```

For the development set, build with [build_dev.py](build_dev.py) and pass
`--manifest dev`. The last two commands check the committed tables and need no Lean. For one
function, run

```sh
python3 tools/workload.py input.elf build/Wide.lean
python3 tools/admission.py input.elf build/Wide.lean
```
