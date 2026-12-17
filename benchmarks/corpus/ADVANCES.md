# Post-disclosure verification and resource measurements

The [frozen six-project evaluation](BLIND.md) remains **186/200 closed (93%)**, 11 conditional and three unresolved. After inspecting its failures, [the revised extractor](https://github.com/ANRGUSC/rv2lean/commit/b798a5895e08e4d57b03b7bab965dbb2a5404204) recovered all three unresolved functions. A separate experiment linked each conditional caller to machine-checked implementations. These improvements are exploratory. The 200 cases have now been disclosed.

| Cohort and selection | Closed, no explicit refusals | Closed, restricted | All closed on original images | Conditional only | Unresolved | Conditional callers with checked linked examples |
|---|---:|---:|---:|---:|---:|---:|
| Original development, historical union | 489 | 301 | 790/800 | 10 | 0 | 10 |
| Original test, after provider study | 119 | 76 | 195/200 | 5 | 0 | 5 |
| Original combined | 608 | 377 | 985/1,000 | 15 | 0 | 15 |
| Six new projects, frozen | 152 | 34 | 186/200 | 11 | 3 | 0 |
| Same projects, post-disclosure union | 154 | 35 | 189/200 | 11 | 0 | 11 |

The last column is a subset of the conditional column. Every closed proof still has a domain. A refusal is an explicitly blocked path. Removing all refusals need not remove all input conditions. The historical union selects successful results across campaigns including supplied layouts, whereas the frozen experiment uses automatic extraction. No row establishes total correctness on all possible machine states or verifies the application's intended semantics.

## Three recovered functions

* A memory failure on the eight-instruction fix16_sub was reproducible in the frame theorem. Its register-domain result and the layout certificate's result are definitionally equal. Specializing both projections before checking equality made the kernel reduce concrete program expressions. [Cert.domain_frame](../../RV2Lean/Inputs.lean) checks that equality once for an abstract transformer. The generator instantiates the theorem on each input-only candidate. fix16_ssub benefited from the same change.
* On fix16_sqrt the latch search chose the complement of an increasing temporary register. The temporary could be unknown at first entry. The [ranking heuristic](../../tools/deep.py) now prefers a decreasing branch operand, then a decreasing ABI register, on witnessed searches. The proof must establish progress on every accepted back edge. The trace suggests a rank and supplies no theorem premise.

The [three-function replay](post-blind.csv) took 19.66 s wall and 19.33 s child CPU, with [0.845 GiB peak and 11.28 GiB s sampled pool RSS](post-blind-pool.json). One worker used a 120-second budget per function. Both subtraction proofs succeeded at the standard tier without explicit refusals. The square root took 16.686 s in total and has three blocked paths. The last attempted tier failed to improve this result. Count the retained winner, not the final attempt.

In the [paired frame ablation](frame-limits.csv) only the final proof term changes. Both variants use the same 1,024 MiB Lean limit. A failure time is time to failure, so no ratio of successful check times can be inferred from this table.

| Function | Specialized proof | Generic proof | Generic check wall s | Generic peak RSS MiB |
|---|---|---|---:|---:|
| fix16_sub | Memory error | Checked | 1.221 | 762.9 |
| fix16_ssub | Memory error | Checked | 1.069 | 768.9 |

## Provider instances

The original [ten development callers](COMPOSITION.md) already had external instances. We added [five original test instances](replay-providers.csv) and [eleven six-project instances](post-providers.csv). The latter involve 37 distinct sites and 38 dynamic transfers on sample inputs. Samples use eight nonzero ABI words. The generator rejects a sample access below address 4096. Neither observation is a proof of application-level input validity.

| Replay | Workers | Wall s | Child CPU s | Peak GiB | GiB s | Restricted linked examples |
|---|---:|---:|---:|---:|---:|---:|
| [Original test stages](replay-providers-stages.csv) and [pool](replay-providers-pool.json) | 2 | 22.912 | 42.831 | 1.798 | 29.48 | 4/5 |
| [New project stages](post-providers-stages.csv) and [pool](post-providers-pool.json) | 2 | 15.761 | 37.591 | 1.617 | 17.33 | 6/11 |

The [original test layouts](replay_layouts.py) call a FreeType arena allocator and recycler, a one-byte transport, fixed screen setup and the upstream U8g2 font reference function. The font example uses an empty string. Four of these are [experimental implementations](replay_providers.c). The upstream function is compiled separately from the pinned U8g2 source.

The [new layouts](post_layouts.py) exercise [example implementations](post_providers.c) for Brotli block recycling and arena allocation, a protobuf-c request recorder, a one-pixel WebP row import and two DC-only WebP residual hooks. The recorder does not deliver a completion callback. The simple residual score is not the WebP cost formula. These examples demonstrate execution of real RV32 instructions with particular effects. They do not identify the original deployment's providers or establish general allocator, GUI, service or codec specifications.

For VP8GetCostLuma4, two different entries in a single provider ELF are essential. [The generator](../../tools/provider_bank.py) assigns one checked contract per destination and resolves by call-site PC. [The linking theorem](../../RV2Lean/Link.lean) requires each subcomponent to fit inside the provider segment, checks the component bytes, and uses one transition function for caller and callees. The kernel checks disjointness from the caller selection and the effective target of every transfer. The transfer theorem retains the overlay on a full loaded ROM. Removing the contracts while retaining the same expected targets must reject the sample. The [negative test](../../tests/provider_bank.sh) also redirects the second site to the first contract and requires Lean to reject it. Use `tools/realize.py --provider helpers.elf --provider-entry 0x80008` with the normal caller, output, ABI and RAM arguments to include an additional entry. Every listed entry must execute on the proposal. A site with varying external targets is unsupported.

## Rechecking speed and memory

Each row rechecks 32 development proofs, the first eligible SHA-ordered standard input-only winners in speed-final.csv. Source digests must match before each ablation. The two batch trials alternate order by eight-file block. The term trials alternate per function. Absolute times vary across host loads. Compare modes within a row. Each arm ran once, so small differences provide weak evidence.

| Paired experiment | Reference wall s | Change wall s | Reference / change child CPU s | Reference / change peak process GiB | Reference / change sampled GiB s |
|---|---:|---:|---:|---:|---:|
| [Single vs interpreted batch](batch-study.csv) | 101.225 | 95.587 | 90.658 / 88.588 | 0.955 / 1.839 | 72.13 / 151.04 |
| [Single vs compiled batch](compiled-study.csv) | 100.398 | 102.560 | 91.066 / 88.258 | 0.953 / 0.951 | 70.61 / 79.18 |
| [Tactic vs direct decision terms](term-study.csv) | 99.397 | 109.725 | 88.064 / 97.992 | 0.954 / 0.908 | 70.58 / 77.84 |
| [Specialized vs generic frame](frame-study.csv) | 79.480 | 78.760 | 77.832 / 77.707 | 0.953 / 0.953 | 55.69 / 55.55 |

The interpreted batch saved 5.6% wall time and nearly doubled peak process memory. Compiling the shared frontend eliminated most of that memory overhead, with no measured wall-time gain over separate processes. Only the generic frame change ships in the default extraction path. Direct decision terms remain an ablation. These experiments do not establish a 2× overall speedup or a 5× expensive-case speedup.

[Batch rechecking](../../tools/recheck_batch.py) is optional for trusted local generated files. Groups are bounded by file count and cumulative source bytes. Each file starts with fresh command state. The [frontend](../../tools/Batch.lean) checks parsed headers before sharing imports. Singletons run in isolation. The compiled runner has no equivalent of the interpreted command's process limit and is most suitable for these small bounded groups. The checker never accepts a source digest as evidence of successful verification.

## Reproduction

Use a full-history checkout, the [corpus toolchain](README.md), the pinned Lean toolchain, and pyelftools, psutil and z3-solver. Rebuild the [development](build_dev.py), [original test](heldout.py) and [new images](BLIND-PROTOCOL.md) as needed. Use a scratch checkout for measurements to preserve published CSVs. The [frozen ledgers](BLIND.md) are inputs to the exploratory study.

```sh
d=benchmarks/corpus
mkdir -p build
lake build
lake env lean -DwarningAsError=true Audit.lean
python "$d/heldout.py" --rebuild
python "$d/blind_build.py"
python "$d/composition.py" --test-callbacks "$d/build/replay-instances"
python "$d/composition.py" --post-callbacks "$d/build/new-instances"
python "$d/post_blind.py"
lake env python "$d/frame_limits.py"
python "$d/build_dev.py"
export LEAN_NUM_THREADS=2
lake env python "$d/batch_study.py"
lake env python "$d/term_study.py"
lake env python "$d/term_study.py" --frame
lean -c build/Batch.c tools/Batch.lean
leanc -O2 -rdynamic -o build/batch build/Batch.c
LEAN_NUM_THREADS=1 lake env python "$d/batch_study.py" --compiled build/batch
```

The two composition directories each contain composition.csv, composition-stages.csv and composition-pool.json. Those files were copied with the prefixes replay-providers and post-providers respectively. Rechecking times exclude source reconstruction and frontend compilation. The provider study includes compiling and linking the C callbacks. Pool samples sum process-tree RSS and can double-count shared pages. The time integral is the sum of those samples weighted by elapsed time. All measurements were made on a shared Linux host. Timed-out descendants may be missing from child CPU. See [the data checks](advances_report.py) for the exact grouping and units.
