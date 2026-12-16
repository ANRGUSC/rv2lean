# Closing the remaining development cases

**790 of 800 original development binaries have a closed proof (98.75%).** The ten other callers have conditional proofs and at least one checked external implementation each. All 800 have a result when these categories are combined. No caller is counted twice.

| Historical union | Closed without explicit refusals | Closed with restrictions | All closed on original ELF | Conditional only | Unresolved |
|---|---:|---:|---:|---:|---:|
| [Before this experiment](SPEED.md) | 489 | 294 | 783 | 11 | 6 |
| After resolving one callback internally | 489 | 295 | 784 | 10 | 6 |
| With the list and four spinbox proofs | 489 | 300 | 789 | 10 | 1 |
| With the nonempty DRBG proof | 489 | 301 | **790** | **10** | **0** |

The seven new closed results all have explicit path restrictions. Five of the ten linked examples have no explicit refusals in the caller. Five do. A guarded target test or a layout condition can still reject an input. The conditional caller results required a provider even before this experiment. The new contribution for those ten is checking concrete implementations, call effects and domain inhabitants on the composed machines.

The cohort consists of the 17 distinct development keys in [speed-probes.csv](speed-probes.csv). Their entry addresses and complete ELF digests are locked by [dev.jsonl](dev.jsonl). No evaluation case was selected or executed. The earlier [800-function study](SPEED.md) remains a separate experiment. Its best-of-campaign union supplies the preceding 783 results. Neither this focused study nor its union is a single automatic run over 800 new inputs.

The **closed** column requires the original bytes, a Lean-checked inhabitant of the input domain, total correctness for every input satisfying that predicate, the calling convention and memory frame, and transfer to a ROM with the selected bytes. **Conditional** means that the original caller additionally requires a verified callback contract on the same machine. Each of these ten cases has a concrete checked instance in an extended machine. We never add these instances to the original-ELF column. **Restricted** denotes explicit blocked paths. All categories have entry conditions, including cases without explicit refusals. These labels give no fraction of supported application inputs.

## Which code ran

The binary corpus has many independently linked functions, with application callbacks supplied at runtime. We supplied seven [freestanding C implementations](providers.c) for ten callers. These are experimental providers. Nothing identifies them as the software that the original application would have supplied. No original ELF was relinked or patched.

For example, the only function symbols in the original `luaZ_fill`, `luaM_free_` and `POOL_tryAdd` images are the respective entry functions. The original `luaF_freeproto` image also includes `luaM_free_`, which in turn needs the allocator. The effect replay follows that call all the way into a separately checked implementation. Symbol inventories help explain what was linked. They cannot establish that no alternative resolution exists.

The [separate effect replay](composition-effects.csv) checks more than a return. For each example, Lean proves that its layout is inhabited and that **every** state satisfying that particular layout has the following observable result. The general transform and frame theorems still quantify over the wider accepted input predicate.

| Original caller | Code supplying the call | Additional theorem on the example layout |
|---|---|---|
| `lv_textarea_del_char_forward` | Original UTF-8 and layout routines | Forward deletion changes the bytes `AB\0` to `B\0` |
| `lv_font_get_glyph_width` | `mono_glyph` | ASCII A has advance width 8 |
| `luaD_rawrunprotected` | `record_state` | Userdata receives the Lua state address |
| `luaM_free_` | `recycle` | Free-list head points to the released block |
| `luaE_freethread` | `recycle` | Head points to the block four bytes before the thread |
| `luaF_freeproto` | `recycle` | Head points to the prototype after eight callback invocations on the probe |
| `luaH_free` | `recycle` | Head points to the table after releasing the array |
| `luaZ_fill` | `read_chunk` | The returned byte is 97 from the proposed chunk |
| `mbedtls_cipher_setup` | `reserve_context` | Context pointer is the first arena slot at `0x8103c` |
| `mbedtls_ssl_set_timer_cb` | `set_timer` | The final delay is reset to zero |
| `POOL_tryAdd` | `count_job` | The job changes the counter from zero to one |

The table describes machine-level consequences. No C source equivalence, object validity, allocator correctness over arbitrary heaps, cryptographic security or GUI semantics are inferred. In particular the recycling example exercises the release path. It is not a general Lua allocator. The timer test exercises the setter. It does not prove behavior of the getter stored for later use.

## How the proofs work

1. [The producer](../../tools/realize.py) accepts RV32IM executable images, eight nonzero ABI arguments and optional initial bytes. It uses file-backed data as layout proposals. [Development fixtures](layouts.py) add addresses, sizes and object metadata by hand. A bounded probe records actual indirect destinations, reads, latches and candidate instruction locations. Probe steps, return values and the fast decoder are untrusted. The step limit is absent from the theorem.
2. The kernel checks every selected instruction against its original bytes and PC. The runner also independently compares emitted byte arrays against each file's RX segment and checks its SHA-256. ELF parsing and the manifest association are outside Lean. Loads and writes use the existing flat-RAM semantics. The theorem reads public words from the actual input. A development-only probe check rejects layouts that touch the first 4 KiB. This is a fixture check, separate from the quantified in-bounds theorem.
3. [The linker](../../RV2Lean/Link.lean) overlays a provider at its own address. Lean checks disjointness from the caller selection, entry alignment and effective jump targets. The provider exports a contract parameterized by the return address. The caller instantiates the contract at each call, with register and byte facts threaded across the call. The supplied implementations use address `0x80000`. The general caller theorem accepts any compatible verified resolver. The specialized theorem transfers to the provider over a full loaded caller ROM. Removing the provider contract while retaining its address causes the same witness check to reject, proved by `provider_required`.
4. When a graph induced by visited instructions creates spurious cycles, the compiler can explicitly block an unobserved branch edge even if both endpoint instructions were visited. The branch rule still proves both arms. For recursive class construction, the probe proposes a finite depth and the generator shares one contract per level. Running out of specializations is a refusal. Successful paths cannot terminate by exhausting a bound.
5. [Paged forwarding](../../RV2Lean/Paged.lean) splits memory into eight-byte pages. Writes of up to four bytes can change word reads starting three bytes before the write, so up to two pages require updates. An eight-bit radix index separates alternating 64 KiB regions first, then uses seven low page bits to split each group. This keeps many lookup-table reads separate from stack spills. The bucket functions compare full addresses and distinguish collisions, unaligned accesses, overlapping writes and unknown bytes. A dependent field ties the optional index to the plain store. The soundness proof derives the memory relation from the original byte and word rules. Ordinary short attempts retain their existing checkers.
6. Above 4,096 probe steps the new producer selects paged stores. With more than 256 sampled fields on a closed proof it groups public addresses into windows and packs the sample bytes into little-endian literals. [The window theorem](../../RV2Lean/Windows.lean) proves the fast store equal to the enumerated word layout, even for overlapping windows. The example data are used for inhabitation only. The wider domain can admit other tables and keys. The proof checks bounds, progress and returns on every admitted execution.
7. Large closed modules are split at declaration boundaries into image correspondence, a structured summary with reusable callee contracts, and input inhabitation plus the final transform. Each stage imports only modules checked earlier in the fresh directory and the built library. The reported source digest and size describe the concatenated generated Lean source before module wrappers and audit commands. The [observation theorem](../../RV2Lean/Observation.lean) transfers abstract post-state words to the memory of the actual result.

### Layouts that mattered

**LVGL.** The spinbox and list probes use a 32-bit TLSF control block at `0x5000`, populated bin heads, a 4,096-byte free block at `0x6000` and a trailing sentinel. The animation list needs its 68-byte node payload. Without that initialization the proposed layout allocated too little space for the subsequent copy. Parent links terminate, and the existing label uses static text. The proof executes the allocator and object code in the original ELF. The list example includes a display, screen, two timers and the text `A`. The earlier pilot used empty text and a partial layout with low-address reads that the flat RAM permits. That example has been replaced. The textarea case first checks an empty label and then exercises actual deletion in the effect replay with a writable buffer holding `AB`. Its in-image targets include `lv_txt_utf8_next`, `lv_txt_utf8_get_length` and `lv_font_get_glyph_dsc_fmt_txt`.

**Independent heap initialization.** A [separate wrapper](heap.c) calls `lv_tlsf_create` and `lv_tlsf_add_pool` from the same locked LVGL archive. [Lean proves](Heap.lean.in) that, on the specified register and RAM-size layout with arbitrary prior memory, execution terminates, returns the requested pool pointer `0x6004`, sets the [338 expected words](heap_layout.py) and preserves memory outside the reported writes. The postcondition covers the two null-node links, 11 bitmap words, 320 bin heads, three free-block words and two sentinel words. This same metadata supplies the heap examples. The caller proofs still take initial RAM as input. No complete application boot, object graph construction or inductive allocator invariant across arbitrary allocation sequences is claimed. This extra executable contributes zero cases to the 800.

**CTR-DRBG.** The fixture runs the ELF's own AES-256 key expansion in the untrusted probe to propose an initialized context and lookup tables, excluding transient stack scratch. The verification target remains the original update entry with one **nonzero input byte**. The driver checks the concrete public data and the structured execution against the original code. Initialization reachability, random-byte quality and conformance to a DRBG standard are outside the claim. The table loader makes no assumption that a table is mathematically correct.

## Resource accounting

| Campaign | Workers | Pool s | CPU s | Peak process GiB | Peak pool GiB | Pool GiB·s |
|---|---:|---:|---:|---:|---:|---:|
| Pilot (one failure) | 2 | 588.299 | 1282.983 | 7.344 | 7.366 | 2,114.3 |
| Main | 2 | 558.163 | 1253.503 | 4.744 | 5.933 | 1,805.4 |
| Callback effects | 1 | 193.634 | 233.451 | 3.260 | 3.282 | 336.0 |

| Main replay | Cases | Sum of case wall s | CPU s | Peak process GiB | Lean KiB |
|---|---:|---:|---:|---:|---:|
| Original ELF | 7 | 970.290 | 1219.088 | 4.744 | 10,539.5 |
| Caller with provider | 10 | 26.585 | 34.415 | 0.815 | 369.6 |
| Both groups | 17 | 996.875 | 1253.503 | 4.744 | 10,909.1 |

| Function | Program | Probe steps | Refusals | Wall s | CPU s | Peak process GiB | Lean KiB |
|---|---|---:|---:|---:|---:|---:|---:|
| `lv_list_add_text` | closed | 22,374 | 219 | 195.849 | 252.745 | 4.404 | 2,374.3 |
| `lv_spinbox_decrement` | closed | 21,341 | 162 | 138.591 | 178.147 | 3.010 | 1,706.4 |
| `lv_spinbox_set_cursor_pos` | closed | 21,389 | 164 | 148.289 | 186.226 | 3.023 | 1,733.0 |
| `lv_spinbox_set_range` | closed | 21,338 | 163 | 153.759 | 190.040 | 3.004 | 1,705.3 |
| `lv_spinbox_set_value` | closed | 21,334 | 162 | 157.333 | 204.137 | 3.027 | 1,702.4 |
| `lv_textarea_del_char_forward` | closed | 5,472 | 70 | 62.529 | 83.415 | 1.374 | 803.3 |
| `POOL_tryAdd` | linked | 12 | 0 | 1.339 | 1.602 | 0.758 | 13.6 |
| `luaD_rawrunprotected` | linked | 50 | 0 | 2.387 | 2.898 | 0.792 | 33.3 |
| `luaE_freethread` | linked | 57 | 2 | 3.268 | 4.455 | 0.782 | 43.3 |
| `luaF_freeproto` | linked | 239 | 0 | 4.231 | 5.577 | 0.815 | 58.8 |
| `luaH_free` | linked | 87 | 2 | 3.306 | 4.301 | 0.797 | 49.6 |
| `luaM_free_` | linked | 29 | 0 | 2.093 | 2.605 | 0.773 | 25.4 |
| `luaZ_fill` | linked | 28 | 0 | 1.802 | 2.266 | 0.771 | 22.1 |
| `lv_font_get_glyph_width` | linked | 67 | 5 | 2.540 | 3.462 | 0.795 | 45.6 |
| `mbedtls_cipher_setup` | linked | 306 | 3 | 2.900 | 3.757 | 0.800 | 41.0 |
| `mbedtls_ssl_set_timer_cb` | linked | 56 | 2 | 2.719 | 3.492 | 0.793 | 36.9 |
| `mbedtls_ctr_drbg_update` | closed | 29,034 | 14 | 113.940 | 124.378 | 4.744 | 514.8 |

The [case ledger](composition.csv) includes every selected caller. The ten linked probes reached 18 external calls in total. The untrusted step counts are for the proposed executions. The seven original-image proofs and ten linked proofs generated 78 axiom reports. Regenerating all 17 with the final producer gave byte-identical Lean modules and proposal metadata. The [stage ledger](composition-stages.csv) has 68 records covering provider compilation and linking when applicable, generation, and Lean processes. The [pool record](composition-pool.json) includes the concurrent driver and all its children. CPU time and largest single-process RSS come from POSIX `wait4`. Per-stage and pool process-tree RSS are sampled about every 50 ms. The sampled sum may double-count shared pages and miss short peaks. KiB-seconds approximate the area under that sum. Summed case times overlap and are distinct from elapsed pool time. The timer starts after restoring original ELF files and building the shared Lean environment. It includes proposal search, ELF checks, providers and Lean verification. Jobs run with two Lean threads, a 256 MiB thread stack setting and a 1,200-second wall limit per stage. No additional Lean heap cap is set. The AES case runs alone due to its measured memory demand.

A separate run checks [the eleven effects](composition-effects.csv) with one worker. See its [stage times](composition-effects-stages.csv) and [pool sample](composition-effects-pool.json). The replay runner requires an axiom report for each domain inhabitant, totality, loaded-ROM transfer and frame theorem, for the ten provider-removal theorems and for each additional example and effect. It rejects every dependency outside `propext`, `Classical.choice` and `Quot.sound`.

The [first effect pilot](composition-empty.csv) checked a cursor position on the empty-label example. The [original stage](composition-empty-stages.csv) and [pool](composition-empty-pool.json) measurements are preserved for comparison. The final callback replay exercises nonempty text and therefore measures a different obligation.

The [initializer](heap.json) took 12.354 s wall time and 12.395 s CPU time including compilation and linking. Its single-process peak was 1,072,676 KiB. The [stage ledger](heap-stages.csv) reports this separately. The initializer runs with one Lean thread. Its source digest includes the metadata theorem and its axiom queries.

### Diagnostics and ablation

The first nonempty deletion effect reached the default elaboration limit of 200,000 heartbeats. The totality, frame and layout theorems passed in that module. We recorded the failure of the additional effect as a failed stage. Reopening the namespace had reset a local option. We split out the post-state calculation and applied the large-proof limits within the new namespace. A separate theorem ties the checked result to the actual two-byte load.

The [exploratory attempts](composition-diagnostics.csv) include failures. The single-module, linear-store `lv_spinbox_set_value` check was killed by signal 9 after 231.212 s with 7,274,612 KiB peak RSS. Splitting the proof and using paged forwarding succeeded in 125.305 s across the three Lean stages, peaking at 3,442,928 KiB. The first timing is censored and two changes were made together.

The AES witness was killed after 100.659 s at 5,471,648 KiB under concurrent load. Even running alone it was killed after 128.444 s at 7,701,120 KiB in the [pilot](composition-pilot.csv), with a 1,200 s deadline. See the [pilot stages](composition-pilot-stages.csv) and [pool](composition-pilot-pool.json). The observations are consistent with memory pressure. No host OOM log was available to identify the cause definitively. We changed the first radix split to separate table lookups from stack spills and replaced the chained finite-register equality tests with direct natural-number comparisons, proving the same update rule. The [isolated retry](composition-drbg-stages.csv) completed the same witness in 101.341 s and 4,809,460 KiB. The successful retry used 37.5% less peak RSS than the failed isolated check had reached. The measurements cannot isolate the contribution of either change.

The [paired comparison](composition-ablation.csv) changes only the store implementation on the same 5,472-step textarea proposal with 70 explicit refusals. Both arms use freshly generated, split proofs. One worker ran the linear version first, followed by the paged version.

| Forwarding | Total wall s | Total CPU s | Witness wall s | Witness CPU s | Witness peak GiB |
|---|---:|---:|---:|---:|---:|
| linear | 45.092 | 59.153 | 13.604 | 13.654 | 1.839 |
| paged | 44.791 | 61.234 | 8.467 | 8.511 | 1.374 |

The paged witness check used 37.8% less time and 25.3% less peak RSS in this pair. Whole-case wall time differed by 0.7% and total CPU time increased by 3.5%. The image and summary stages dominated. With a single pair in a fixed order, these numbers describe this example and do not estimate a corpus-wide speedup.

The [shared decision experiment](shared_effect.py) reused the checked image and structured summary for the nonempty textarea path. It combined the layout and two-byte postcondition decisions in one conjunction, then projected both facts to their original statements. Lean checked the updated final module and its dependencies on axioms. The [paired record](shared-effect.json) shows a drop from 96.413 to 50.621 s wall time (**1.90×** for that module) and 96.396 to 50.585 s CPU time. Peak RSS was essentially unchanged at 3.26 GiB. This is a separate one-case experiment with a fixed order. Its saving is excluded from both campaign totals. Generalizing the construction to batches of postconditions is a promising way to avoid repeated execution of the same abstract program.

All experiments ran on a shared machine. The library checks, regression tests and separate initializer experiment overlapped parts of the main replay. The completed effect and ablation runs followed the main replay. The last few small checks of the intervening failed effect run overlapped the start of its retry. The two ablation arms and the shared decision check ran serially. The memory samples cover each experiment's process tree. The recorded costs exclude unrelated processes, which can still affect elapsed times. The first attempt to rerun the final campaign stopped during a workspace restart. The complete replay starts from a fresh directory and includes no partial records from that interruption.

## Reproduction

Use the [locked toolchain](README.md). These runs used Linux x86-64, an Intel Xeon Platinum 8573C, nine visible CPUs, 9.73 GiB RAM, no swap, Lean 4.35.0, Clang and LLD 19, Python 3.12.16, pyelftools 0.33 and psutil 7.2.2. Run from the repository root. The commands require fresh output directories. Omit `--rebuild` if the original development images are already available.

```sh
python3 -m pip install psutil==7.2.2
python3 benchmarks/corpus/composition.py build/composition --rebuild --jobs 2
python3 benchmarks/corpus/composition.py build/effects --effects --jobs 1
python3 benchmarks/corpus/heap.py build/heap
python3 benchmarks/corpus/composition.py build/linear --case lv_textarea_del_char_forward --jobs 1 --linear
python3 benchmarks/corpus/composition.py build/paged --case lv_textarea_del_char_forward --jobs 1
python3 benchmarks/corpus/shared_effect.py build/effects build/shared
python3 benchmarks/corpus/composition_report.py --combine build/linear build/paged > build/ablation.csv
python3 benchmarks/corpus/history.py
python3 benchmarks/corpus/composition_report.py --compare build/composition build/effects build/heap
python3 benchmarks/corpus/composition_report.py --check
bash tests/realize.sh
```

The composition command only requests the four development projects and links the 17 selected images. The effect command independently regenerates the eleven effect proofs. The history command validates the checked-in records and reconstructs coverage without invoking Lean. The report command checks the tables against the published measurements. Local replay directories are independent, so an experiment never overwrites the historical ledgers. The shell test checks a synthetic memory-indirect caller, recursive function and overlapping page updates. Three negative tests corrupt a provider byte array, redirect a callback and exceed the permitted recursive depth.

To use the same producer on a new caller, supply a separately linked RV32IM provider and seed words. The following example uses the artifacts from the shell test.

```sh
python3 tools/realize.py build/realize/submit.elf build/Example.lean \
  --provider build/realize/provider.elf --args 4096 768 8 4 2 1 3 5 \
  --word 4096=0x80000 --word 4100=8192 --word 8192=17
```

The CLI supports one external entry per invocation with arbitrarily many call sites. Internal calls use the selected ELF. Generalizing to heterogeneous external providers, synthesizing heap layouts automatically and proving initialization from boot are the next steps. For original-ELF closure, a caller parameter whose implementation is absent from the image requires either a verified internal resolution or a different, separately reported program.
