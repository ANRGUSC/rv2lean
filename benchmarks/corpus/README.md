# RV32IM function benchmarks

The [input coverage audit](ADMISSION.md) measures how many sampled inputs each six-project certificate admits, and builds wider ones. [Joined certificates](WIDER.md) keep the earlier domain and cover nearly all sampled inputs on three disclosed sets, a development result.

The [prospective six-project evaluation](BLIND.md) and [post-disclosure experiments](ADVANCES.md) report separate scores, callback instances, memory failures and paired performance measurements.

The [strict extension study](BROADEN.md) reconstructs prior domains by digest and proves inclusion, strictness, totality and memory framing for successful extensions. Run `python benchmarks/corpus/advances_report.py` to check the ledgers.

The [original held-out set replay](HELDOUT.md) evaluates the final development implementation on all 200 locked test ELFs, with separate adaptive budgets, conditional results, nonvacuity checks and per-stage measurements.

The [callback and layout study](COMPOSITION.md) revisits the last 17 development cases. It separates proofs on the original binaries from conditional callers with checked external implementations. See the [per-function measurements](composition.csv) and [stage measurements](composition-stages.csv).

The [paired performance and recovery study](SPEED.md) reports the fresh 800-function comparison, development-only follow-ups, ablations and historical coverage. [Rebuild only the 800 locked development images](build_dev.py).

[Failure analysis and memory retries](DIAGNOSIS.md) account for all 84 prior misses and 12 new restricted summaries.

The [adaptive budget experiment](ADAPTIVE.md) reruns the 800 development functions. The [attempt ledger](adaptive.csv) records time, memory, proof class and failures for every stage.

The [sparse recovery study](../../docs/binary-analysis.md) reports all [217 development retries](recovery.csv), including 50 additional checked summaries.

See the [indirect-call and switch-table study](DISPATCH.md) for the conditional callback results, six-arm Zstandard proof and symbol-index measurements.

The [domain exploration study](DOMAINS.md) adds [200 fresh functions](fresh.jsonl) from five more projects. It reports ordinary and restricted proofs separately. See the [development results](dev-domains.csv), [fresh results](fresh-domains.csv) and [independent Mbed TLS proof](Zeroize.lean.in).

## Original 1,000 functions across 14 C projects

[Development manifest](dev.jsonl) · [Held-out manifest](test.jsonl) · [Source revisions](projects.json) · [Experiment protocol](PROTOCOL.md)

[Contract pass and LVGL proof](CONTRACTS.md) · [Frozen results](RESULTS.md) · [All 800 development outcomes](dev-results.csv) · [All 200 held-out outcomes](test-results.csv)

Each row identifies one global function built from a pinned upstream translation unit. Rebuild the data to get the ELF at `build/<project>/images/<symbol>.elf`. The two JSONL files are independent of RV2Lean's success or failure. A row includes the source path, symbol, entry address, byte count and three SHA-256 digests. `obj` hashes the prelink body, `code` hashes the linked entry bytes and `sha256` hashes the complete ELF. Upstream sources and binary objects stay in the local build directory under their respective licenses.

| Development project | Functions | Held-out project | Functions |
|---|---:|---|---:|
| LVGL | 240 | FreeType | 43 |
| Mbed TLS | 240 | U8g2 | 42 |
| Zstandard | 122 | libpng | 42 |
| Lua | 82 | zlib | 38 |
| LZ4 | 39 | LibTomMath | 35 |
| nanopb | 26 | | |
| cJSON | 25 | | |
| LibYAML | 14 | | |
| littlefs | 12 | | |
| **Total** | **800** | **Total** | **200** |

The [builder](build.py) compiles library sources with Clang 19 at `-Os` for RV32IM, soft-float ILP32. Each entry gets its own statically linked, section-garbage-collected ELF. This is a function benchmark. There is no board startup, emulator harness or claim that an entry is a complete application. The linker can pull in support routines from Picolibc or libgcc. These routines can recur as callees across projects. The sampling check applies to entry functions, not to the entire call graph.

The population is restricted to small globally visible C functions with 4–64 instructions and a closed static link without TLS. Some projects contribute many more candidates than others. The manifests exclude repeated entry names and identical code digests, but similar source idioms and compiler patterns can remain. The study does not measure Rust, GCC, RV32IMC, full firmware or numerical correctness.

## Rebuild

Use Debian 13 x86-64, Git, the repository's Lean toolchain and Python environment. The reference build used Clang, LLVM and LLD 1:19.1.7-3+b1, gcc-riscv64-unknown-elf 14.2.0+19 and picolibc-riscv64-unknown-elf 1.8.10-2. The cross-GCC package supplies libgcc. From the repository root run

```sh
apt-get install clang-19 lld-19 llvm-19 gcc-riscv64-unknown-elf picolibc-riscv64-unknown-elf
python3 -m pip install -r requirements.txt
python3 benchmarks/corpus/check.py --data-only
python3 benchmarks/corpus/build.py
```

The initial run fetches the locked revisions. Set `PICO` if the cross-library root differs from `/usr/lib/picolibc/riscv64-unknown-elf`. Set `JOBS` to limit compilation parallelism. The builder stops on drift. The split algorithm takes projects in round-robin order after deterministic hashing, skips duplicates globally, and never consults lift results. The sample is not stratified by proof difficulty.

To export the exact linked entry bytes locally, run the following commands after building.

```sh
python3 benchmarks/corpus/artifacts.py dev
python3 benchmarks/corpus/artifacts.py test
```

The files `build/dev-bytes.jsonl` and `build/test-bytes.jsonl` under this directory include each manifest row and an `entry_hex` field. After reproducing both runs below, add `--audit` to each export command to compare the generated Lean images of every successful lift with the ELF. The audit checks the entire selected instruction range, including any additional callees.

## Reproduce the frozen comparison

The current contract pass uses additional proof rules. To rerun the original comparison, use a checkout of [the first published results](https://github.com/ANRGUSC/rv2lean/tree/5f6087645e4bf9cf5423688aa8a4c1e9e3127d62) for the entire build and evaluation below. For the newer development-only run use [the contract experiment](CONTRACTS.md).

Create a separate checkout for the baseline and run the paired commands. The evaluation script uses the ordinary CLI and saves generated Lean, JSON and logs alongside the score files. The only candidate-specific option is `--auto`. Durations, memory failures and timeouts depend on the host. Use the same worker count for both sides of a new comparison.

```sh
git worktree add --detach ../rv2lean-baseline e90fedc26da5c39cd0aa570467037e9d5ebced3c
d=benchmarks/corpus
for split in dev test; do
  python3 "$d/run.py" "$split" base --root ../rv2lean-baseline
  python3 "$d/run.py" "$split" candidate --auto
done
```

`check.py --split dev --pair BASE/scores.json CANDIDATE/scores.json` records paired results in `dev-results.csv`. The corresponding command with `--split test` records held-out scores. These commands replace the respective CSV, so use a scratch checkout for new comparisons. Run `python3 benchmarks/corpus/check.py` to audit both published tables. Errors and timeouts never count as lifts.

## What the first automatic mode proves

For example, after building the corpus run

```sh
d=benchmarks/corpus/build
bin/rv2lean "$d/lvgl/images/lv_disp_get_layer_top.elf" "$d/Display.lean" \
  --symbol lv_disp_get_layer_top --auto --require-summary --report "$d/Display.json"
```

The caller can fetch a default display through a direct call. The old symbol boundary excludes that helper. The new mode discovers it, includes the intervening bytes, and checks the expanded span. The generated `entryConditions` depend on the link register, argument registers, stack pointer and available RAM. The abstract checker tracks stores and register spills. If it needs an unknown memory value to resolve an address or branch it can decline that input. For instance, a proof for a non-null display can leave the default-display path outside the domain.

The automatically generated `domain_inhabited` proves that some input satisfies the conditions. The `transform_correct` theorem holds for every satisfying input. The probe used for nonemptiness has a zero return link, 1 MiB RAM, stack at the top and arguments [256, 768, 8, 4, 2, 1, 3, 5]. This is a machine-level witness. It does not show that the witness is meaningful under a library's source API. Existing scalar, read-only, array, call and acyclic transform summaries retain their own preconditions.
