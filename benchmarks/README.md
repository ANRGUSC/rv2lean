# Compiler probes

This is a new, focused regression suite assembled from the six example functions and eleven extensions motivated by the review. A separate reviewer's probe archive was unavailable. Each entry is one function linked as a standalone RV32IM ELF. The same 17 names run through all three compilers. The named functions target comparable operations, with language-specific handling of division by zero and overflow. No source-language equivalence follows from the scores.

| Compiler | Baseline total | State only | Rejected | Current total | State only | Rejected |
|---|---:|---:|---:|---:|---:|---:|
| Clang 19.1.7 | 7 | 9 | 1 | 16 | 0 | 1 |
| GCC 14.2.0 | 3 | 13 | 1 | 16 | 0 | 1 |
| rustc 1.85.0 | 5 | 9 | 3 | 16 | 0 | 1 |
| All | 15 | 31 | 5 | 48 | 0 | 3 |

[Baseline](baseline.json) uses [05a4443](https://github.com/ANRGUSC/rv2lean/commit/05a44436d5ba21696af9a9f43b42f07e03b777b9). [Current results](results.json) include each ELF digest and rejection diagnostic. Across the two runs, each compiler/function pair has identical SHA-256. The selection is intentionally small and targeted. It estimates coverage of these probes only.

- **Total** requires Lean to accept a generated return theorem under its explicit preconditions. These can include valid reads or a writable stack slot.
- **State only** requires checked execution correspondence for all state inputs and step budgets.
- **Rejected** means a producer diagnostic, including unsupported transfers. A broken proof, missing tool or timeout fails the run.

Install the [CI toolchains](../.github/workflows/check.yml) on Debian 13 and run `python3 benchmarks/run.py`. This checks results including hashes against the manifest. Inspect `build/probes` for the ELFs, certificates and logs. To reproduce the baseline, check out that revision in a separate directory, run `lake build RV2Lean.Total` there, then pass `--root /path/to/checkout --write build/reproduced.json` to the current driver. For an intentional update, run `python3 benchmarks/run.py --write benchmarks/results.json` and review the diff before committing. GCC here is Debian's bare-metal RISC-V cross compiler targeting RV32 ILP32. Espressif's GCC distribution can generate different code.

Run `benchmarks/nested.sh` after the matrix to check [the cross-compiler proof](Nested.lean). Clang rotates the outer loop, GCC includes a separate zero-trip path and rustc maintains an additional decreasing counter. The application theorem covers all three functions, all input words and both loop counts, including zero. The three rejections in the current table are the same indirect-call test compiled three ways.

The [Espressif component suite](esp32/) is a separate check of generality. Its two compilers, source distribution and entry assumptions differ from this controlled suite. Report the two tables separately.
