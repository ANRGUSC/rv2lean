# What to borrow from binary analysis

## Start from the failing executables

The development split has 800 functions. Combine the best checked result
per function from the [domain study](../benchmarks/corpus/dev-domains.csv)
and the automatic rows in the [table study](../benchmarks/corpus/dispatch.csv).
At [9cdacd4](https://github.com/ANRGUSC/rv2lean/commit/9cdacd42f298e8383ae7f07e4fe7ca655abfb47a),
455 had no explicit path refusals, 128 had a restricted proof, and 217
had no automatic total summary. Open callback contracts require a proof
from a caller and are excluded.

Running the existing 2,048-byte discovery pass over the 217 misses gives
the following diagnostics. A reachable helper here means a candidate in
the syntactic call graph. It need never execute.

| Reason recorded by discovery | In entry function | Anywhere in candidate graph |
|---|---:|---:|
| Callee outside span budget | 69 | 158 |
| Unresolved indirect transfer | 8 | 30 |

A function can appear in both rows. These observations identify where
to experiment. They do not establish why every attempted proof failed.
The strongest immediate opportunity was to separate the cost of checking
code from the distance the linker placed between routines.

## Research decisions

| Source | Technique worth borrowing | Decision for RV2Lean |
|---|---|---|
| [Macaw §2.5](https://arxiv.org/html/2407.06375v1) and [discovery implementation](https://github.com/GaloisInc/macaw/blob/master/base/src/Data/Macaw/Discovery/State.hs) | Discover more code by following addresses from a worklist of known entries. | Retain the RV32 ELF reader and worklist, preserve individual addresses across gaps. Our producer still needs sized external helpers. |
| [Islaris, HOARE-INSTR](https://people.mpi-sws.org/~dreyer/papers/islaris/paper.pdf) and [Myreen on decompilation](https://www.cl.cam.ac.uk/~mom22/decompilation/fmcad12.pdf) | Reason locally at the current PC and state what code must be in memory. | Prove a finite instruction map agrees with a loaded image on successful steps. Keep the existing Lean decoder. This adds no Sail correspondence. |
| [HolBA RISC-V workflow](https://arxiv.org/abs/2503.14135) and [source](https://github.com/kth-step/HolBA) | Transfer contracts proved over an intermediate representation back to binary execution. | Reuse Flow contracts and add a transfer theorem at the image boundary. Porting HOL4's symbolic executor would duplicate the current checker. |
| [GREASE refinement](https://galoisinc.github.io/grease/refinement.html) | Refine input shapes when an attempted memory operation fails. | Next, trace the first unsatisfied address back to an argument or loaded field. Propose a region of the required size or an initialized pointer. Rerun from entry and require Lean to verify the resulting domain. |
| [Value-set analysis](https://pages.cs.wisc.edu/~bgogul/Research/Papers/cc04.html) | Track integer and address values together. | Track base, stride and offset ranges through joins and spills. Suggest table targets and stack slots. Retain actual target guards when sets are incomplete. |
| [KLEE §3.4](https://www.usenix.org/legacy/event/osdi08/tech/full_papers/cadar/cadar.pdf) and [search policies](https://github.com/klee/klee/blob/master/lib/Core/Searcher.cpp) | Prioritize states close to uncovered instructions. | Prioritize branches with uncovered successors and combine complementary successful paths. Measure reductions in explicit refusals. A second witness on an already covered branch has lower priority. |
| [s2n-bignum assurance notes](https://github.com/awslabs/s2n-bignum/blob/main/SOUNDNESS.md) | Make the association between bytes and the proof and the scope of the machine model auditable. | Compare every selected PC and word with the original ELF and expose a separate, decidable loading obligation in Lean. |

These are independently implemented ideas. The pass adds no external analysis
library, solver, imported proof, or trusted oracle.

## Using the sparse pass

From the repository root, run the regression fixture or substitute a sized
function in a linked RV32IM executable.

```sh
tests/sparse.sh
bin/rv2lean build/sparse.elf build/Example.lean --symbol remote \
  --auto --sparse --require-summary --search-steps 8192 --report build/example.json
```

1. The producer follows direct and inferred targets within one file-backed
   executable segment. It decodes distinct words in batches and leaves gaps
   alone. This preserves PC-relative arithmetic, return addresses and target
   guards. Discovery still costs time proportional to the code it visits.
2. For up to 384 discovered instructions without refusals the default proposal
   keeps the entire graph. Otherwise, or with `--focus`, it proposes the PCs
   visited by one returning probe. More than 512 selected instructions is a
   rejection. The search limit applies to proposals only.
3. Missing successors become refusal sites. The generated structured proof
   must show the accepted inputs cannot reach those sites. Inspect
   `sparse_selection.addresses`, `flow.blocked`, `witness` and
   `entryConditions`. An unselected address is never assumed to be a no-op.
4. [Sparse.lean](../RV2Lean/Sparse.lean) checks the instruction plan and
   proves correspondence for the selected machine on every state and fuel.
   A missing PC stops that machine. For an ordinary image, `transform_loaded`
   transfers a **successful return** with its result, RAM and event log under
   the entry conditions and `Sparse.Loaded image rom`. There is no claim
   that faults or exhaustion on the selection match the full image.
   The [regression](../tests/sparse.sh) discharges the loading condition
   with `Sparse.Loaded.of_check (by decide +kernel)` and tests a shifted
   base, changed instruction, missing branch and a 4 KiB gap.

Extraction from ELF and SHA-256 reporting are external. The benchmark
independently compares every selected instruction against its file bytes.
The transfer theorem quantifies over images satisfying the loading condition.
It does not prove ELF parsing or board initialization. The pass targets
aligned RV32IM, excluding compressed instructions, IDF app images and open
callback contracts. The normal dense CLI remains unchanged by default.

## Importing reached RV32IMC code

`--reached` gives the state theorem for an RV32IMC function together with the
code it can reach. It needs no `--include`, and other bytes of the segment may
be data, traps or unsupported instructions.

```sh
tests/reached.sh
bin/rv2lean build/reached.elf build/Choice.lean --symbol choose \
  --reached --state-only --report build/choice.json
```

1. The [search](../tools/reached.py) follows branches, JAL and AUIPC/JALR pairs
   through any register. For a switch it reads the bounded jump table. For any
   other register-indirect transfer it follows every code address that an
   aligned data word holds or the reached code builds. All of this is a hint.
2. [Reached.lean](../RV2Lean/Reached.lean) decodes each listed word and proves
   that the module runs like the reference machine from every state.
   `closed` checks that every direct successor is listed and that no
   JALR is left out: `transfers` names each direct pair and each indirect site.
   `C.Reached.pair` proves that a pair goes to its destination from every state.
3. An indirect JALR goes wherever its register points. The listed candidates
   are **not** a theorem about the values that occur. If the target is not in
   the listed code the run stops there with `Outcome.outside`, so a wrong or
   missing candidate can't give a false result.
4. `transfers.stops` lists reached words that trap (all-zero words, ECALL and
   the 32-bit EBREAK). The model stops there with `outside` as well and doesn't
   model the trap. The compressed `c.ebreak` is refused at import.
5. `full_correspondence` transfers a successful return to any full image that
   holds the listed words. `C.Reached.Loaded` states that premise. The SHA-256
   of the file and of the segment are comments and not part of a theorem.

The import is refused if reached code holds an unsupported instruction, if a
direct transfer leaves the executable segment (such as a call to an undefined
symbol), or if an indirect transfer has no candidate. A code address that is
computed in another way, such as a table of offsets, is not found. A run that
needs it stops.

[ReachedRun.lean](../RV2Lean/ReachedRun.lean) runs an import on concrete inputs
with array memory. `run_correct` proves the same outcome as `lifted`.

## Results and next experiments

We ran the CLI on **all 217 previous misses**. The
[per-function ledger](../benchmarks/corpus/recovery.csv) includes all failures.
The driver pins SHA-256 digests, checks the generated theorem names and
compares the packed bytes with the ELF at every original address. Each
winning module passed Lean with warnings as errors.

| Development outcomes | No explicit refusals | Additional restricted | Any automatic total | None |
|---|---:|---:|---:|---:|
| Prior results including tables | 455 | 128 | 583 | 217 |
| Added by sparse pass | 6 | 44 | 50 | |
| Cumulative best of recorded runs | 461 (57.6%) | 172 | 633 (79.1%) | 167 |

The best available theorem for each function is counted once. Earlier
successes were retained from their ledgers. This is a cumulative development
score, with no new held-out measurement or full replay of the earlier passes.
The sparse pass provides a total theorem on a nonempty domain under the
loading premise. Its state correspondence is scoped to the selected bytes.
A function can qualify with a narrow domain, even an early exit.

**37 of the 50** new selections span more than 2,048 bytes.
For example, `ZSTD_decompressBlock_deprecated` checks 253 instructions
across 50,336 bytes with 20 blocked sites. `lv_draw_mask_angle_init`
checks 318 across 3,872 bytes with no blocked site. Smaller spans can
benefit from skipping intervening code or changing the proposal. There
was no controlled ablation attributing all 50 gains to address distance.
LVGL contributes 35 gains, Zstandard six, LZ4 three, littlefs three and
Mbed TLS three. These are correspondence results, with no claim about the
correctness of the underlying algorithms.

| Remaining observation | Functions | Next experiment |
|---|---:|---|
| No returning probe | 113 | Record the first failing PC and pointer origin. Compare GREASE-style region repair against additional fixed seeds under an equal search budget. |
| Lean could not reduce the witness check | 26 | Split long layout checks into reusable, verified helper facts. Require a kernel proof for every proposed fact. |
| No accepted summary for the flow or memory pattern | 19 | Distinguish rejected memory layouts from failed progress checks and target guards. |
| Selected more than 512 instructions | 8 | Reuse callee contracts keyed by code bytes, PCs, machine model and assumptions. |
| Nested exits need a shared continuation | 1 | Generalize the existing loop rule to indexed exit destinations. |

The most important quality experiment is to revisit the **172 restricted
summaries**. Rank unexplored branches by the number of refusal sites a
new proof would remove. Try joining two complementary sets of PCs, recheck
the entry condition and preserve the prior domain with an implication
proof before claiming the contract became stronger. Report cases with
nontrivial memory updates, reached helpers and accepted application
inputs alongside function counts. A returning probe alone does not count.

### Reproduce

After [rebuilding the locked corpus](../benchmarks/corpus/README.md#rebuild),
run from the repository root.

```sh
d=benchmarks/corpus
python3 "$d/recovery.py" --diagnose
python3 "$d/recovery.py" --jobs 5
diff -u "$d/recovery.csv" "$d/build/recovery.csv"
```

The runner gives each case 90 seconds. Resource failures can vary by host.
`python3 benchmarks/corpus/recovery.py --check` checks the saved ledger
against the manifest and earlier outcomes without rerunning the proofs.
The span is the byte distance from the first selected PC to the end of
the last instruction. Steps, descriptor expressions and distinct bytes
written are probe diagnostics, not bounds on every accepted execution.
