# Faster checked extraction

[Development measurements](../benchmarks/corpus/SPEED.md) separate a fixed-budget comparison from the longer recovery and generality experiments. This note explains what Lean checks and which optimizations affect search only.

## Reusing work

```sh
lake build
bin/rv2lean app.elf build/F.lean --symbol f --adaptive --report build/first.json
bin/rv2lean app.elf build/G.lean --symbol f --adaptive \
    --prior-report build/first.json --report build/second.json
```

The first run builds the libraries and resolves Lean and its import path once per adaptive invocation. A batch driver may prepare these once for the entire batch. Within a search, [fast.py](../tools/fast.py) stores discovery and selection results in a fresh private directory keyed by the complete ELF digest, entry selector, target overrides and discovery policy. Decoded RV32IM words use a bounded process-local cache. The producer handles neither trust nor disassembly authority. The generated proof validates the decoding against the selected binary in Lean. Tests compare the producer to the Lean decoder on random words and boundary cases. The compressed path retains its original decoder.

The prior report suggests a tier only when its ELF digest matches. A different entry in that ELF could still give an unhelpful suggestion. A hint never imports an earlier success. A miss or restricted success replays the ordinary decision tree while consuming the recorded outcome at the hinted tier, once. A verified candidate without explicit refusals ends the default search. Once a restricted proof exists, equally ranked variants with explicit refusals are skipped where the generator can detect them. Unblocked variants remain eligible. The coarse score does not order arbitrary predicates by implication. For genuine widening see below. Use a separate report per entry and keep the prior file for comparison.

The producer can screen layouts by evaluation. This saves work on rejected candidates. A positive screen still requires a kernel proof. Inconclusive screens with several variants can use [Retry.lean](../tools/Retry.lean). The driver checks for identical headers, starts at trust level zero and uses Lean's incremental frontend to retain unchanged command snapshots in the same process. It requires complete elaboration with warnings treated as errors. A failed driver cannot produce a verified result. The fallback uses isolated checks. No unchecked successful verdict is persisted across invocations. [Batch.lean](../tools/Batch.lean) shares imports across independent checks with fresh command state. Its memory cost makes it opt-in. Both drivers enable initialization of the Lean frontend outside the theorem library.

## Checking larger proofs

* The generator combines sequences as balanced trees. Shared lemmas for loads, stores and branches avoid repeated local proof scripts. Large sparse selections factor instruction trees into named subtrees. This also reduces the cost of manipulating a single large expression. [Flow](../tools/flow.py) and [sparse generation](../tools/sparse.py) implement these transformations.
* [parts.py](../tools/parts.py) can partition large expanded sparse proofs at complete declaration boundaries. The default target is 128,000 characters per part. Dependencies are checked in order. Each part imports only earlier checked results and ordinary libraries. Within a single candidate search the driver can reuse a contiguous prefix of successful modules. It compares the full source and a digest of each compiled artifact, invalidates the entire suffix on a mismatch and always rechecks the final witness. The compiler, flags and import path are fixed within that search. Temporary modules are private and discarded on completion. The user receives the concatenated source. A single indivisible declaration can exceed the target. To replay a large proof run `lake env python3 tools/parts.py build/Case.lean` after building the project.
* Scalar proofs move a large literal multiplier to the cheaper side of natural multiplication by a proved commutativity rewrite. This matters for division by a constant compiled to a high-half multiply. The machine semantics still use the actual operands and width.
* Lean's ordinary kernel reduction certifies the executable checker. General-purpose reflection or a faster external arithmetic backend would require a separately justified translation and soundness proof. There is no solver axiom or native decision procedure in the generated certificates.

## Loop and memory reasoning

[Fill](../RV2Lean/Fill.lean) and [Counted](../RV2Lean/Counted.lean) use proof-producing loop summaries. For a countdown with cursor `x`, stride `d` and count `k`, the invariant relates `x + d*k` to its initial value. Copy loops track a second cursor and its own bound. The proof establishes the branch outcome and strict progress on each continuing iteration. The checker requires distinct live registers where needed, sufficient memory, no wrap, positive count, access width at most stride and a matching body. Incompatible loops retain the ordinary path. The fast checker skips the iterations. The extracted function executes them, preserving ordered events and actual RAM semantics.

The generator recognizes byte, halfword and word fills, strided traversal, forward signed and unsigned copies and accumulator folds over unsigned loads. Commuting independent register updates handles two compiled copy orders. An inner counted loop can be summarized within an outer loop. This does not yet summarize an arbitrary nested loop in constant time. A fold forgets the temporary and accumulator in the abstract state, while the concrete transformer computes both. An algebraic specification of the reduction still needs a separate proof. Copies can overlap and read current RAM. Regions outside the write envelope keep their byte facts.

For unit-stride single-byte loops a prefix invariant also forwards facts inside the destination. A fill needs a known source independent of both changing registers. A copy forwards a byte only if its original source is outside the entire destination envelope. It uses the load's actual extension function and the masked low byte on store. For potentially overwritten source bytes the fact is unknown. The `stream` regression fills a buffer, copies it, reads a byte and branches to a trap on mismatch. The producer must use both summaries and show a nonempty accepting domain. When ordinary deep search finds a counted shape but its screen finds no viable layout, the driver retains the alternative for a late extended check after the usual routes.

Ordinary rank inference runs first. Only late loop searches can call [ranking.py](../tools/ranking.py) for a two-register weighted ranking. Constant and duplicate difference columns are removed. The QF_LIA query uses a 200 ms solver timeout and integer weights of magnitude at most 64. A negative weight uses an unsigned complement in the natural-valued expression. A model must validate against every sampled edge, then the generated layout proof must establish the actual progress checks. Finite samples alone establish no theorem. `--no-z3` disables optional adaptive solver routes. Current synthesis uses patterns, traces and optional Z3. No model service receives binaries or source. A useful future LLM interface would propose expressions in the same limited language, with the same validation and a measured incremental benefit.

## Linking and broader domains

```sh
bash tests/frontier.sh
python3 tools/compose.py build/frontier.elf build/Resolved.lean --symbol invoke
bash tests/reuse.sh
```

Discovery follows materialized addresses, including split immediates. Data-derived candidates are search hints. [compose.py](../tools/compose.py) can assign a unique available implementation, or accept repeated `--bind PC=SYMBOL` arguments for ambiguous sites. Each distinct helper has one checked contract. [Link](../RV2Lean/Link.lean) transports the component theorem to the common image by checking fetch agreement. The current tool requires one file-backed executable segment covering the selection and helpers. Runtime target guards survive linking. The caller also needs an inhabited accepting domain. A fabricated return, an unrelated stub, or a theorem conditional on an uninstantiated callback cannot discharge that obligation. The negative test changes the common image after generating the helper proof.

[Widen](../RV2Lean/Widen.lean) proves that a disjunction with a second certified layout contains the original domain. The generator additionally has to exhibit an input accepted by the new domain and rejected by the old one. It retains the same transformer and frame conclusion. A successful `strictly_larger` proves a strict increase in admitted inputs. It establishes neither a distribution over them nor elimination of a path refusal. The [experiment](../benchmarks/corpus/broaden.py) reports failures too.

## Design precedents and differences

| Source | Relevant technique and decision here |
|---|---|
| [riscv-decomp](https://github.com/dhsorens/riscv-decomp) | Small instruction rules and verified stepping motivate common block lemmas. RV2Lean also has to exhibit termination on its accepted domain. |
| [code-refinement](https://github.com/ClankPan/code-refinement) | Separate target semantics and higher-level refinement. Keep a binary correspondence theorem even when the checker uses a faster abstract state. |
| [openvm-fv](https://github.com/openvm-org/openvm-fv) | Distinguish constraint soundness from satisfiability. Check an explicit inhabitant independently of conditional simulation. |
| [LNSym](https://github.com/leanprover/LNSym) | Separate executable ISA modeling, symbolic reasoning and conformance checks. Decoder differential tests supplement kernel replay. |
| [ProofCert](https://github.com/facebookresearch/proofcert) | Distinct proof generation and checking, provenance and nonvacuity checks motivate the independent byte audit and strict domain witness. |
| [Leanified Hoare Logic](https://github.com/facebookresearch/leanified-hoare-logic) | Reusable rules for program structure and failure conditions motivate factoring progress, memory and execution obligations. |
| [InVeil](https://verse-lab.org/InVeil/) | Treat invariant proposals as disposable candidates. Require a separate proof of their adequacy. |
| [Theorem's zlib verification](https://theorem.dev/blog/proving-zlib/) | Specify the binary and trust boundary explicitly. A proof about lifting a routine is weaker than an end-to-end compression or API theorem. |
| [Lean REPL](https://github.com/leanprover-community/repl) and [LeanSAT](https://github.com/leanprover/leansat) | Reuse elaboration state locally. Keep automation outside the trust boundary by checking proof terms or a proved decision procedure. |

These are design influences. No third-party proof result is assumed. A development hit says nothing about unmodeled peripherals, interrupts, a C source implementation or functional correctness against a separately written application specification.
