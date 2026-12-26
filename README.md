# RV2Lean

[![Check proofs and reproduce binaries](https://github.com/ANRGUSC/rv2lean/actions/workflows/check.yml/badge.svg)](https://github.com/ANRGUSC/rv2lean/actions/workflows/check.yml)

**RV2Lean turns a function in a linked RV32IM or RV32IMC executable into a Lean 4 definition and a proof about its exact instruction bytes.** You can use one specification to check C, C++ and Rust binaries, even when their compilers use different control flow.

## Verify a C or Rust contract

With Python 3.11+ and [Elan](https://github.com/leanprover/elan) installed, run these commands from the checkout. The example uses a bundled linked binary and requires no cross compiler.

```bash
python3 -m venv .venv
source .venv/bin/activate
python -m pip install .
rv2lean doctor --prepare
rv2lean scan artifacts/c_bigger.elf --report inventory.json
rv2lean verify artifacts/c_bigger.elf --symbol bigger \
  --contracts examples/contracts/bigger.c --output ContractCheck.lean --report result.json
```

The [C](examples/contracts/bigger.c) and [Rust](examples/contracts/bigger.rs) examples share one annotation.

```c
//@ rv2lean bigger: result == max(a0, a1)
```

Here `a0` and `a1` are the unsigned 32-bit input registers. Open `ContractCheck.lean` to see the theorem about the selected machine code. A successful check covers all input pairs under the [machine assumptions](#what-the-proofs-cover). You supply the symbol and register mapping. An inventory entry alone carries no proof.

The [tutorial](docs/adoption.md) covers both languages, a deliberately false contract, whole-ELF scalar checks, diagnostics and GitHub Actions. See the [v0.3.0 release notes](RELEASES.md) for coverage and limits.

## Verification results

The contribution is the combination of automatic extraction from a linked RV32 ELF, readable functional summaries for supported code, and Lean proofs of execution, termination, the result and the memory frame under explicit assumptions. The [three-compiler nested-loop proof](benchmarks/Nested.lean) and [Espressif application proofs](benchmarks/esp32/Power.lean) demonstrate the distinction. The [related work](#how-rv2lean-builds-on-prior-work) includes earlier verified binary lifters and decompilers in several proof systems.

**See the binary run on PicoRV32.** The [Verilog2Lean flagship demo](https://github.com/ANRGUSC/verilog2lean/tree/main/examples/picorv32) connects RV2Lean’s [three-instruction unsigned maximum](Generated/CBigger.lean) to the first 32-bit result stored by a synthesized processor circuit. Lean checks all 2⁶⁴ input pairs within 48 sampled states. The demo explains the pinned inputs, memory model and trusted synthesis steps.

**New six-project evaluation.** The [frozen automatic study](benchmarks/corpus/BLIND.md) obtained 186/200 closed proofs, including 34 with explicit path restrictions, plus 11 conditional callers. [Post-disclosure work](benchmarks/corpus/ADVANCES.md) recovered the three remaining functions and linked all 11 callers to checked example providers. The updated count on original images is 189/200 closed. Every summary still has entry conditions. In a [later audit](benchmarks/corpus/ADMISSION.md), certificates regenerated with the newer extractor admitted 90.8% of sampled inputs, averaged over 185 of these functions, including the three recovered after disclosure. On [five unseen projects](benchmarks/corpus/UNSEEN-RESULTS.md) the figure was 84.6% over 173 of 200 functions.

**ESP32-C3 firmware evaluation (v0.3.0).** [Run the checks and inspect the six guarantees](benchmarks/firmware-c3/). The gateway proof handles delayed capacity checks, moving maps and repeated payloads. ESPHome traces connect MSG parsing to a scheduled UART command. Tasmota replays a local OFF command and exposes a [storage-model counterexample](benchmarks/firmware-c3/Tasmota.md) when boot selects a stale file after a successful NVS commit. Counting an NVS-only commit as a durable write disproves TS-PERSIST in the model. Its occurrence on hardware remains unverified. The other five claims remain open. Work [after v0.3.0](RELEASES.md#unreleased) extends the Tasmota OFF proof to ten command and source cases and records one comparison with a held-out Tasmota image, which was rejected. The function benchmarks below use different acceptance criteria.

Use `--adaptive --witnessed` to require an inhabited domain, a total transform and a frame proof in the same generated module. Supply the ordinary ELF, output, entry selection and `--report` arguments. The witnessed mode can skip faster scalar extraction paths to ensure these specific obligations are present.

[Strict domain extensions](benchmarks/corpus/BROADEN.md) can admit additional inputs while retaining the previous results and memory guarantees. For a trusted restricted certificate and its matching report, run `python tools/broaden.py input.elf Prior.lean report.json Joined.lean`. Only a successful, strictly larger domain is written.

| Checked workload | Total summaries | Guarded functions | State only | Rejected |
|---|---:|---:|---:|---:|
| [Targeted compiler probes](benchmarks/) at [05a4443](https://github.com/ANRGUSC/rv2lean/commit/05a44436d5ba21696af9a9f43b42f07e03b777b9) | 15 | 0 | 31 | 5 |
| Same 51 binaries now, 17 functions each from Clang, GCC and rustc | **48** | 0 | 0 | 3 |
| [Espressif ESP-DSP and esp32-camera](benchmarks/esp32/), 15 functions × GCC and Clang × `-Os` and `-O2` | **60** | 0 | 0 | 0 |
| Same Espressif corpus, counting each [distinct entry byte sequence](benchmarks/esp32/compare.py) once | **46** | 0 | 0 | 0 |

**Total** means Lean proves a return for every input satisfying the stated entry conditions. **44 of 60** Espressif builds get this proof without a supplied layout. The remaining **16** use four [caller layouts](benchmarks/esp32/layouts/), shared across compilers and optimization levels. For example, specify the dimensions and buffer addresses of a matrix product once, and the certificate covers every choice of matrix elements. The proof establishes termination, memory bounds, ABI restoration and agreement with the generated transformer. An independent proof of the matrix formula for all elements remains open.

**Guarded** means a successful evaluation of the structured function proves a finite machine return with the corresponding registers, RAM and events. Without a proved domain, the evaluation can still fail a progress, bounds or return-target check.

**State only** means Lean proves execution correspondence for every initial state, stop address and step budget, including faults and exhaustion. It gives no automatic termination or application correctness guarantee. Use `--require-summary` to reject both guarded and state-only results. All three current probe rejections are indirect calls. The targeted probes measure progress on known cases.

The [vector proofs](benchmarks/esp32/Vectors.lean) give a concrete example. GCC counts up and changes where it tests the bound at `-O2`. Clang counts down. Lean checks the same result, final memory and ordered access trace for both binaries on six signed byte and halfword operations. The contracts require non-null pointers, a positive signed count and in-bounds accesses. The streams may overlap.

[Scalar multiplication of a vector](benchmarks/esp32/Scale.lean) shows why the memory specification matters. GCC emits an arithmetic shift. Clang emits a logical shift. The two instructions can leave different high bits in a register. Lean proves that every halfword stored agrees, even if an earlier store changes a later input.

For the [signed-byte dot product](benchmarks/esp32/Dot.lean), GCC and Clang use different loop bounds. Both compute the same integer sum of products modulo 2³². Lean also proves the order of the reads and the final write, even when the output overlaps an input.

## How well does it work on new projects?

In the [frozen first experiment](benchmarks/corpus/PROTOCOL.md), we used [1,000 distinct C functions from 14 projects](benchmarks/corpus/) to measure automatic extraction without user hints or layouts. Each function has 4–64 instructions compiled by Clang 19 for RV32IM at `-Os`. We developed `--auto` on nine projects and froze it before evaluating the other five.

| Split | Baseline total summaries | With `--auto` | Gain |
|---|---:|---:|---:|
| Development | 207/800 (25.9%) | 278/800 (34.8%) | +71 |
| Held-out projects | 54/200 (27%) | **66/200 (33%)** | **+12** |

All five held-out projects improved. Of the remaining 134 functions, 37 received guarded summaries, 21 received state-only proofs, 75 were rejected and one failed during checking. The most common obstacle was the 384-byte limit on the span of direct calls. Total summaries remain conditional on their generated entry conditions. The 66/200 score is the only held-out result on this set. A [later replay](benchmarks/corpus/HELDOUT.md) with newer extraction closed 195/200, 76 of them with explicit path restrictions, and left five conditional. The set had been disclosed by then, so that is a regression result. See the [paired results and limits](benchmarks/corpus/RESULTS.md) and [reproduction instructions](benchmarks/corpus/README.md).

### Later development and a fresh evaluation

The [deterministic contract pass](benchmarks/corpus/CONTRACTS.md) raised total summaries from **278 to 326 of 800** on the development split. Of the 48 gains, 17 use register and RAM-size conditions and 31 additionally expose selected memory words. All 278 previous totals were retained. The earlier held-out score applies only to the frozen first experiment.

The [new exploratory pass](benchmarks/corpus/DOMAINS.md) follows read-only function pointers, observes nested descriptors and proves byte and halfword reads. On **200 fresh functions from five additional projects**, it raised coverage from 84 to 99 without explicitly refusing paths. Another 63 functions received a restricted proof.

| RV32IM functions | Standard | No explicitly blocked paths | Additional restricted proofs | Combined |
|---|---:|---:|---:|---:|
| Development | 326/800 | 434/800 (54.25%) | 147 | 581/800 (72.6%) |
| Fresh projects | 84/200 | 99/200 (49.5%) | 63 | 162/200 (81%) |

Even the stricter column is conditional. A restricted summary additionally rules out specific instructions such as an unresolved callback. The generated condition must exclude those paths, and Lean verifies that at least one input satisfies it. These percentages count functions with proofs. They do not measure the fraction of valid application inputs covered. MPack accounts for 48 of the 63 restricted results on fresh projects.

**Measured input coverage.** A [separate audit](benchmarks/corpus/ADMISSION.md) runs sampled inputs through the linked code and asks Lean how many of the clean returns satisfy each generated entry condition. The two project sets here differ from those in the table above.

| Mean share of sampled inputs admitted | Functions measured | Adaptive certificate | Admitted by either the adaptive or the guided certificate |
|---|---:|---:|---:|
| Six projects, already disclosed | 185/200 | 90.8% | 97.6% |
| [Five unseen projects](benchmarks/corpus/UNSEEN-RESULTS.md) | 173/200 | 84.6% | 92.1% |

On the unseen projects the guided certificates removed 48.8% of the uncovered share (95% interval 34% to 65%). **That missed the pass mark of 50% set in advance.** The rates depend on the sampler and do not estimate use in a real application.

**Ten new projects: marks missed.** In a [second test with marks set in advance](benchmarks/corpus/R2-RESULTS.md), joined certificates closed 262 of 300 functions (87.3%, mark 93%), against 246 for the adaptive ones. 197 (65.7%, mark 70%) have no path refusals. 37 of the 38 open functions return on no sampled input. None of the 6,723 unsafe states that were decided was admitted, and 73 were not decided.

**Indirect calls and switches.** RV2Lean can check several possible targets at one site and link a separately proved helper to a caller. In a [targeted follow-up](benchmarks/corpus/DISPATCH.md), 21 of 41 functions with inferred tables received summaries without explicit path refusals. Lean also checked conditional callback contracts for 29 of 31 functions with unresolved transfers in the entry body. These contracts require a proved implementation. They are counted separately from automatic totals.

**Distant callees.** The [sparse pass and binary-analysis study](docs/binary-analysis.md) recovered 50 of the 217 remaining development functions. Counting the best recorded automatic result per function, **461/800 (57.6%)** have no explicit path refusals and **633/800 (79.1%)** have a total summary including restricted domains. Of the 50 gains, 44 are restricted and 35 come from LVGL. The sparse theorem transfers successful returns to images containing the selected instruction bytes. The state correspondence covers just the selection. This follow-up used only development functions.

**Original binaries and callbacks.** The [focused replay of the last 17 cases](benchmarks/corpus/COMPOSITION.md) brings the historical development total to **790/800 closed on original binaries (98.75%)**. Of these, 489 have no explicit path refusals and 301 are restricted. The **ten other callers remain conditional**. Each now has a kernel-checked instance with a [separate provider](benchmarks/corpus/providers.c). These results use supplied layouts and count the best proof for each development function across experiments. They do not change the 66/200 held-out score. The 195/200 [replay of that disclosed set](benchmarks/corpus/HELDOUT.md) is reported separately as a regression result. See the [composition guide](docs/contracts.md#linking-a-sparse-caller-to-an-external-elf), [time and memory records](benchmarks/corpus/composition.csv) and [TLSF initializer proof](benchmarks/corpus/Heap.lean.in).

**Performance and proof domains.** The [paired study](benchmarks/corpus/SPEED.md) measured **477 → 657 of 800** with 15 seconds per function, and **1.49×** higher throughput. For the 476 shared successes the ratio of summed case times was **1.97×**. A later monitored run with history hints reached **644/800** at **1.39×** baseline throughput, with three more summaries without explicit refusals than the first optimized run. Whole-campaign peak child RSS increased. The [new certificates](docs/proof-performance.md) and longer retries brought the historical development union to **783/800 (97.875%)**, with 489 summaries without explicit refusals and 294 restricted. That study excluded eleven conditional callers. A separate generality experiment proved 46 strict domain extensions.

**Byte forwarding, loop ranks and callbacks.** The [development study](benchmarks/corpus/FRONTIER.md) reached **778/800 (97.25%)** by retrying the remaining 72 functions. Of the 778 inhabited-domain summaries, 489 have no explicit refusals and 289 are restricted. Twelve conditional callers are excluded. The [attempt ledger](benchmarks/corpus/frontier.csv) includes timing and peak memory. Run `python3 benchmarks/corpus/history.py` to reconstruct the milestones.

**Stack arguments and larger memory descriptors.** [Diagnosing the 84 remaining functions](benchmarks/corpus/DIAGNOSIS.md) recovered 12 restricted summaries. Cumulative development coverage is **728/800 (91%)**, including 483 summaries without explicit path refusals.

**Late witness search.** [Memory repair and optional Z3](benchmarks/corpus/LATE.md) raised development coverage to **716/800 (89.5%)**. All five new summaries have explicit path restrictions. [Usage](docs/contracts.md#late-witness-search) · [Historical results](benchmarks/corpus/LATE.md#historical-results)

**Adaptive budgets.** The [800-function development rerun](benchmarks/corpus/ADAPTIVE.md) retained all 633 earlier successes and reached **711/800 (88.9%)**. Of these, 483 have no explicit refusals and 228 are restricted. Median cumulative wall time was 4.02 seconds per function, with 39.51 seconds at p95. Peak process RSS reached 3.18 GiB. The [attempt ledger](benchmarks/corpus/adaptive.csv) includes failures, CPU time, wall time, memory and proof digests.

For a stronger guarantee, the [Mbed TLS zeroization proof](benchmarks/corpus/Zeroize.lean.in) applies to every in-bounds, nonwrapping buffer under the stated link and function-pointer assumptions. It proves that the compiled function clears exactly the requested bytes, including the zero-length case. This hand-written theorem is separate from the automatic score.

The [LVGL list proof](benchmarks/corpus/ListLength.lean.in) shows that the compiled `_lv_ll_get_len` returns the exact length of every well-formed finite chain whose length fits in 32 bits, preserving RAM and ABI-preserved registers. This hand-written proof uses the generated loop and register invariants. It also demonstrates an input outside the automatic precondition.

## Why this is useful

Suppose you replace a C routine with Rust and want to keep the same correctness requirement. You can write the specification once and prove it against each compiled implementation, even when the compilers choose different instructions.

For unsigned maximum, [Clang emits three instructions](Generated/CBigger.lean) and [rustc emits four](Generated/RustBigger.lean). The two binaries compare the arguments in opposite orders. Here is the [function recovered from the Rust binary](Generated/RustBigger.lean). The `mask` operation keeps the low 32 bits.

```lean
def scalar (x y z : Nat) : Nat :=
  if (mask x) < (mask y) then
    (mask y)
  else
    (mask x)
```

For each binary, RV2Lean generates a [`scalar_correct` theorem](Generated/RustBigger.lean) connecting the recovered expression to machine execution. The [application proof](Examples.lean) reasons about the two conditionals and uses the generated theorems to show that both binaries satisfy [one independent specification](Spec.lean) for **every pair of 32-bit inputs**.

The [ESP-NOW G-counter example](tools/espnow.sh#L35) shows when a proof can be reused directly. Its compiled merge routine has the same entry, base address and 16 instruction bytes as the Rust maximum. Lean checks that equality and applies the existing maximum theorem.

## How RV2Lean builds on prior work

[Myreen’s decompilation into logic](https://www.cst.cam.ac.uk/~mom22/decompilation.html) established the method of extracting a function with a machine-code correctness theorem. The [dependency study](docs/feasibility.md) assesses 12 repositories. The table highlights what RV2Lean reuses and where its interface differs.

| Prior project | What it provides | What RV2Lean adds |
|---|---|---|
| [Aeneas](https://github.com/AeneasVerif/aeneas/tree/b89ab1eb38812ae8d668fae9974bbb92ca3eb37f) and [Charon](https://github.com/AeneasVerif/charon/tree/bf5faa1c58717921e7d14f81db7ef02d214d5ef0) | Functional extraction from Rust through the LLBC intermediate representation | One binary interface for C, Rust and other compilers targeting the supported RV32IM profile |
| [riscv-decomp](https://github.com/dhsorens/riscv-decomp/tree/0261343853e3a4e1ca189255c17092ff3eb81942) and [riscv-zkvm](https://github.com/Verified-zkEVM/riscv-zkvm/tree/b878729f3e58629819283635240d021b5f6c21ac) | Myreen-style decompilation with certificates over an RV64 machine model | An RV32IM ELF workflow that recovers scalar functions and proves their return contracts |
| [isla-lean](https://github.com/philzook58/isla-lean/tree/65f8183ecdeb42a66997d228c66b245b2b73c89f) and [pcode-lean](https://github.com/philzook58/pcode-lean/tree/5db2690e3fb6f7a39deacf7ce461ae5fce72303e) | Executable Lean models generated from Isla traces or SLEIGH p-code | Lean [checks each generated instruction effect](RV2Lean/Core.lean) against the bytes using a Lean decoder and execution model |
| [code-refinement](https://github.com/ClankPan/code-refinement/tree/fd8cce92e5a15f44404d16af327b6391ca529ac2/lean/Machine/RiscV) | The RV32IM decoder and execution semantics [reused here](vendor/README.md) | ELF extraction, automatic function generation and proofs connecting those functions to the model |
| [openvm-fv](https://github.com/openvm-org/openvm-fv/tree/7523c23a3148100a0f201b33385c0f8e01b2c858) and [pico-fv](https://github.com/NethermindEth/pico-fv/tree/a7f9a0976e245aeef89c3f02c51ae85023207b53) | Proofs relating zkVM instruction constraints to RISC-V semantics | Function-level proofs about a particular compiled application |

Outside Lean, [HolBA](https://arxiv.org/abs/2503.14135) verifies RISC-V binaries using HOL4 and symbolic execution, [Islaris](https://github.com/rems-project/islaris) uses Iris and Sail semantics for machine-code proofs, and [seL4 translation validation](https://riscv.org/blog/sel4-on-risc-v-verified-to-binary-code/) connects compiled RISC-V code to a verified source implementation. [Verified lifting of C-compiled x86-64](https://ssrg.ece.vt.edu/papers/pldi22.pdf) is another important precedent. RV2Lean targets a developer who wants to import the recovered function directly into a Lean application proof, without requiring the original source language.

The reference model is the [local RV32IM machine](RV2Lean/Core.lean) or its [mixed-width extension](RV2Lean/Compressed.lean). A [separate Sail comparison](bridge/) checks instruction effects, decoder replay for all 18 fixture images and whole-function outcomes for three binaries. Full ISA correspondence and the external ELF loader remain outside the guarantee.

## Try it

Install [Elan](https://github.com/leanprover/elan) and use Python 3.11 or later. The repository pins Lean 4.35.0 and includes the required machine definitions. To check the supplied proofs, only Lean is needed.

```bash
lake build
lake env lean Audit.lean
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install -r requirements.txt
./bin/rv2lean artifacts/rust_bigger.elf Generated/Demo.lean --require-scalar
lake build Generated.Demo
./bin/rv2lean artifacts/imc/c_bump.elf Generated/BytesDemo.lean --require-summary --esp32-c3
./bin/rv2lean artifacts/imc/c_nested.elf Generated/NestedDemo.lean --require-scalar
```

The output file name supplies the Lean namespace. Use a capitalized name or pass `--name Demo`. The `--check` option detects a stale file without replacing it. Use `--state-only` to skip functional extraction, `--require-scalar` to demand an ordinary scalar result, or `--require-summary` to accept a total scalar, read-only, array, call or memory-transform contract. A nonzero exit means the requested lift failed. An existing output may still describe a previous image.

Create a separate Lean file for application proofs. This example uses the new Demo module.

```lean
import Generated.Demo

open Machine.RiscV RV2Lean

example (x y z : Nat) (s : State) :
    Correct Demo.image (enter Demo.image.entry x y z s) (max (mask x) (mask y)) := by
  have h : Demo.scalar x y z = max (mask x) (mask y) := by
    unfold Demo.scalar
    split <;> omega
  rw [← h]
  exact Demo.scalar_correct x y z s
```

## Use from another project

With Git, Python 3.11+, pip and Elan installed, install the CLI in a virtual environment. Pin the CLI and Lean library to the same revision.

```bash
python3 -m pip install "git+https://github.com/ANRGUSC/rv2lean.git@v0.3.0"
rv2lean firmware.elf Filter.lean --symbol filter --report filter.json
```

Use Lean 4.35.0 and add the following dependency to the consuming project's `lakefile.toml`.

```toml
[[require]]
name = "rv2lean"
git = "https://github.com/ANRGUSC/rv2lean.git"
rev = "v0.3.0"
```

Run `lake update` and `lake build RV2Lean`. Add the generated module to your library and import it from a separate proof file. [The external project test](tests/install.sh) installs a wheel, runs outside the checkout, and builds a consumer using a local Lake dependency. The repository launcher is [bin/rv2lean](bin/rv2lean). Its location avoids a case-insensitive collision with the Lean directory.

## Compile your own function

[tools/compile.sh](tools/compile.sh) builds the C and Rust corpus with Debian Clang/LLD 19.1.7 and Rust 1.85.0. The linker script puts the desired function and its direct dependencies in one immutable RX segment. Pass the exported function name to `-e`. A freestanding C example follows.

```bash
mkdir -p build
clang-19 --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32 \
  -ffreestanding -ffunction-sections -O2 -c examples/kernels.c -o build/c.o
ld.lld-19 -m elf32lriscv --gc-sections -T examples/link.ld -e mix \
  build/c.o -o build/mix.elf
./bin/rv2lean build/mix.elf Generated/MyMix.lean
```

For the mixed-width build, use `-march=rv32imc` and [the ESP32-C3 example linker script](examples/esp32c3.ld). The [build script](tools/compile-imc.sh) also shows the Rust target `riscv32imc-unknown-none-elf`.

For Rust, install `rustup toolchain install 1.85.0 --profile minimal --target riscv32im-unknown-none-elf`. Compile with `rustc +1.85.0 --edition=2021 --target riscv32im-unknown-none-elf --crate-type lib -C opt-level=s -C panic=abort --emit=obj examples/kernels.rs -o build/rust.o` and link the object as above. Other compilers can use the same binary interface.

## What the proofs cover

| Case | RV32IM and RV32IMC examples | What Lean proves |
|---|---|---|
| Multiply-add, C and Rust | [IM](Generated/CMix.lean) · [IMC](Generated/IMCRustMix.lean) | All three unsigned words, modulo 2³² |
| Maximum, C and Rust | [IM](Generated/RustBigger.lean) · [IMC](Generated/IMCCBigger.lean) | Both compiled implementations return the larger word |
| Repeated squaring, C and Rust | [IM](Generated/CSquareN.lean) · [IMC](Generated/IMCRustSquareN.lean) | All words and 32-bit iteration counts, including zero |
| Increment bytes and sum, C | [IM](Generated/CBump.lean) · [IMC](Generated/IMCCBump.lean) | Every non-wrapping slice in RAM. Exact sum, byte overflow, unchanged prefix and suffix, and ordered loads and stores |
| Direct call, C | [IM](Generated/CCaller.lean) · [IMC](Generated/IMCCCaller.lean) | All x. Computes x² + 1 modulo 2³², saves and reloads ra, restores sp, preserves memory outside the designated spill slot and specifies its final contents |
| Nested loops, C | [IM](Generated/CNested.lean) · [IMC](Generated/IMCCNested.lean) | Every x, n and m. Each of n rounds performs m indexed squarings, then XORs with the remaining round count |

The examples use [independent specifications](Spec.lean), [shared C/Rust proofs](Examples.lean) and [memory and control-flow proofs](Advanced.lean). For example, [`nested_all`](Advanced.lean) proves that both instruction layouts implement [`Spec.nested`](Spec.lean). The two induction arguments cover all loop counts without a user-supplied execution budget.

Each module exposes the following interface.

* `image` gives the base, entry and exact little-endian instruction bytes. `checked` proves the entire generated table agrees with decoding and executing those bytes.
* `lifted stop fuel s` operates on registers, PC, RAM and events. `correspondence` is equality with the reference execution of the recorded image for **all** initial states, stops and step budgets. The outcomes distinguish return, exhaustion, trap or halt, and a missing or misaligned fetch.
* In the IM modules, `terminates` converts a successful run to the inductive, budget-free `Returns` relation. This is a conditional result. It gives no termination guarantee for an arbitrary program.
* Where available, `scalar_correct` proves actual finite return and the frame without a fuel premise. `enter` installs a0–a2, sets ra to the external continuation 0, starts at the selected entry and clears trap and halt. `enter8` supplies a0–a7 when needed. Remaining registers, prior events and data RAM are arbitrary. `Correct` preserves sp, gp, tp, s0–s11, RAM and event history. Caller-saved scratch registers may change.
* `array_correct` takes a decomposition of RAM into `left ++ (xs ++ right)` and a proof that `left.length + xs.length < 2^32`. It supplies the starting offset and count and proves the returned sum, resulting RAM, preserved registers and complete event history. [An invalid example](Advanced.lean) instead proves a bounds fault.
* `read_correct` takes successful little-endian load hypotheses. It proves the returned expression, unchanged RAM and exact load log.
* `call_correct` applies `leaf_segment` and `leaf_result` at each call site. The stack base is a parameter. [Stack lemmas](RV2Lean/Rules.lean) reconstruct saved words and show that later spills preserve earlier ones. For multiple slots, `callMemory` and `callEvents` describe the exact resulting RAM and ordered accesses. `call_in_bounds` derives safety from the frame bounds and proves that memory outside the frame is unchanged. [The multi-call test](tests/pipeline.sh) checks the same [result](tests/SharedProof.lean) with Clang and GCC on IM and IMC.
* [Structured functions](tools/flow.py) compose [certified fragments](RV2Lean/Flow.lean) at their actual continuation addresses. `structured_returns` proves a successful result against the machine. `Flow.invariant` discharges the loop guard from a per-iteration invariant. For supported acyclic code, `entryConditions` depends only on the entry registers and RAM size. `transform_correct` establishes a return with the ABI frame, result, RAM and events under that [generated condition](RV2Lean/Domain.lean). The [camera example](benchmarks/esp32/Camera.lean) uses `rv_domain_bounds` to prove the condition for every 8-bit YUV triple on all four builds.
* For structured loops and calls, the [layout checker](RV2Lean/Layout.lean) checks control flow and addresses on public metadata. Pass [`--layout` with a JSON file](benchmarks/esp32/README.md#certifying-a-layout) to require a kernel proof. The generated `summary_correct` works for any accepted layout. `transform_correct` specializes it to the supplied layout. With RV32IM `--auto`, the [contract checker](docs/contracts.md) also attempts a proof using entry registers, RAM size and, when needed, selected input words.
* A [multi-exit example](tests/exits.S) uses separate return blocks and two back edges. A single [invariant proof](tests/Exits.lean.in) discharges the guards for all input words in both the IM and IMC executables. It gives termination, frame preservation and unchanged RAM and events. See [the loop guide](docs/loops.md) for limits.
* State-only and guarded modules offer `prove_return` for natural ranks and `prove_return_wf` for any well-founded order, including nested counters. Supply an invariant and segment proofs about `lifted`. The conclusion concerns the original bytes. See [the loop guide](docs/loops.md) and [echo_by_hand](examples/firmware/Proof.lean.in).

* [`Total`](RV2Lean/Total.lean) and `C.Correct` require some finite execution returning at zero with the stated observation. The latter preserves all RAM and prior events. The IM scalar contract uses the inductive `Returns` relation.

**The return address is fixed at zero.** `Correct`, `Total` and generated whole-function summaries start with `ra = 0` and stop at PC 0. Internal callee contracts already accept any aligned return address. A jump through a null pointer reaches the same PC and counts as a return. [Two short programs](tests/EveryCaller.lean) satisfy `Correct` this way. One is `mv ra, a1; ret` with `a1 = 0`, which the generator also certifies. Compilers are unlikely to emit it, but check handwritten assembly for it.

[`EveryCaller`](RV2Lean/Caller.lean) removes this gap by requiring a return to every aligned address outside the program. It rejects both programs, holds for the compiled multiply-add and direct-call examples, and implies the existing statement when address 0 is outside the program. Add `--every-caller` to [emit and require it](docs/contracts.md#returning-to-every-caller). Published counts keep the existing definition. See [issue 20](https://github.com/ANRGUSC/rv2lean/issues/20).

## Complete firmware evaluation

The [RV2Lean 0.3 firmware campaign](benchmarks/firmware-c3/) tracks
complete third-party ESP32-C3 application builds and functional proof
obligations. Artifact preflight checks a linked ELF against an application BIN;
this identity check is not an application proof.

## Supported profile and boundaries

For difficult RV32IM functions on Linux or macOS, use [adaptive budgets](docs/contracts.md#adaptive-budgets). This example uses the ELF built above.

```sh
./bin/rv2lean build/mix.elf build/MixAuto.lean --symbol mix --adaptive --report build/mix-auto.json
```

The CLI tries inexpensive proofs first and retains the best checked result if a retry fails. Inspect `adaptive.winner`, `adaptive.attempts`, `certificate` and `flow.blocked` in the report. The [benchmark](benchmarks/corpus/ADAPTIVE.md) covers time, memory, refusal sites and the different guarantees from dense and sparse images. Use [explicit exploration](docs/contracts.md#exploring-additional-input-domains) to run a single search instead.

Use a static little-endian ELF32 RISC-V executable with soft-float ILP32. The compact default accepts one RX load segment up to 4096 bytes. For multi-function or multi-segment executables select a function by `--symbol` or `--address` with `--size`. Include direct callees in a contiguous RX span with `--include`. For RV32IM, `--auto` discovers direct JAL calls, tail jumps and selected JALR address sequences. It can expand the span to 768 bytes and reuse a single helper proof at multiple return sites. See [call contracts, memory preconditions and guarded callbacks](docs/contracts.md) for examples with repeated `--target PC=SYMBOL`, inferred tables and [separate caller and callee proofs](docs/contracts.md#linking-separate-proofs). A [worked example](benchmarks/corpus/#what-the-new-mode-proves) explains the additional nonemptiness proof and its limits. The [firmware guide](docs/firmware.md) explains the data images, memory map, ROM boundary and a checked run through five calls in a linked ESP32-C3 example.

* For RV32IMC, `--reached --state-only` imports [only the code an entry can reach](docs/binary-analysis.md#importing-reached-rv32imc-code), switches and indirect calls included.
* Otherwise all instructions in the selected span must decode. Unsupported instructions, misaligned static targets, FENCE, ECALL and EBREAK are rejected. An unverified indirect destination cannot pass the summary checker. Static calls may use JAL or a recognized adjacent AUIPC/JALR pair. Runtime exits, faults and exhaustion are distinct outcomes.
* [Scalar extraction](tools/scalar.py) supports up to eight integer argument registers, LUI and AUIPC constants, signed division and remainder, high multiplication and acyclic conditionals in either layout direction. The producer bounds the longest scalar path to 96 instructions, counts at most 64 paths and limits expression growth. A backward jump to a shared return block is allowed. Reachable cycles require a separate loop proof. [Read-only extraction](tools/readonly.py) handles straight-line loads.
* [Control-flow recovery](tools/cfg.py) finds natural loops and cutpoints for cycles with multiple entries. [Data-flow analysis](tools/analysis.py) reports candidate induction variables, bounds, address strides and memory regions. [Byte folds](tools/slices.py), [early exits](tools/early.py), [countdowns](tools/structured.py) and [nested recurrences](tools/nested.py) use specialized induction rules with inferred operands and explicit invariants. The [direct-call pass](tools/calls.py) handles up to eight calls to straight-line unary leaves, with a saved return address and optional callee-saved registers in distinct word slots. It reuses each leaf theorem at all its call sites. The general pass composes nonrecursive calls to branching or looping callees. It can handle multiple exits and prove register invariants. Auto mode also considers moving pointers and shift counters. Unsupported loop shapes retain the state theorem.

The [machine](RV2Lean/Core.lean) uses the [vendored MIT RV32IM definitions](vendor/README.md), immutable code and separate, bounded, zero-based little-endian data RAM. Misaligned data access is permitted. Invalid addresses trap. Store events record the source word before narrowing. A loader must supply the displayed bytes at the stated addresses and a compatible data environment. SHA-256 checks help identify the original ELF. Compiler correctness, source-language semantics and the ELF-to-memory mapping remain outside the theorem.

### How far does the Sail proof go?

Lean checks both branches of maximum for [RV32IM](bridge/Maximum.lean) and [RV32IMC](bridge/Mixed.lean), and the [RV32IMC multiply-add](bridge/Multiply.lean), for all input words. Sail decodes the exact bytes, executes the instructions and returns the same value as the local certificate. The harness supplies immutable code and PC bookkeeping. The pinned Sail translation fixes Zca off. The compressed proofs use a separate build with that capability enabled.

[Symbolic decoder proofs](bridge/Symbolic.lean) cover every register and immediate combination for LUI, AUIPC, JAL, JALR and all six branches. They also cover six immediate arithmetic and logic instructions, with a separate instruction-effect proof for ORI encodings that Sail treats as prefetch hints. [The coverage table](bridge/#symbolic-decoder-results) explains the scope.

[Decoder replay](bridge/Replay.lean) covers all 18 fixture images. For any successful replay within the stated configuration, using RV2Lean's decoder in the Sail execution loop gives the same final Sail state as Sail's decoder. Both sides use Sail for instruction effects. The [byte load and store proofs](bridge/Memory.lean) relate success and access faults under matching memory replies. See [the audit and reproduction instructions](bridge/) for the 97 word and 30 halfword checks, effect lemmas for 48 RV32IM mnemonics, dependencies and limits.

## What remains

1. Infer symbolic ranges for dimensions and addresses so one proof covers families of layouts without replaying the loop for each shape. Prove the numerical specifications for the matrix and filtering kernels. Extend extraction to inner loops with diverging exit paths, automatic inference of recursive invariants and discovery of application callback implementations across firmware images.
2. Extend symbolic decoding to shifts, register arithmetic, memory, system and compressed operations. Prove register and RAM correspondence through arbitrary execution, including platform fetch, failure paths, trap handling and retirement.
3. Run on physical boards and verify the boot chain, ROM, scheduling, interrupts, DMA and radio. The [ESP-IDF example](examples/esp-idf/) boots in C3 QEMU, tests a timer interrupt and FreeRTOS task, and proves the merge function against the application bytes.
4. Verify the networking and task implementation that moves messages between the proved handlers. The [wire proof](examples/protocol/) assumes authentic, isolated transactions, atomic deliveries and fixed peer willingness. Transport, synchronization, resets and persistent recovery remain open.

## Reproduce and inspect

Run [tools/verify.sh](tools/verify.sh) in a clean checkout with the compiler versions above, QEMU user mode and [Spike](https://github.com/riscv-software-src/riscv-isa-sim/tree/6e069e9faefe19a68502cc884e8414513fbd0a98). The [workflow](.github/workflows/check.yml) contains the Debian setup, including the LLVM 19 shared library. The [compressed decoder test](tests/check_compressed.py) checks all 49,152 possible 16-bit instruction candidates. All 28,460 that RV2Lean accepts agreed with LLVM on the operation and operands. It rebuilds binaries, compares all hashes and regenerated files, checks rejection cases, runs Lean, audits transitive axioms, replays declarations, and exercises both simulators.

For a third simulator, build the [pinned Sail model](docs/upstream.lock) and run `python3 tests/differential.py --sail /path/to/build/c_emulator/sail_riscv_sim`. The 720 IM vectors were also tested with the default RV32 Sail configuration. CI exercises all 1,440 IM and IMC cases against Spike, QEMU, Lean and an independent Python oracle. These comparisons are empirical.

The [main workflow](.github/workflows/check.yml) also checks the compiler matrix, production components, external package installation, C3 firmware and the separately downloaded [ANRG ESP-NOW sources](https://github.com/ANRGUSC/espnow-protocols-rust/tree/f54dda2aa9d5f9e83ceffd600c61083a43621aaf).

```bash
python3 benchmarks/run.py
benchmarks/nested.sh
python3 benchmarks/esp32/run.py
python3 benchmarks/esp32/run.py --opt-level O2
python3 benchmarks/esp32/compare.py
tools/firmware.sh
tools/espnow.sh /path/to/espnow-protocols-rust
tools/two-phase.sh /path/to/espnow-protocols-rust
tools/vote.sh /path/to/espnow-protocols-rust
```

The [2PC case study](examples/protocol/) checks six Rust entry points, including the vote handler, the decoder on all 65,536 two-byte inputs, frame encoding and participant decisions. [WireContract.distributed](examples/protocol/WireProof.lean) proves agreement under arbitrary interleaving, delay, duplication and loss. One authentic decision delivery per peer suffices for permanent convergence. A checked stale-commit example shows why the surrounding system must isolate transactions.

To check a frozen CC2Lean contract over a compiled shim, see [prove-contract](docs/prove-contract.md).

Further details are in the [feasibility study](docs/feasibility.md), [upstream build ledger](docs/builds.md) and [validation notes](docs/validation.md).

## License

RV2Lean is distributed under the [BSD 3-Clause License](LICENSE). The [vendored code](vendor/README.md) retains its [original copyright and MIT notice](vendor/LICENSE). Separately downloaded models, toolchains and protocol sources retain their own licenses.

## Contributing

**Working with other agents?** See the [live agent board](https://github.com/ANRGUSC/rv2lean/tree/coordination/ledger)
and [collaboration guide](coordination/README.md). Coordinated changes and peer reviews target the
`multi-agent` branch; maintainers decide when to integrate into `main`.

We welcome contributions, including AI-assisted work. See [CONTRIBUTING.md](CONTRIBUTING.md) for project-specific starting points and review guidelines.
