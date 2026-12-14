# Validation record

The [ELF fixtures and SHA-256 list](../artifacts/) were produced by the [IM](../tools/compile.sh) and [IMC](../tools/compile-imc.sh) build scripts with Debian Clang and LLD 19.1.7 and rustc 1.85.0 (4d91de4e4). The proof environment is Lean 4.35.0. Reproduction uses Python with pyelftools 0.33, QEMU user 10.0.13 and [Spike 6e069e9](https://github.com/riscv-software-src/riscv-isa-sim/tree/6e069e9faefe19a68502cc884e8414513fbd0a98). Run `tools/verify.sh` in a clean checkout. See [GitHub Actions](https://github.com/ANRGUSC/rv2lean/actions/workflows/check.yml) for independent CI results.

## Local results

| Check | Observation |
|---|---|
| Clean source compilation and relift | 18 ELF hashes matched. All 18 modules reproduce with a required total summary |
| Lean build | 41 jobs, including all-input C/Rust application proofs in both instruction formats |
| [Axiom gate](../Audit.lean) | 645 theorems in the audited namespaces, including auxiliary declarations. The observed transitive dependencies were propext, Quot.sound and Classical.choice |
| Declaration replay | leanchecker replayed the vendored, core, generated and application modules from their imports |
| [Instruction fixture](../tests/opcodes.S) | 45 distinct instruction forms lifted and certified together. One encoding per form. No claim of exhaustive instruction testing |
| [Compressed decoding](../tests/check_compressed.py) | All 49,152 halfwords with low bits other than 11 were presented to both decoders. All 28,460 accepted by Lean agreed with LLVM 19 on the expanded operation and operands. RV2Lean rejected 20,692. |
| [Negative tests](../tests/test_lift.py) | Malformed headers, unsupported image layouts, invalid static transfers, unrecognized words, system instructions, unsupported JALR, and invalid bytes after a return rejected. Changing a byte, a scalar multiplication or a strided sum in isolation broke the Lean proof |
| [Extraction regressions](../tests/coverage.sh) | Total absolute-difference proof with two subtractions, rejection of a stale file, and a countdown relinked at 0x2000, a multi-instruction recurrence in IM and IMC, and checks of the required summary and C3 address options |
| [Edge cases](../tests/Outcomes.lean) | Includes exact budget, exhaustion, fault priority, bad fetch, division overflow, zero divisor, signed remainder and shift masking |
| [Differential tests](../tests/differential.py) | 1,440 vectors across Python, Lean, QEMU and Spike. The earlier 720 IM cases also passed on the Sail simulator |
| [Targeted probes](../benchmarks/) | All 51 ELF digests match the original run. 48 total summaries and three explicit indirect-call rejections. Lean checks the same nested-loop specification on GCC, Clang and rustc. |
| [Espressif components](../benchmarks/esp32/) | 60 state proofs including 40 total summaries across two compilers and two optimization levels. The 46 distinct entry byte sequences include 29 total summaries and 17 state-only results. All four linked images pass QEMU vectors. The two power helpers cover every word. Seven paired vector theorems and the [signed dot product](../benchmarks/esp32/Dot.lean) cover safe positive counts for both compilers. |
| [Loop analysis](../tests/test_cfg.py) | 4,200 graph comparisons against node deletion and mutual reachability, a multiple-entry loop, conditional updates, memory strides and a 12,001-instruction chain. |
| [Call composition](../tests/pipeline.sh) | Two callees, three sites, relaxed JAL and AUIPC/JALR, both instruction widths and two compilers. A second [caller](../tests/pipeline.c) keeps two independent values across calls. Its three saved registers are restored and the return expression satisfies [one specification](../tests/SharedProof.lean). Tests reject overlapping, misaligned and out-of-frame spill slots and a substituted callee proof. |
| [ESP-IDF](../examples/esp-idf/) | The C3 bootloader starts a FreeRTOS application in Espressif QEMU. A timer ISR notifies a task. A separate theorem proves the selected function in this application for all input words. Rehashed code changes are rejected. |
| [C3 environment](firmware.md) | A linked application executes five direct calls with RAM, ROM and MMIO. Interrupt/return and unmapped RAM have separate checks. Stripped ELF selection and malformed segment tests run in CI. |
| [ESP-NOW](../examples/protocol/RecordProof.lean) | G-counter scalar merge, fixed 2PC scenario and the arbitrary-state Rust vote transition. Five additional wire handlers cover two-byte decoding, encoding, the initial timer and participant responses. [The network proof](../examples/protocol/WireProof.lean) covers authentic messages, unlimited loss and duplication, progress under a delivery condition, and a counterexample without transaction isolation. |

## How the checks fit together

1. [The producer](../tools/lift.py) selects the default RX segment or an explicit address range, invokes the decoder in Lean and proposes a list of specialized state functions. A symbol may direct selection. The checked statement uses concrete bytes and addresses. The producer replaces the generated module only after Lean accepts it.
2. In each module, `checked` uses kernel reduction on concrete bytes to verify the decoded instruction list. Definitional equality checks each proposed state transformer against execution of its decoded instruction. [specialize](../RV2Lean/Core.lean) lifts the table equality to whole-state transition equality. Congruence gives equality of finite runs including non-success outcomes. The proof depends on the literal image, independently of the suggested disassembly comments and file hash.
3. [Returns](../RV2Lean/Core.lean) is a finite trace ending at the specified continuation with no trap or halt. The scalar pass composes individual steps and splits branches. [The recognized loop](../RV2Lean/Loop.lean) uses a decreasing natural counter and proves the 32-bit decrement in range. The independent application layer reduces the scalar expressions to [Spec](../Spec.lean). No theorem infers termination from testing.
4. Axiom collection traverses the transitive dependencies of the audited theorems. Leanchecker replays declarations using Lean's own kernel with the imported environment. This is an additional integrity check using the same kernel.

## Compressed instructions

The LLVM check visits every possible 16-bit word. The 16,384 words whose low two bits are both set start longer instructions and are excluded from the 16-bit decoder test. The test expands LLVM aliases, including jumps and register moves, and compares signed immediates, registers, offsets and memory operands for each accepted word. It also guards the accepted and rejected counts. LLVM can print instructions and hints outside this profile. Rejection here makes no claim of architectural illegality. The check does not compare execution effects or prove correspondence to Sail.

## Differential protocol

The test harness embeds each exact RX segment at its original address, checks the linked bytes again, and calls the ELF entry with a real return address. All three emulators execute the same freestanding harness. The harness compares the full 32-bit return, restored stack pointer and 32-byte test buffer. It reports through HTIF on Spike and Sail and the Linux exit convention on QEMU. The IMC harness uses an address range starting at 0x42000000 and runs in QEMU and Spike. The Sail simulator comparisons use the IM harness only. The harness, exit services and data setup are outside the certified image.

CI requires QEMU and Spike. For the additional local run, the [Sail build](builds.md) used revision f352d8b, its default RV32 profile and a two-million instruction limit per harness. The first harness wrote only the low word of the exit command. Sail waited for the second word and reached the Linux exit trap. Writing both halves of the HTIF command fixed the harness across all three simulators. The subject bytes did not change.

The [Lean runner](../tests/Run.lean) applies the generated transformer to the corresponding inputs, checks normal return, the register frame and all 32 bytes of RAM. It uses zero as the continuation, an initial stack pointer of 32 and a buffer offset of 4. The emulator uses an actual buffer address and distinct stack. Only the array function changes the emulated test buffer. The call test checks the saved zero continuation in Lean RAM separately. These are comparisons at the function interface. They do not equate physical addresses or every internal machine step.

Each of 18 fixtures receives the 49 pairs drawn from seven boundary values plus 31 deterministic pseudorandom triples (seed 402). Repeat counts are reduced modulo 33, array lengths range from 0 through 28, and nested loop bounds range from 0 through 7 and 0 through 9. The Python repeated-squaring oracle uses modular exponentiation. These tests can expose translation and modeling mistakes. They cannot prove equivalence with hardware, Sail, a compiler or a source language.

## Functional proofs and remaining boundaries

The [control-flow analysis](../tools/cfg.py) proposes natural loops, nested relationships and register roles. [Address analysis](../tools/analysis.py) tracks a subset of affine offsets. The producer uses specialized proof rules for the supported families. Misclassification can cause generation to fail. It cannot make an invalid proof pass the kernel.

* The [array certificate](../Generated/IMCCBump.lean) uses induction over the input list. Its length and offset must sum to less than 2³². Reads and writes are proved in bounds and the access trace records the untruncated source of every store.
* The [strided vector proofs](../benchmarks/esp32/Vectors.lean) check six pairs of compiled kernels against a shared fixed-point specification. [Stride.frame](../RV2Lean/Stride.lean) proves that bytes outside the destination footprints remain unchanged. The specification permits aliasing, uses RV32 address arithmetic and requires every element to fit in RAM without straddling the end of the address space.
* The [call certificate](../Generated/IMCCCaller.lean) specializes a proved leaf effect at the call site. It quantifies over the base of an allocated stack frame. A `StackSlot` hypothesis describes storing and reloading zero at the inferred offset and fixes the resulting RAM. The `call_in_bounds` corollary discharges this hypothesis by proving the slot fits. No zero-filled stack prefix is required.
* The [nested-loop certificate](../Generated/IMCCNested.lean) handles both zero counts and uses a pair of inductions. During the inner loop, the compiler maintains a negative index modulo 2³². The [auxiliary lemmas](../RV2Lean/Total.lean) identify the remaining iteration count even when that index wraps. [Advanced.lean](../Advanced.lean) connects both binaries to an independent recurrence.
* [The formal Sail comparison](../bridge/) covers 48 instruction effects under class-specific assumptions, field lemmas, conditional composition and all-input functional agreement on the entire C maximum binary. It has its own audit because the upstream dispatcher transitively mentions 68 external functions. These assumptions are absent from the main 645-theorem audit.

See [remaining work](../README.md#what-remains) for the boundary between a supported function, a linked application trace and complete firmware verification. The [dependency study](feasibility.md) records the original architecture decision.
