# Validation record

The [ELF fixtures and SHA-256 list](../artifacts/) were produced by the [IM](../tools/compile.sh) and [IMC](../tools/compile-imc.sh) build scripts with Debian Clang and LLD 19.1.7 and rustc 1.85.0 (4d91de4e4). The proof environment is Lean 4.35.0. Reproduction uses Python with pyelftools 0.33, QEMU user 10.0.13 and [Spike 6e069e9](https://github.com/riscv-software-src/riscv-isa-sim/tree/6e069e9faefe19a68502cc884e8414513fbd0a98). Run `tools/verify.sh` in a clean checkout. See [GitHub Actions](https://github.com/ANRGUSC/rv2lean/actions/workflows/check.yml) for independent CI results.

## Local results

| Check | Observation |
|---|---|
| Clean source compilation and relift | 18 ELF hashes matched. All 18 modules reproduce with a required total summary |
| Lean build | 31 jobs, including all-input C/Rust application proofs in both instruction formats |
| [Axiom gate](../Audit.lean) | 306 theorems in the audited namespaces, including auxiliary declarations. The observed transitive dependencies were propext, Quot.sound and Classical.choice |
| Declaration replay | leanchecker replayed the vendored, core, generated and application modules from their imports |
| [Instruction fixture](../tests/opcodes.S) | 45 distinct instruction forms lifted and certified together. One encoding per form. No claim of exhaustive instruction testing |
| [Compressed decoding](../tests/check_compressed.py) | All 49,152 halfwords with low bits other than 11 were presented to both decoders. All 28,460 accepted by Lean agreed with LLVM 19 on the expanded operation and operands. RV2Lean rejected 20,692. |
| [Negative tests](../tests/test_lift.py) | Malformed headers, unsupported image layouts, invalid static transfers, unrecognized words, system instructions, unsupported JALR, and invalid bytes after a return rejected. Changing a byte or a generated multiplication in isolation broke the Lean proof |
| [Extraction regressions](../tests/coverage.sh) | Total absolute-difference proof with two subtractions, rejection of a stale file, and a countdown relinked at 0x2000, a multi-instruction recurrence in IM and IMC, and checks of the required summary and C3 address options |
| [Edge cases](../tests/Outcomes.lean) | Includes exact budget, exhaustion, fault priority, bad fetch, division overflow, zero divisor, signed remainder and shift masking |
| [Differential tests](../tests/differential.py) | 1,440 vectors across Python, Lean, QEMU and Spike. The earlier 720 IM cases also passed on the Sail simulator |
| ESP-NOW | The pinned G-counter merge wrapper reproduced the Rust maximum entry and all 16 bytes. Lean verified image equality and the all-input maximum contract. A second wrapper proved the two-phase coordinator decision for a fixed sequence and arbitrary vote words |

## How the checks fit together

1. [The producer](../tools/lift.py) reads a single RX load segment, calls the vendored decoder through Lean and proposes a list of specialized state functions. Symbols and source types do not participate. The producer writes the generated module only after Lean accepts a temporary copy. In CI, a second reader uses Python struct operations to compare every emitted byte, the ELF entry, base and file hash with the fixtures.
2. In each module, `checked` uses kernel reduction on concrete bytes to verify the decoded instruction list. Definitional equality checks each proposed state transformer against execution of its decoded instruction. [specialize](../RV2Lean/Core.lean) lifts the table equality to whole-state transition equality. Congruence gives equality of finite runs including non-success outcomes. The proof depends on the literal image, independently of the suggested disassembly comments and file hash.
3. [Returns](../RV2Lean/Core.lean) is a finite trace ending at the specified continuation with no trap or halt. The scalar pass composes individual steps and splits branches. [The recognized loop](../RV2Lean/Loop.lean) uses a decreasing natural counter and proves the 32-bit decrement in range. The independent application layer reduces the scalar expressions to [Spec](../Spec.lean). No theorem infers termination from testing.
4. Axiom collection traverses the transitive dependencies of the audited theorems. Leanchecker replays 29 modules of declarations using Lean's own kernel with the imported environment. This is an additional integrity check using the same kernel.

## Compressed instructions

The LLVM check visits every possible 16-bit word. The 16,384 words whose low two bits are both set start longer instructions and are excluded from the 16-bit decoder test. The test expands LLVM aliases, including jumps and register moves, and compares signed immediates, registers, offsets and memory operands for each accepted word. It also guards the accepted and rejected counts. LLVM can print instructions and hints outside this profile. Rejection here makes no claim of architectural illegality. The check does not compare execution effects or prove correspondence to Sail.

## Differential protocol

The test harness embeds each exact RX segment at its original address, checks the linked bytes again, and calls the ELF entry with a real return address. All three emulators execute the same freestanding harness. The harness compares the full 32-bit return, restored stack pointer and 32-byte test buffer. It reports through HTIF on Spike and Sail and the Linux exit convention on QEMU. The IMC harness uses an address range starting at 0x42000000 and runs in QEMU and Spike. The Sail simulator comparisons use the IM harness only. The harness, exit services and data setup are outside the certified image.

CI requires QEMU and Spike. For the additional local run, the [Sail build](builds.md) used revision f352d8b, its default RV32 profile and a two-million instruction limit per harness. The first harness wrote only the low word of the exit command. Sail waited for the second word and reached the Linux exit trap. Writing both halves of the HTIF command fixed the harness across all three simulators. The subject bytes did not change.

The [Lean runner](../tests/Run.lean) applies the generated transformer to the corresponding inputs, checks normal return, the register frame and all 32 bytes of RAM. It uses zero as the continuation, an initial stack pointer of 32 and a buffer offset of 4. The emulator uses an actual buffer address and distinct stack. Only the array function changes the emulated test buffer. The call test checks the saved zero continuation in Lean RAM separately. These are comparisons at the function interface. They do not equate physical addresses or every internal machine step.

Each of 18 fixtures receives the 49 pairs drawn from seven boundary values plus 31 deterministic pseudorandom triples (seed 402). Repeat counts are reduced modulo 33, array lengths range from 0 through 28, and nested loop bounds range from 0 through 7 and 0 through 9. The Python repeated-squaring oracle uses modular exponentiation. These tests can expose translation and modeling mistakes. They cannot prove equivalence with hardware, Sail, a compiler or a source language.

## Functional proofs and remaining boundaries

The [structured extractor](../tools/structured.py) matches decoded operations and relative destinations. A rule proposes an expression and a proof. An incorrect rule can cause generation to fail. It cannot make an incorrect proof pass kernel checking. All 18 fixtures now require a total summary on regeneration. The polynomial countdown in [recurrence.c](../tests/recurrence.c) is a separate control for loop-body composition.

* The [array certificate](../Generated/IMCCBump.lean) uses induction over the input list. Its length and offset must sum to less than 2³². Reads and writes are proved in bounds and the access trace records the untruncated source of every store.
* The [call certificate](../Generated/IMCCCaller.lean) reserves a zeroed 16-byte stack at address zero. It checks the address written to ra, the nested return, stack restoration and events. The rest of RAM and the initial log are arbitrary.
* The [nested-loop certificate](../Generated/IMCCNested.lean) handles both zero counts and uses a pair of inductions. During the inner loop, the compiler maintains a negative index modulo 2³². The [auxiliary lemmas](../RV2Lean/Total.lean) identify the remaining iteration count even when that index wraps. [Advanced.lean](../Advanced.lean) connects both binaries to an independent recurrence.
* [The formal Sail comparison](../bridge/Correspondence.lean) imports the pinned LeanRV32D instruction module. Each of nine decoded register effects was checked under equal successful source reads and a nonzero destination. All nine proofs passed a separate transitive axiom gate on Lean 4.26.0. This check is distinct from executing the C simulator generated by Sail.

The [remaining work](../README.md#what-remains) includes general loop and call analysis, full machine correspondence, ELF loading, firmware integration and protocol-level reasoning. The [dependency study](feasibility.md) records the original design decision.
