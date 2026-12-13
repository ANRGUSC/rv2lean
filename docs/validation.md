# Validation record

The [ELF fixtures and SHA-256 list](../artifacts/) were produced by [the build script](../tools/compile.sh) with Debian Clang and LLD 19.1.7 and rustc 1.85.0 (4d91de4e4). The proof environment is Lean 4.35.0. Reproduction uses Python with pyelftools 0.33, QEMU user 10.0.13 and [Spike 6e069e9](https://github.com/riscv-software-src/riscv-isa-sim/tree/6e069e9faefe19a68502cc884e8414513fbd0a98). Run `tools/verify.sh` in a clean checkout. See [GitHub Actions](https://github.com/ANRGUSC/rv2lean/actions/workflows/check.yml) for independent CI results.

## Local results

| Check | Observation |
|---|---|
| Clean source compilation and relift | 9 ELF hashes matched. 9 generated Lean modules reproduced without a diff |
| Lean build | 20 jobs passed, including three all-input C/Rust application theorems |
| [Axiom gate](../Audit.lean) | 141 theorems in the audited namespaces, including auxiliary declarations. The observed transitive dependencies were propext, Quot.sound and Classical.choice |
| Declaration replay | leanchecker replayed the 18 vendored, core, generated and application modules from their imports |
| [Instruction fixture](../tests/opcodes.S) | 45 distinct instruction forms lifted and certified together. One encoding per form. No claim of exhaustive instruction testing |
| [Negative tests](../tests/test_lift.py) | Malformed headers, unsupported image layouts, invalid static transfers, unrecognized words, system instructions, unsupported JALR, and invalid bytes after a return rejected. Changing a byte or a generated multiplication in isolation broke the Lean proof |
| [Extraction regressions](../tests/coverage.sh) | Total absolute-difference proof with two subtractions, rejection of a stale file, and a countdown relinked at 0x2000 |
| [Edge cases](../tests/Outcomes.lean) | Includes exact budget, exhaustion, fault priority, bad fetch, division overflow, zero divisor, signed remainder and shift masking |
| [Differential tests](../tests/differential.py) | All 720 vectors passed the Python, Lean, QEMU, Spike and Sail comparisons |
| ESP-NOW | The pinned G-counter merge wrapper reproduced the Rust maximum entry and all 16 bytes. The wrapper also lifted independently. Lean verified image equality and the all-input maximum contract |

## How the checks fit together

1. [The producer](../tools/lift.py) reads a single RX load segment, calls the vendored decoder through Lean and proposes a list of specialized state functions. Symbols and source types do not participate. The producer writes the generated module only after Lean accepts a temporary copy. In CI, a second reader uses Python struct operations to compare every emitted byte, the ELF entry, base and file hash with the fixtures.
2. In each module, `checked` uses kernel reduction on concrete bytes to verify the decoded instruction list. Definitional equality checks each proposed state transformer against execution of its decoded instruction. [specialize](../RV2Lean/Core.lean) lifts the table equality to whole-state transition equality. Congruence gives equality of finite runs including non-success outcomes. The proof depends on the literal image, independently of the suggested disassembly comments and file hash.
3. [Returns](../RV2Lean/Core.lean) is a finite trace ending at the specified continuation with no trap or halt. The scalar pass composes individual steps and splits branches. [The recognized loop](../RV2Lean/Loop.lean) uses a decreasing natural counter and proves the 32-bit decrement in range. The independent application layer reduces the scalar expressions to [Spec](../Spec.lean). No theorem infers termination from testing.
4. Axiom collection traverses the transitive dependencies of the audited theorems. Leanchecker replays declarations using Lean's own kernel with the imported environment. This is an additional integrity check using the same kernel.

## Differential protocol

The test harness embeds each exact RX segment at its original address, checks the linked bytes again, and calls the ELF entry with a real return address. All three emulators execute the same freestanding harness. The harness compares the full 32-bit return, restored stack pointer and 32-byte test buffer. It reports through HTIF on Spike and Sail and the Linux exit convention on QEMU. The harness, exit services and data setup are outside the certified image.

CI requires QEMU and Spike. For the additional local run, the [Sail build](builds.md) used revision f352d8b, its default RV32 profile and a two-million instruction limit per harness. The first harness wrote only the low word of the exit command. Sail waited for the second word and reached the Linux exit trap. Writing both halves of the HTIF command fixed the harness across all three simulators. The subject bytes did not change.

The [Lean runner](../tests/Run.lean) applies the generated transformer to the corresponding inputs, checks normal return, the register frame and all 32 bytes of RAM. It uses zero as the continuation, an initial stack pointer of 32 and a buffer offset of 4. The emulator uses an actual buffer address and distinct stack. Only the array function changes the emulated test buffer. The call test checks the saved zero continuation in Lean RAM separately. These are comparisons at the function interface. They do not equate physical addresses or every internal machine step.

Each of nine fixtures receives the 49 pairs drawn from seven boundary values plus 31 deterministic pseudorandom triples (seed 402). Repeat counts are reduced modulo 33, array lengths range from 0 through 28, and nested loop bounds range from 0 through 7 and 0 through 9. The Python repeated-squaring oracle uses modular exponentiation. These tests can expose translation and modeling mistakes. They cannot prove equivalence with hardware, Sail, a compiler or a source language.

## Open work

The three larger C examples have universal state-transformer correspondence. [Advanced](../Advanced.lean) also proves a fixed-stack all-input call contract and specific array and nested-loop executions. General user-supplied memory regions, quantified array and nested-loop postconditions, structured call summaries, a proved RV32 Sail bridge and mixed-width instructions are further work. The [dependency study](feasibility.md) explains the boundaries and the source of the reused definitions.
