# RV2Lean

[![Check proofs and reproduce binaries](https://github.com/ANRGUSC/rv2lean/actions/workflows/check.yml/badge.svg)](https://github.com/ANRGUSC/rv2lean/actions/workflows/check.yml)

**Among the [12 projects we studied](docs/feasibility.md), RV2Lean is the first tool we found that takes a linked RV32 ELF, automatically extracts a pure Lean 4 function, and proves that executing the exact instruction bytes returns the specified result.** The claim is limited to the surveyed projects and the [supported profile](#supported-profile-and-boundaries).

All **18 example binaries** have both a functional summary with a termination proof and a whole-state correspondence theorem. The examples cover RV32IM and mixed-width RV32IMC, including a byte-array update, a direct call and a nested loop. The same workflow handles C and Rust.

RV2Lean works directly from the linked binary, without source code, debug symbols or a language-specific front end. For [supported scalar functions](#supported-profile-and-boundaries), Lean checks [termination, the return value and preservation of callee-saved registers and memory](RV2Lean/Core.lean#L129) under explicit entry assumptions. When a total summary is unavailable, the whole-state theorem still covers every step budget, with explicit fault and exhaustion outcomes. Use `--require-summary` to reject that fallback.

## Why this is useful

Suppose you replace a C routine with Rust and want to keep the same correctness requirement. You can write the specification once and prove it against each compiled implementation, even when the compilers choose different instructions.

For unsigned maximum, [Clang emits three instructions](Generated/CBigger.lean#L18) and [rustc emits four](Generated/RustBigger.lean#L19). The two binaries compare the arguments in opposite orders. Here is the [function recovered from the Rust binary](Generated/RustBigger.lean#L44). The `mask` operation keeps the low 32 bits.

```lean
def scalar (x y z : Nat) : Nat :=
  if (mask x) < (mask y) then
    (mask y)
  else
    (mask x)
```

For each binary, RV2Lean generates a [`scalar_correct` theorem](Generated/RustBigger.lean#L52) connecting the recovered expression to machine execution. The [application proof](Examples.lean#L40) reasons about the two conditionals and uses the generated theorems to show that both binaries satisfy [one independent specification](Spec.lean#L9) for **every pair of 32-bit inputs**.

The [ESP-NOW G-counter example](tools/espnow.sh#L35) shows when a proof can be reused directly. Its compiled merge routine has the same entry, base address and 16 instruction bytes as the Rust maximum. Lean checks that equality and applies the existing maximum theorem.

## How RV2Lean builds on prior work

The idea of extracting a function together with a correctness theorem comes from [Myreen’s decompilation into logic](https://www.cst.cam.ac.uk/~mom22/decompilation.html). Across the [12 projects we reviewed](docs/feasibility.md), the gap we found was an automated path from an RV32IM ELF file to a pure Lean function with a proof tied to its instruction bytes.

| Prior project | What it provides | What RV2Lean adds |
|---|---|---|
| [Aeneas](https://github.com/AeneasVerif/aeneas/tree/b89ab1eb38812ae8d668fae9974bbb92ca3eb37f) and [Charon](https://github.com/AeneasVerif/charon/tree/bf5faa1c58717921e7d14f81db7ef02d214d5ef0) | Functional extraction from Rust through the LLBC intermediate representation | One binary interface for C, Rust and other compilers targeting the supported RV32IM profile |
| [riscv-decomp](https://github.com/dhsorens/riscv-decomp/tree/0261343853e3a4e1ca189255c17092ff3eb81942) and [riscv-zkvm](https://github.com/Verified-zkEVM/riscv-zkvm/tree/b878729f3e58629819283635240d021b5f6c21ac) | Myreen-style decompilation with certificates over an RV64 machine model | An RV32IM ELF workflow that recovers scalar functions and proves their return contracts |
| [isla-lean](https://github.com/philzook58/isla-lean/tree/65f8183ecdeb42a66997d228c66b245b2b73c89f) and [pcode-lean](https://github.com/philzook58/pcode-lean/tree/5db2690e3fb6f7a39deacf7ce461ae5fce72303e) | Executable Lean models generated from Isla traces or SLEIGH p-code | Lean [checks each generated instruction effect](RV2Lean/Core.lean#L40) against the bytes using a Lean decoder and execution model |
| [code-refinement](https://github.com/ClankPan/code-refinement/tree/fd8cce92e5a15f44404d16af327b6391ca529ac2/lean/Machine/RiscV) | The RV32IM decoder and execution semantics [reused here](vendor/README.md) | ELF extraction, automatic function generation and proofs connecting those functions to the model |
| [openvm-fv](https://github.com/openvm-org/openvm-fv/tree/7523c23a3148100a0f201b33385c0f8e01b2c858) and [pico-fv](https://github.com/NethermindEth/pico-fv/tree/a7f9a0976e245aeef89c3f02c51ae85023207b53) | Proofs relating zkVM instruction constraints to RISC-V semantics | Function-level proofs about a particular compiled application |

The proof starts with the bytes, load address and entry shown in Lean. It uses the [RV32IM machine](RV2Lean/Core.lean) or its [mixed-width extension](RV2Lean/Compressed.lean). There is also a [separate proof against Sail for nine decoded register operations](#how-far-does-the-sail-proof-go). The full machine, ELF parser and loader still need independent validation or proof.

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

The output file name supplies the Lean namespace. Use a capitalized name or pass `--name Demo`. The `--check` option detects a stale file without replacing it. Use `--state-only` to skip functional extraction, `--require-scalar` to demand an ordinary scalar result, or `--require-summary` to accept any total scalar, array or call contract. A nonzero exit means the requested lift failed. An existing output may still describe a previous image.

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
| Direct call, C | [IM](Generated/CCaller.lean) · [IMC](Generated/IMCCCaller.lean) | All x. Computes x² + 1 modulo 2³², saves and reloads ra, restores sp, preserves memory outside and inside a private zeroed stack |
| Nested loops, C | [IM](Generated/CNested.lean) · [IMC](Generated/IMCCNested.lean) | Every x, n and m. Each of n rounds performs m indexed squarings, then XORs with the remaining round count |

The examples use [independent specifications](Spec.lean), [shared C/Rust proofs](Examples.lean) and [memory and control-flow proofs](Advanced.lean). For example, [`nested_all`](Advanced.lean) proves that both instruction layouts implement [`Spec.nested`](Spec.lean). The two induction arguments cover all loop counts without a user-supplied execution budget.

Each module exposes the following interface.

* `image` gives the base, entry and exact little-endian instruction bytes. `checked` proves the entire generated table agrees with decoding and executing those bytes.
* `lifted stop fuel s` operates on registers, PC, RAM and events. `correspondence` is equality with the reference execution of the recorded image for **all** initial states, stops and step budgets. The outcomes distinguish return, exhaustion, trap or halt, and a missing or misaligned fetch.
* In the IM modules, `terminates` converts a successful run to the inductive, budget-free `Returns` relation. This is a conditional result. It gives no termination guarantee for an arbitrary program.
* Where available, `scalar_correct` proves actual finite return and the frame without a fuel premise. `enter` installs a0–a2, sets ra to the external continuation 0, starts at the ELF entry and clears trap and halt. Remaining registers, prior events and data RAM are arbitrary. `Correct` preserves sp, gp, tp, s0–s11, RAM and event history. Caller-saved scratch registers may change.
* `array_correct` takes a decomposition of RAM into `left ++ (xs ++ right)` and a proof that `left.length + xs.length < 2^32`. It supplies the starting offset and count and proves the returned sum, resulting RAM, preserved registers and complete event history. [An invalid example](Advanced.lean) instead proves a bounds fault.
* `call_correct` sets sp to 16, places 16 zero bytes before arbitrary RAM, and checks a word spill and reload at address 12. The generated `leaf` and `call` functions expose the arithmetic separately.
* [`Total`](RV2Lean/Total.lean) and `C.Correct` require some finite execution returning at zero with the stated observation. The latter preserves all RAM and prior events. The IM scalar contract uses the inductive `Returns` relation.

## Supported profile and boundaries

The input is a little-endian ELF32 RISC-V ET_EXEC, soft-float ILP32, with one file-backed RX load segment of at most 4096 bytes. Physical and virtual addresses agree. The base is nonzero. Relocations are rejected. Flags 0 select word-aligned RV32IM. Flags 1 select the supported RV32IMC subset with halfword alignment. Instruction lengths come from the low bits, and Lean checks the width tags. Entries and direct targets must land on decoded instruction boundaries.

Every instruction is checked, including unreachable bytes. Unsupported encodings, FENCE, ECALL, EBREAK, general indirect jumps, invalid static destinations and fall-through beyond the segment are rejected. JAL and canonical returns are supported. A computed return outside the instruction table, other than the stop PC, fails explicitly. Stopping means reaching the chosen PC before the next fetch.

[Scalar extraction](tools/scalar.py) handles forward integer code using a0–a2, up to 32 instructions and four conditional branches. [Loop extraction](tools/structured.py) can compose multiple register operations inside a guarded countdown with a0 as accumulator, a1 as counter and a2 as an optional invariant. See [the additional recurrence test](tests/recurrence.c). The array, nested-loop and call rules recognize specific instruction layouts. The rules match decoded operations, registers and relative targets without consulting filenames or source. A new compiler optimization may require a new rule. Lean checks the resulting proof in every case.

The [machine](RV2Lean/Core.lean) uses the [vendored MIT RV32IM definitions](vendor/README.md), immutable code and separate, bounded, zero-based little-endian data RAM. Misaligned data access is permitted. Invalid addresses trap. Store events record the source word before narrowing. A loader must supply the displayed bytes at the stated addresses and a compatible data environment. SHA-256 checks help identify the original ELF. Compiler correctness, source-language semantics and the ELF-to-memory mapping remain outside the theorem.

### How far does the Sail proof go?

Run [`tools/sail-bridge.sh`](tools/sail-bridge.sh) with Git, Elan and network access. The [dedicated workflow](.github/workflows/sail.yml) builds [LeanRV32D.InstsEnd](https://github.com/NethermindEth/sail-riscv-lean/tree/a0bf6df1ddd5c22821edc310acff37bbfc2b9f9a) and rechecks the same vendored model sources with the upstream Lean 4.26.0 toolchain. The main project uses Lean 4.35.0.

[The proofs](bridge/Correspondence.lean) cover ADD, SUB, AND, OR, XOR, SLL, SRL, SLTU and MUL. They assume matching, successful source-register reads that leave the Sail state unchanged and a nonzero destination. Executing the decoded Sail operation agrees with writing the destination value computed by the RV2Lean model and retiring successfully through the Sail interface. This checks a specific register effect. It does not establish a simulation of complete machine states or connect every generated proof to Sail.

### What remains

1. Generalize loop discovery, induction invariants, call composition, stack layouts, aliasing and memory regions beyond the recognized patterns.
2. Relate byte fetch, decoding, zero-register writes, all remaining operations, PC changes, faults and memory to Sail, then compose those results into a program-level theorem. Extend the supported compressed encodings and handle larger, multi-segment images.
3. Validate real ESP32-C3 firmware. Today `--esp32-c3` checks only that code fits IROM or IRAM using the [ESP-IDF ranges](https://github.com/espressif/esp-idf/blob/master/components/soc/esp32c3/include/soc/soc.h). The IMC corpus links at 0x42010000. Data mapping, ROM services, peripherals, interrupts, concurrency, and physical-board validation are open.
4. Extend the protocol contracts to arbitrary message sequences and delivery schedules. A whole-protocol safety or liveness theorem will require explicit network assumptions.

## Reproduce and inspect

Run [tools/verify.sh](tools/verify.sh) in a clean checkout with the compiler versions above, QEMU user mode and [Spike](https://github.com/riscv-software-src/riscv-isa-sim/tree/6e069e9faefe19a68502cc884e8414513fbd0a98). The [workflow](.github/workflows/check.yml) contains the Debian setup, including the LLVM 19 shared library. The [compressed decoder test](tests/check_compressed.py) checks all 49,152 possible 16-bit instruction candidates. All 28,460 that RV2Lean accepts agreed with LLVM on the operation and operands. It rebuilds binaries, compares all hashes and regenerated files, checks rejection cases, runs Lean, audits transitive axioms, replays declarations, and exercises both simulators.

For a third simulator, build the [pinned Sail model](docs/upstream.lock) and run `python3 tests/differential.py --sail /path/to/build/c_emulator/sail_riscv_sim`. The 720 IM vectors were also tested with the default RV32 Sail configuration. CI exercises all 1,440 IM and IMC cases against Spike, QEMU, Lean and an independent Python oracle. These comparisons are empirical.

CI checks two wrappers against the separately downloaded [ESP-NOW sources](https://github.com/ANRGUSC/espnow-protocols-rust/tree/f54dda2aa9d5f9e83ceffd600c61083a43621aaf). Both scripts verify source hashes. To reproduce with that checkout, run the following commands.

```bash
tools/espnow.sh /path/to/espnow-protocols-rust
tools/two-phase.sh /path/to/espnow-protocols-rust
```

The [G-counter proof](tools/espnow.sh) reuses the maximum theorem by image equality. The [two-phase commit proof](tools/two-phase.sh) covers a fresh coordinator receiving the start timer and one valid vote from each of P, Q and R in order. It proves for all three 32-bit inputs that the compiled wrapper returns 1 exactly when all votes are nonzero, otherwise 0. The alternate return for a missing decision is 2, which the theorem rules out for this sequence.

Further details are in the [feasibility study](docs/feasibility.md), [upstream build ledger](docs/builds.md) and [validation notes](docs/validation.md).

## License

RV2Lean is distributed under the [MIT License](LICENSE). The [vendored code](vendor/README.md) retains its [original copyright and MIT notice](vendor/LICENSE). Separately downloaded models, toolchains and protocol sources retain their own licenses.
