# RV2Lean

[![Check proofs and reproduce binaries](https://github.com/ANRGUSC/rv2lean/actions/workflows/check.yml/badge.svg)](https://github.com/ANRGUSC/rv2lean/actions/workflows/check.yml)

**RV2Lean is the first tool we found that automatically extracts a pure Lean 4 function from a supported RV32IM ELF binary and proves that executing the original instruction bytes returns the same result.**

RV2Lean works directly from the linked binary, without source code, debug symbols or a language-specific front end. For [supported scalar functions](#supported-profile-and-boundaries), Lean checks [termination, the return value and preservation of callee-saved registers and memory](RV2Lean/Core.lean#L129) under explicit entry assumptions. For other accepted programs, RV2Lean proves correspondence for every step budget and reports faults and exhaustion explicitly.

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

For each binary, RV2Lean generates a [`scalar_correct` theorem](Generated/RustBigger.lean#L52) connecting the recovered expression to machine execution. The [application proof](Examples.lean#L31) reasons about the two conditionals and uses the generated theorems to show that both binaries satisfy [one independent specification](Spec.lean#L9) for **every pair of 32-bit inputs**.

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

The proof starts with the instruction bytes, load address and entry point shown in Lean. Its conclusion is relative to the [RV32IM model](RV2Lean/Core.lean). ELF parsing, loading and the model’s equivalence to Sail remain outside the proof.

## Try it

Install [Elan](https://github.com/leanprover/elan) and use Python 3.11 or later. The repository pins Lean 4.35.0 and includes the required machine definitions. To check the supplied proofs, only Lean is needed.

```bash
lake build
lake env lean Audit.lean
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install -r requirements.txt
./rv2lean artifacts/rust_bigger.elf Generated/Demo.lean --require-scalar
lake build Generated.Demo
```

The output file name supplies the Lean namespace. Use a capitalized name or pass `--name Demo`. The `--check` option detects a stale file without replacing it. With `--state-only`, RV2Lean skips the optional scalar pass. With `--require-scalar`, it fails when it cannot produce a total scalar certificate. A nonzero exit means the requested lift failed. An existing output may still describe a previous image.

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
./rv2lean build/mix.elf Generated/MyMix.lean
```

For Rust, install `rustup toolchain install 1.85.0 --profile minimal --target riscv32im-unknown-none-elf`. Compile with `rustc +1.85.0 --edition=2021 --target riscv32im-unknown-none-elf --crate-type lib -C opt-level=s -C panic=abort --emit=obj examples/kernels.rs -o build/rust.o` and link the object as above. Other compilers can use the same binary interface.

## What the proofs cover

| Case | Generated lift | Additional application result |
|---|---|---|
| C and Rust multiply-add | [C](Generated/CMix.lean) and [Rust](Generated/RustMix.lean) scalar functions | All x, y, z. Modular multiply-add |
| C and Rust unsigned maximum | [C](Generated/CBigger.lean) and [Rust](Generated/RustBigger.lean) scalar functions | All x, y. Independent maximum specification |
| C and Rust repeated squaring | [C](Generated/CSquareN.lean) and [Rust](Generated/RustSquareN.lean) recursive functions | All x and loop counts n in the 32-bit domain, including zero. Induction proves termination |
| C array increment and sum | [Whole-state transformer](Generated/CBump.lean) | Concrete two-element slice including byte overflow, unchanged neighbors, access trace, and a separate out-of-bounds fault case |
| C direct call | [Whole-state transformer](Generated/CCaller.lean) | All x. Computes x² + 1 modulo 2³² with a fixed zeroed 16-byte stack. Checks register preservation, spill, reload and final RAM |
| C nested loops | [Whole-state transformer](Generated/CNested.lean) | Concrete x = 2, n = 2, m = 2, result 130323 |

The examples use [independent specifications](Spec.lean), [shared C/Rust proofs](Examples.lean) and [memory and control-flow proofs](Advanced.lean). The C and Rust multiply-add and repeated-squaring pairs compile to identical code at the pinned versions. The maximum pair exercises two distinct translations.

Each module exposes the following interface.

* `image` gives the base, entry and exact little-endian instruction bytes. `checked` proves the entire generated table agrees with decoding and executing those bytes.
* `lifted stop fuel s` operates on registers, PC, RAM and events. `correspondence` is equality with the byte-fetching reference execution for **all** initial states, stops and step budgets. The outcomes distinguish return, exhaustion, trap or halt, and a missing or misaligned fetch.
* `terminates` converts a successful run to the inductive, budget-free `Returns` relation. This is a conditional result. It gives no termination guarantee for an arbitrary program.
* Where available, `scalar_correct` proves actual finite return and the frame without a fuel premise. `enter` installs a0–a2, sets ra to the external continuation 0, starts at the ELF entry and clears trap and halt. Remaining registers, prior events and data RAM are arbitrary. `Correct` preserves sp, gp, tp, s0–s11, RAM and event history. Caller-saved scratch registers may change.

## Supported profile and boundaries

The input is little-endian ELF32 RISC-V ET_EXEC, soft-float ILP32 with zero flags, one file-backed RX load segment, no relocations, equal physical and virtual addresses, nonzero aligned base and a word-aligned entry in the image. The current producer caps code at 4096 bytes. It checks every word, including unreachable bytes. Unknown words, compressed instructions, FENCE, ECALL, EBREAK, general indirect jumps, direct targets outside the image and fall-through beyond the segment are rejected. JAL and canonical returns are supported. A computed return to an unmapped address other than the designated continuation yields an explicit failure. Choose an external stop address when proving a function contract. Stopping means reaching that PC before the next fetch.

The scalar pass handles a subset of forward integer code reading a0–a2, with up to 32 instructions and four branches, plus a recognized five-instruction countdown loop at any supported base with the entry at the first instruction. See [the extraction rules](tools/scalar.py). It may require the whole-state interface for different optimizations. The general pass handles memory and back edges, but automatic structured summaries for arbitrary loops, arrays and call graphs remain open.

The [reference machine](RV2Lean/Core.lean) uses the [vendored MIT RV32IM definitions](vendor/README.md), separate immutable instruction bytes and bounded zero-based little-endian data RAM. The model permits misaligned data access. Invalid data addresses trap. Store events record the source word before narrowing. A real loader must supply the same RX bytes at the stated addresses and a compatible memory environment. SHA-256 and ELF checks support artifact identity. The kernel theorem starts at the displayed bytes. ELF parsing, source semantics, compiler correctness, equivalence to Sail, arbitrary firmware, interrupts, concurrent writes, MMIO, RV32IMC and ESP32-C3 hardware remain outside the theorem.

## Reproduce and inspect

Run [tools/verify.sh](tools/verify.sh) in a clean checkout with the compiler versions above, QEMU user mode and [Spike](https://github.com/riscv-software-src/riscv-isa-sim/tree/6e069e9faefe19a68502cc884e8414513fbd0a98). The [workflow](.github/workflows/check.yml) contains the Debian setup. It rebuilds binaries, compares all hashes and regenerated files, checks rejection cases, runs Lean, audits transitive axioms, replays declarations, and exercises both simulators.

For a third simulator, build the [pinned Sail model](docs/upstream.lock) and run `python3 tests/differential.py --sail /path/to/build/c_emulator/sail_riscv_sim`. The same 720 cases passed locally in the default RV32 configuration. CI requires Spike and QEMU. Simulator agreement is empirical.

An optional application test uses the external [ESP-NOW checkout](https://github.com/ANRGUSC/espnow-protocols-rust/tree/f54dda2aa9d5f9e83ceffd600c61083a43621aaf). Run `tools/espnow.sh /path/to/espnow-protocols-rust` at that revision. It checks the G-counter source hash, compiles an RV32IM wrapper and compares the entry and complete instruction image with RustBigger. Lean checks the image equality and proves `merge_word_correct` for all 32-bit arguments in `build/MergeProof.lean`. This covers one protocol primitive. It makes no claim about an ESP32-C3 firmware build.

Further details are in the [feasibility study](docs/feasibility.md), [upstream build ledger](docs/builds.md) and [validation notes](docs/validation.md).
