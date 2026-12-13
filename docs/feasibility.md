# RV2Lean dependency and feasibility study

13 December 2026 · pre-implementation review · [source pins](upstream.lock) · [build observations](builds.md)

For the implementation results and pending work following this study, see [validation](validation.md) and [the current support boundaries](../README.md#supported-profile-and-boundaries).

## What the certificate should mean

[Myreen's overview](https://www.cst.cam.ac.uk/~mom22/decompilation.html) and [TR-765, chapter 4, especially §4.3](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-765.pdf) suggest a useful test. One should be able to prove a property of an ordinary function, compose that proof with a theorem produced during lifting, and obtain a property of actual machine execution. His decomposition uses single-instruction triples, sequential composition, splitting, and recursive summaries for inner loops. In particular, a precondition must imply that the computation finishes safely if the result claims total correctness.

Keep three statements separate.

1. The given instruction bytes, at the given addresses, decode and take the prescribed steps.
2. The automatically generated function agrees with those steps. Every possible path has an outcome. An execution bound being exhausted cannot count as a return.
3. A separately stated specification holds, with explicit domain, termination, return address, frame and memory obligations. Examples should include an actual return instruction and observable final state.

An object's source language gives no evidence for any of these. Even verified instruction selection would leave linking, relocation, layout and decoding to account for.

## Source inspection

Each path below is relative to the named pinned repository. License notes record files found at the pins. A missing grant rules out copying code for this prototype. Recheck licenses of transitive dependencies before redistribution.

| Project | Lean or build environment | Evidence and reuse assessment | License observed |
|---|---|---|---|
| [dhsorens/riscv-decomp](https://github.com/dhsorens/riscv-decomp) | 4.33.0 | Decomp/Extract/CFG.lean recovers blocks, back edges and interval loops. Body and Cert already generate a register transformer and prove emitBody_sound for an accepted loop. The certificate depends on register coverage and code residency. JALR and calls need extra reasoning. DecompRefine is useful as an independent design for specs. | No root license found |
| [Verified-zkEVM/riscv-zkvm](https://github.com/Verified-zkEVM/riscv-zkvm) | 4.36.0, lean-sail v8 | Rv64/SailEquiv includes instruction proofs, sailStep_run_sim and sailStepN_run_sim. Logic supplies separation assertions, WP, CPS and block automation. Interpreter/Elf.lean takes ELF64. The model, memory reductions and equivalence relation are RV64. The published audit allows four Sail platform axioms in addition to the three standard Lean axioms. | BSD-2-Clause, separate MIT for Rv64, exceptions in LICENSE |
| [openvm-org/openvm-fv](https://github.com/openvm-org/openvm-fv) | 4.26.0, Mathlib, LeanZKCircuit, Nethermind LeanRV | OpenvmFv/RV32D provides pure specs. Equivalence/Equivalence.lean, e.g. equiv_ADD, relates a valid constrained instruction row and bus effects to Sail execution. Valuable RV32 oracle and proof patterns for 45 operations. No direct bridge to the proposed machine state. | MIT or Apache-2.0 |
| [risc0/risc0-lean4](https://github.com/risc0/risc0-lean4) | nightly-2022-12-23 | Original inaccessible at review. Recovered [31c956f](https://github.com/plurigrid/risc0-lean4/tree/31c956fc9246bbfc84359021d66ed94972afd86b) matching the [indexed revision](https://reservoir.lean-lang.org/@risc0/risc0-lean4). Elf.lean handles program and section tables via R0sy. RiscV and Zkvm supply emulation. Porting dependent ELF types and old byte APIs would not by itself verify symbol selection. | Apache-2.0 |
| [NethermindEth/pico-fv](https://github.com/NethermindEth/pico-fv) | 4.28.0-rc1, Mathlib, LeanZKCircuit_Plonky3 | Separate RV32 and RV64 chip proofs against LeanRV. Row validity, bus assumptions and well-formedness matter. The README records an RV32 MemoryReadWriteAir lower-bound gap. Treat this as a conditional source of reference lemmas. | MIT or Apache-2.0 |
| [philzook58/isla-lean](https://github.com/philzook58/isla-lean) | 4.35.0, Python, Isla | Genuine lifting from raw bytes via Isla trace trees, finite PC, Run.lean and vcgen examples. Packaged profile is rv64d.ir. A new profile and justification of the trace translation would be required for a checked RV32 link. | No root license found |
| [ClankPan/code-refinement](https://github.com/ClankPan/code-refinement) | 4.35.0, Std | Logic/Model.lean, Machine/RiscV/Model/Specification.lean and Decode/Decode.lean form a small closed import set. Includes 48 forms, byte memory, events, masked Nat words, traps, decoder and executor. Full check rejects unfinished Call.lean. The checked CLI targets Wasm. There is no claimed proof to Sail. | MIT |
| [riscv/sail-riscv](https://github.com/riscv/sail-riscv) | Sail 0.20.3, CMake, Lean emulator 4.29.0 | Authoritative model with configuration, decoder, instruction execution and platform layers. Prefer generating a scoped RV32 reference for a later refinement proof. Pin generator, configuration, runtime and generated files together. | BSD-2-Clause with dependency exceptions |
| [opencompl/riscv-lean](https://github.com/opencompl/riscv-lean) | 4.32.2 | RISCV/SailToRV64 and SailPureToInstructions split the monadic-to-pure and bit-vector proofs. Useful architecture for arithmetic correspondence. Theorems fix RV64. | No root license found |
| [opencompl/sail-riscv-lean](https://github.com/opencompl/sail-riscv-lean) | 4.29.0, lean-sail v5 | Generated LeanRV64D tree, distinguishes generated definitions from the polished library. The supplied configuration has the wrong XLEN. | No root license found, check generated file notices |
| [AeneasVerif/aeneas](https://github.com/AeneasVerif/aeneas) | OCaml/Dune, Lean backend 4.36.0 | Reuse the separation of generated functions from human proof files. Its borrow-aware translation needs LLBC. Binary lifting loses borrow and type information. | Apache-2.0 |
| [AeneasVerif/charon](https://github.com/AeneasVerif/charon) | Rust nightly-2026-11-25, rustc-dev | charon/src/export and transform lower Rust compiler data. Useful for optional naming and contracts or a Rust-only comparison. Aeneas pins a different Charon revision. | Apache-2.0 |

## Port, generalize, or selectively implement

* A direct riscv-decomp port has the strongest existing recursive proof story. Its manifest pins **4634e41** on the zkVM sp1-backend line. Decomp/Stepper.lean explicitly retains the RV64 MachineState, PartialState, CodeReq and assertions. Partial memory is doubleword-addressed. Word, high products, signed immediates, shift masks, register atoms, load widths and byte separation proofs all need revalidation. Substituting a new backend leaves these unchanged. Its existing loop extractor starts from a program and does not discharge the ELF32-to-application contract.
* Generalizing both stacks to an XLEN parameter would amortize future work only after proving a common memory and register algebra. It would disrupt tactics matching concrete expressions. RV32IMC changes instruction length, alignment and link PC, independently of XLEN. An RV64 Sail theorem cannot be narrowed by truncating final registers.
* Selective reuse offers an executable RV32 machine and decoder now. Copy only the three MIT files above with provenance, use the matching Lean pin, isolate the image and execution layer, and implement the missing certificate producer. Keep size-independent combinators generic where that pays off. Leave RV32 arithmetic in the upstream model. Use pyelftools for untrusted ELF discovery and check bytes, loading assumptions and address selection independently. Do not install mutually incompatible Lean packages into the proof closure.

**Recommendation** — take the third option. Prioritize exact byte binding, control-flow coverage and a readable scalar interface. Generate state transformers for memory and unrestricted control flow, then prove stronger loop and memory summaries incrementally. Reject unmodeled system effects. Keep a route open to reusing the RV32 Sail proofs by specifying a relation on PC, x0, all other registers, memory bytes, effects and faults. Prove per-instruction decode and step simulation before composing it over traces. This bridge is outstanding.

## Trust and application boundary

Use the [RV32I](https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html), [M](https://docs.riscv.org/reference/isa/v20260120/unpriv/m-st-ext.html) and [ELF psABI](https://riscv-non-isa.github.io/riscv-elf-psabi-doc/) documents. In particular, retain x0 behavior, JALR bit clearing, IALIGN=32, signed division edge cases, little-endian data, a0 as the first result, ra and preserved registers. Document the exact memory environment, including code immutability, misalignment and what a trap means. A fixed executable image omits interrupts, MMIO, privilege changes, concurrent modification and loader behavior.

Lean's kernel and stated axiom footprint justify the formal theorems. Model fidelity, the intended specification, image identity at deployment and entry assumptions remain review obligations. Keep source, compiler, disassembler, heuristics, generated terms and emulator tests outside the logical argument. Independent binary regeneration is a provenance check. A bad extractor must either fail the certificate or expose different bytes and assumptions to the reviewer.

The [ANRG ESP-NOW](https://github.com/ANRGUSC/espnow-protocols-rust) G-counter merge in protocols/g-counter/src/transition.rs is a good first comparison with the existing source proofs. Its project has a PolyForm Noncommercial license. Use a pinned external checkout for experiments. Start with a no_std ILP32 wrapper, then array merges and checked arithmetic, then mixed-length instructions and an explicit ESP32-C3 memory map. Separate device, radio and OS behavior from the ISA.
