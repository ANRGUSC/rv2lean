# Sail agreement and its boundary

Run `tools/sail-bridge.sh` to build [the pinned RV32D translation](https://github.com/NethermindEth/sail-riscv-lean/tree/a0bf6df1ddd5c22821edc310acff37bbfc2b9f9a) and check the same local RV32 model against it with Lean 4.26. The main Lean 4.35 proofs have no Sail dependency.

## One complete function

[Maximum.same_binary](Maximum.lean) checks the [C maximum binary](../artifacts/c_bigger.elf) for **every pair of 32-bit inputs**. The Sail runner fetches from [CBigger.image](../Generated/CBigger.lean) itself. Both paths terminate within three instructions. BLTU skips the move if a0 is already greater. Otherwise ADDI copies a1 into a0. JALR returns to zero. The theorem relates the final Sail register and PC to the generated function, the independent unsigned maximum and the RV2Lean return theorem.

The script recompiles the generated Lean certificate using only its required Core and Ops dependencies and the Lean 4.26 spellings of two conditional lemmas. The main workflow regenerates it from the ELF. The theorem `inhabited` constructs a valid Sail entry state for any input pair. `Ready` specifies the entry PC, return sentinel, argument registers, machine mode, mseccfg and misa. The small harness uses immutable instruction memory, preloads nextPC with the fall-through address and copies it to PC after successful execution. Sail performs the decode, extension queries, conditional transfer, register updates and indirect return. No hypothesis states what the decoder or a complete instruction should return.

This result concerns the return value and control flow of that image. General instruction fetch via virtual memory, unrestricted machine states, traps, interrupts, compressed instructions, arbitrary programs and a full machine-state simulation remain open.

## Reusable lemmas

[Correspondence.lean](Correspondence.lean) and [Integer.lean](Integer.lean) cover all **48 RV32IM mnemonics** in the [local model](../vendor/Machine/RiscV/Model/Specification.lean). The build checks that each mnemonic has a theorem. Each lemma compares a decoded instruction with its generated Sail execution function. The observations and assumptions differ across instruction families.

* The 21 integer ALU and upper-immediate operations and eight M operations give the same writeback value given matching operand reads and a nonzero destination. AUIPC also requires a matching PC. The proofs include signed high products, arithmetic right shifts, zero divisors and the signed minimum divided by −1. The division proof bounds the mathematical quotient and proves that Sail’s overflow result and local wraparound have identical low bits.
* JAL and JALR compare the jump target and the link write on success. The target must be aligned and Sail’s next PC must already hold PC + 4. JALR also requires matching register reads and the configured landing-pad checks to be disabled. Both lemmas allow the link destination to be x0.
* All six conditional branches give the same decision. For an aligned taken target, the Sail jump request has the local successor PC.
* LB, LBU, LH, LHU, LW, SB, SH and SW require successful local and Sail memory operations. Loads relate extension and writeback. Stores check the narrowed bus payload, the local resulting memory and trace and Sail retirement. A general invariant relating the two memory models is still needed.
* FENCE retires under the sequential machine-mode model. Sail’s barrier hook returns unit and RV2Lean records the fields. ECALL and EBREAK relate local stop tags to the Sail machine environment call and software breakpoint requests. The lemmas stop before trap handling. The CLI still rejects these three instructions.

The register field, branch function codes and I-immediate have individual decoding lemmas. The decoder proofs for ADD and the three maximum words reduce the original Sail decoder along the active path. The tactic supplies ordinary equality proofs to the kernel. The generic `trace_refines` lemma still requires a relation preserved by each step and client-supplied retirement bookkeeping.

## Transitive dependencies

The audit in Correspondence checks 42 named lemmas. Integer checks 30 more and accepts only the standard three Lean axioms. The register, immediate, decoder and control proofs use the standard Lean whitelist. The upstream [platform interface](https://github.com/NethermindEth/sail-riscv-lean/blob/a0bf6df1ddd5c22821edc310acff37bbfc2b9f9a/LeanRV32D/RiscvExtras.lean) declares external functions as axioms. For memory the additional dependencies are `plat_term_write` and either `load_reservation` or `match_reservation`. Dispatcher theorems transitively reference **68** upstream externs, including floating-point functions in unrelated cases. Correspondence pins the complete names. Maximum checks the whole-function proof against that same inventory and the local certificate against only the standard whitelist. A change to either inventory fails the build.
