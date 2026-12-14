# Sail agreement and its boundary

Run `tools/sail-bridge.sh` to build [the pinned RV32D translation](https://github.com/NethermindEth/sail-riscv-lean/tree/a0bf6df1ddd5c22821edc310acff37bbfc2b9f9a) and check the same local RV32 model against it with Lean 4.26. The main Lean 4.35 proofs have no Sail dependency.

## One complete function

[Maximum.same_binary](Maximum.lean) checks the [C maximum binary](../artifacts/c_bigger.elf) for **every pair of 32-bit inputs**. The Sail runner fetches from [CBigger.image](../Generated/CBigger.lean) itself. Both paths terminate within three instructions. BLTU skips the move if a0 is already greater. Otherwise ADDI copies a1 into a0. JALR returns to zero. The theorem relates the final Sail register and PC to the generated function, the independent unsigned maximum and the RV2Lean return theorem.

The script recompiles the generated Lean certificate using only its required Core and Ops dependencies and the Lean 4.26 spellings of two conditional lemmas. The main workflow regenerates it from the ELF. The theorem `inhabited` constructs a valid Sail entry state for any input pair. `Ready` specifies the entry PC, return sentinel, argument registers, machine mode, mseccfg and misa. The small harness uses immutable instruction memory, preloads nextPC with the fall-through address and copies it to PC after successful execution. Sail performs the decode, extension queries, conditional transfer, register updates and indirect return. No hypothesis states what the decoder or a complete instruction should return.

This result concerns the return value and control flow of that image. General instruction fetch via virtual memory, unrestricted machine states, traps, interrupts, compressed instructions, arbitrary programs and a full machine-state simulation remain open.

## Reusable lemmas

[Correspondence.lean](Correspondence.lean) checks 27 instruction effects.

* ADD, SUB, MUL, AND, OR, XOR, SLL, SRL, SLTU, ADDI, ANDI, ORI and XORI produce matching register writes given matching operand reads and a nonzero destination.
* All six conditional branches give the same decision. For an aligned taken target, the Sail jump request has the local successor PC.
* LB, LBU, LH, LHU, LW, SB, SH and SW require successful local and Sail memory operations. Loads relate extension and writeback. Stores check the narrowed bus payload, the local resulting memory and trace and Sail retirement. A general invariant relating the two memory models is still needed.

The register field, branch function codes and I-immediate have individual decoding lemmas. The decoder proofs for ADD and the three maximum words reduce the original Sail decoder along the active path. The tactic supplies ordinary equality proofs to the kernel. The generic `trace_refines` lemma still requires a relation preserved by each step and client-supplied retirement bookkeeping.

## Transitive dependencies

The first audit checks 42 named lemmas. The register, immediate, decoder and control proofs use the standard Lean whitelist. The upstream [platform interface](https://github.com/NethermindEth/sail-riscv-lean/blob/a0bf6df1ddd5c22821edc310acff37bbfc2b9f9a/LeanRV32D/RiscvExtras.lean) declares external functions as axioms. For memory the additional dependencies are `plat_term_write` and either `load_reservation` or `match_reservation`. Dispatcher theorems transitively reference **68** upstream externs, including floating-point functions in unrelated cases. The first audit pins the complete names. The second checks the whole-function proof against that same inventory and the local certificate against only the standard whitelist. A change to either inventory fails the build.
