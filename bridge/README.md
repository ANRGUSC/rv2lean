# Sail agreement and its boundary

Run `tools/sail-bridge.sh` to build [the pinned RV32D translation](https://github.com/NethermindEth/sail-riscv-lean/tree/a0bf6df1ddd5c22821edc310acff37bbfc2b9f9a) and recompile the same local RV32 definitions with Lean 4.26. This is an independent check. No Sail module enters the main Lean 4.35 application proofs.

[Correspondence.lean](Correspondence.lean) checks 21 instruction effects.

* ADD, SUB, MUL, AND, OR, XOR, SLL, SRL, SLTU, ADDI, ANDI, ORI and XORI produce matching register writes, given matching operand reads and a nonzero destination.
* BEQ and BNE give the same decision. For an aligned taken target, the Sail jump request has the local successor PC. These lemmas leave architectural jump processing to Sail.
* LB, LBU, LH, LHU, LW and SW require successful local and Sail memory operations. Loads relate extension and writeback. SW checks the request payload, the local resulting memory and trace and Sail retirement. Proving a common memory invariant across translation, permissions, faults and MMIO remains open.

The register field, branch function codes and I-immediate have individual decoding lemmas. For ADD at word `0x00b50533`, the local decoder is checked and the Sail dispatcher is used **assuming** that the extension-sensitive Sail decoder returns the indicated instruction. The theorem `trace_refines` composes successful steps for a shared word list **conditional on** a relation preserved by each step and client-supplied retirement bookkeeping. It does not discharge those hypotheses, derive fetch agreement, cover traps or verify a whole executable against Sail. The compressed extension is outside this comparison.

## Transitive dependencies

The audit checks all 29 named lemmas. The register, immediate and control proofs use only the standard Lean whitelist. The upstream [platform interface](https://github.com/NethermindEth/sail-riscv-lean/blob/a0bf6df1ddd5c22821edc310acff37bbfc2b9f9a/LeanRV32D/RiscvExtras.lean) declares external functions as axioms. For the memory theorems the exact additional dependencies are `plat_term_write` and either `load_reservation` or `match_reservation`. The two dispatcher theorems transitively reference **68** upstream externs, including floating-point functions from other cases of the shared dispatcher. Their complete names are pinned in the separate audit at the end of the file. Any change in these sets fails the build. No additional axiom is permitted by the main project's [audit](../Audit.lean).
