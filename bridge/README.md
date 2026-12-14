# Sail agreement and its boundary

Run `tools/sail-bridge.sh` to build [the pinned RV32D translation](https://github.com/NethermindEth/sail-riscv-lean/tree/a0bf6df1ddd5c22821edc310acff37bbfc2b9f9a) and check the same local RV32 model against it with Lean 4.26. The main Lean 4.35 proofs have no Sail dependency.

CI builds two configurations. The following commands use separate build directories.

```sh
tools/sail-bridge.sh
SAIL_ZCA=1 tools/sail-bridge.sh
```

The upstream [hart capability table](https://github.com/NethermindEth/sail-riscv-lean/blob/a0bf6df1ddd5c22821edc310acff37bbfc2b9f9a/LeanRV32D/Extensions.lean#L675) sets `Ext_Zca` to false. Changing `misa` alone cannot enable the integer compressed decoder. The second command archives the pinned sources in `build/bridge-c/source`, checks for one matching capability setting, switches it to true and rebuilds. The original checkout, generated decoders, expansion functions and execution functions are unchanged. This is a configurable Lean model experiment. It does not establish that a particular chip uses the same configuration.

## Three whole-function results

[Maximum.same_binary](Maximum.lean) checks the [C maximum binary](../artifacts/c_bigger.elf) for **every pair of 32-bit inputs**. The Sail runner fetches from [CBigger.image](../Generated/CBigger.lean) itself. Both paths terminate within three instructions. BLTU skips the move if a0 is already greater. Otherwise ADDI copies a1 into a0. JALR returns to zero. The theorem relates the final Sail register and PC to the generated function, the independent unsigned maximum and the RV2Lean return theorem.

The script recompiles the generated Lean certificate using only its required Core and Ops dependencies and the Lean 4.26 spellings of two conditional lemmas. The main workflow regenerates it from the ELF. The theorem `inhabited` constructs a valid Sail entry state for any input pair. `Ready` specifies the entry PC, return sentinel, argument registers, machine mode, mseccfg and misa. The small harness uses immutable instruction memory, preloads nextPC with the fall-through address and copies it to PC after successful execution. Sail performs the decode, extension queries, conditional transfer, register updates and indirect return. No hypothesis states what the decoder or a complete instruction should return.

[Mixed.same_binary](Mixed.lean) checks the 8-byte IMC maximum image. BLTU may jump to a halfword boundary. The other path executes C.MV before C.JR. [Mixed.mix_binary](Multiply.lean) checks MUL, C.ADD and C.JR for every input triple and relates the result to the generated modular multiply-add. Both proofs supply witnesses for the entry conditions, use `misa = 0x40001104` and consume the Sail `ExecuteAs` result to execute the expanded operation. They check termination, the returned PC and a0. The local certificates include the ABI frame. These results do not establish a full Sail register or RAM invariant.

## Symbolic decoder results

[Symbolic.lean](Symbolic.lean) starts from a symbolic 32-bit word. Under the same `Config` as the word corpus, `WordOK` proves that the local decoder succeeds and that lowering its result gives exactly the instruction returned by the original Sail decoder. The Lean kernel checks the branch conditions, assembled signed offsets and register indices. The five decoder theorems use only the standard three axioms.

| Theorem | Instructions | Operand coverage |
|---|---|---|
| `word_utype` | LUI, AUIPC | All destinations and 20-bit fields |
| `word_jal` | JAL | All destinations and offsets |
| `word_jalr` | JALR | All registers and immediates with funct3 = 0 |
| `word_branch` | BEQ, BNE, BLT, BGE, BLTU, BGEU | All registers and offsets |
| `word_immediate` | ADDI, SLTI, SLTIU, XORI, ORI, ANDI | All operands except `PrefetchHint` |

These disjoint cases cover 155,176,960 encodings by field count (three 25-bit spaces and thirteen 22-bit spaces, less 12,288 prefetch encodings). This count describes instruction decoding. It gives no guarantee that a jump target is usable or an execution terminates.

The extension configuration matters. For example, RV2Lean decodes `0x00006013` as ORI to x0 and Sail chooses PREFETCH.I. RV2Lean decodes `0x00200033` as ADD to x0 and Sail chooses NTL.P1. [The alias proofs](Symbolic.lean) check these differences directly. `all_prefetch` covers every ORI overlay with rd = 0, funct3 = 6 and low five immediate bits 0, 1 or 3. `all_ntl` covers the four non-temporal locality hints. The local instruction advances the PC and leaves data unchanged, while Sail retires without modifying its staged state. The dispatcher dependency audit applies here. These results do not model cache behavior or timing.

## Decoder coverage and replay

[The word list generator](../tools/sail-corpus.py) takes raw packet bytes from the executable load segments of all 18 fixtures. It adds the [45 assembled instruction forms](../tests/opcodes.S) and canonical FENCE, ECALL and EBREAK encodings. CI checks the assembled words for drift. Duplicate encodings are checked once. The generator supplies no expected operands. [Decoder.lean](Decoder.lean) translates the local decoder's answer to a canonical Sail instruction. Lean proves each 32-bit word decodes to that instruction and each checked halfword expands to it via the compressed decoder and Sail execution. The checks cover **97 distinct full words** and **30 distinct halfwords**, including examples of every RV32IM mnemonic. This fixture coverage overlaps the symbolic proofs. Decoding for other operand families, reserved encodings and the general compressed instruction space remains open.

[Mixed.replay_sound](Replay.lean) applies at any finite budget to an image with proofs for every packet. It fetches at each actual PC, selects instruction length, stages nextPC and commits the successor after a successful instruction. Before issuing an instruction, the replay checks machine mode, `mseccfg = 0` and `misa = 0x40001104`. If replay with the local decoder returns a state, the original Sail decoder and dispatcher under the same harness return that exact Sail state. The generator specializes this theorem to all 18 images. Both paths use Sail for execution. This theorem does not establish termination or substitute RV2Lean's memory model for Sail's.

[Memory.lean](Memory.lean) checks the LBU and SB in the compressed C bump image. Successful reads relate writeback, and successful writes relate the stored byte and local event. Given a failing local access and the corresponding access-fault response from Sail virtual memory, the proofs show local trap 1 and the Sail memory exception. These results stop at the exception request. A separate platform theorem must establish the bus replies and relate the memories over time.

## Reusable lemmas

[Correspondence.lean](Correspondence.lean) and [Integer.lean](Integer.lean) cover all **48 RV32IM mnemonics** in the [local model](../vendor/Machine/RiscV/Model/Specification.lean). The build checks that each mnemonic has a theorem. Each lemma compares a decoded instruction with its generated Sail execution function. The observations and assumptions differ across instruction families.

* The 21 integer ALU and upper-immediate operations and eight M operations give the same writeback value given matching operand reads and a nonzero destination. AUIPC also requires a matching PC. The proofs include signed high products, arithmetic right shifts, zero divisors and the signed minimum divided by −1. The division proof bounds the mathematical quotient and proves that Sail’s overflow result and local wraparound have identical low bits.
* JAL and JALR compare the jump target and the link write on success. The target must be aligned and Sail’s next PC must already hold PC + 4. JALR also requires matching register reads and the configured landing-pad checks to be disabled. Both lemmas allow the link destination to be x0.
* All six conditional branches give the same decision. For an aligned taken target, the Sail jump request has the local successor PC.
* LB, LBU, LH, LHU, LW, SB, SH and SW require successful local and Sail memory operations. Loads relate extension and writeback. Stores check the narrowed bus payload, the local resulting memory and trace and Sail retirement. A general invariant relating the two memory models is still needed.
* FENCE retires under the sequential machine-mode model. Sail’s barrier hook returns unit and RV2Lean records the fields. ECALL and EBREAK relate local stop tags to the Sail machine environment call and software breakpoint requests. The lemmas stop before trap handling. The CLI still rejects these three instructions.

The register field, branch function codes and I-immediate have individual decoding lemmas. The decoder proofs for ADD and the three maximum words reduce the original Sail decoder along the active path. The tactic supplies ordinary equality proofs to the kernel. The generic `trace_refines` lemma still requires a relation preserved by each step and client-supplied retirement bookkeeping.

## Transitive dependencies

The audit in Correspondence checks 42 named lemmas. Integer checks 30 more and accepts only the standard three Lean axioms. The register, immediate, decoder and control proofs use the standard Lean whitelist. The upstream [platform interface](https://github.com/NethermindEth/sail-riscv-lean/blob/a0bf6df1ddd5c22821edc310acff37bbfc2b9f9a/LeanRV32D/RiscvExtras.lean) declares external functions as axioms. For memory the additional dependencies are `plat_term_write` and either `load_reservation` or `match_reservation`. Dispatcher theorems transitively reference **68** upstream externs, including floating-point functions in unrelated cases. Correspondence pins the complete names. Maximum checks the whole-function proof against that same inventory and the local certificate against only the standard whitelist. The compressed program theorems, replay, generated decoder and image proofs and memory proofs are audited against the same inventory. A new external dependency fails the build.
