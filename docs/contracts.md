# Deterministic RV32IM extraction

Use `--auto` with a symbol, or with an entry address and byte size. The
following example uses the same small linked program as the [regression
tests](../tests/contracts.sh). No source-level annotations are needed.

```sh
mkdir -p build
clang-19 --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32 \
  -c tests/auto.S -o build/contracts.o
ld.lld-19 --no-relax -m elf32lriscv -T examples/link.ld -e apply_both \
  build/contracts.o -o build/contracts.elf
bin/rv2lean build/contracts.elf build/Pair.lean --symbol apply_both \
  --auto --report build/pair.json --require-summary
```

## Reusing a helper

`apply_both` calls `countbits` twice. One site uses AUIPC followed by JALR.
The second uses LUI, ADDI and JALR through a temporary register. For input
255 the helper first counts eight shifts and then four. Look in the report
under `indirect` for the two sites and `flow.contracts` for their common
helper.

RV2Lean generates one [contract](../RV2Lean/Contracts.lean) per nonrecursive
callee entry in the structured pass. It contains a function parameterized by
the link address, a simulation theorem for every four-byte aligned link, and
an abstract store transformer with its own soundness proof. The caller
instantiates these at each continuation. `Flow.Contract.apply` relates a
successful abstract call to a finite segment of actual steps and a matching
post-state. This covers nested calls and functions with branches and loops.
The check can carry saved registers and memory writes through a call. It
does not assume that a helper respects the ABI.

Contract sharing is local to one lifted image. Auto expansion currently
allows a contiguous span of 768 bytes, including any intervening code. Every
selected instruction must decode. The producer still needs sized symbols
to expand to helpers outside the initial selection. Separate linking of
proofs across disjoint images and recursive contracts remain open.

## Supplying a callback destination

A register may hold an address supplied by the caller. In that case give
the virtual address of the JALR instruction and a proposed symbol. Repeat
`--target` for distinct sites. Each site currently has one destination.

```sh
site=0x$(riscv64-unknown-elf-nm build/contracts.elf | awk '$3=="callback_site"{print $1}')
dest=0x$(riscv64-unknown-elf-nm build/contracts.elf | awk '$3=="countbits"{print $1}')
printf '{"size":32,"sp":32,"args":[8,%d]}\n' "$((dest))" > build/callback.json
bin/rv2lean build/contracts.elf build/Callback.lean --symbol callback --auto \
  --target "$site=countbits" --layout build/callback.json --require-summary
```

The guard computes the effective address using the **old** source register,
adds the signed immediate and clears bit zero before checking equality.
This works even when the link register is itself the address source. A
different effective destination makes the structured evaluation fail.
The whole-state theorem still follows the instruction's actual destination
and reports exits from the selected image. Unresolved sites without a
hint are rejected. The same checks apply to automatically proposed targets.

## Reading the preconditions

* **Total inputs** uses only the ABI arguments, stack pointer, zero return
  link and RAM size. When a branch depends on unknown memory, the checker
  tries both arms. Both must succeed and agree about loop continuation.
  A join keeps equal register and word facts and includes writes from
  either arm. An overlapping byte store can invalidate a saved word.
* **Total fields** additionally exposes a finite list of word addresses
  computed from entry arguments. See `public_words` in the JSON report
  and `fieldAddresses` in Lean. The generated `entryConditions v` checks
  the layout containing the actual values of those words. The checker
  verifies bounds for each executed access. Other payload bytes can vary.
  `transform_frame` proves that bytes outside the reported write ranges
  are unchanged.
* **Total layout** uses a caller-provided layout with explicit stack,
  arguments, RAM size and optional word descriptors. Supply it when the
  caller knows more than the automatic checker.

The first two methods include a kernel-checked nonemptiness witness.
The fields witness uses zero-filled RAM. A zero word can select an early
exit or an empty list. The theorem covers every input satisfying the
condition, but nonemptiness alone says little about useful API coverage.
Prove the precondition on your own input domain before relying on it.
The [tests](../tests/contracts.sh) check both a nonzero in-bounds pointer
and an out-of-bounds one. They also check a conditional write that can
corrupt a saved return address.

For loops, see [invariants and progress checks](loops.md). These methods
make no calls to a decompiler, language model or external proof oracle.

## Exploring additional input domains

Try ordinary `--auto` first. When that fails to produce a total summary,
use `--auto --explore --require-summary`. This opt-in RV32IM pass may
generate a more restrictive theorem. The following example needs Clang 19,
LLD 19 and the normal Lean and Python dependencies.

```sh
mkdir -p build
clang-19 --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32 \
  -c tests/explore.S -o build/explore.o
ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e through_slot \
  build/explore.o -o build/explore.elf
bin/rv2lean build/explore.elf build/Table.lean --symbol through_slot \
  --auto --explore --report build/table.json --require-summary
```

Here the caller loads a function pointer from read-only ELF data and
tail-calls it. The producer tracks LUI, AUIPC, ADDI and LW through nearby
instructions and proposes a target from the file. The RAM model does not
enforce ELF permissions. The checker follows the actual memory value, adds
the immediate and clears bit zero. A different effective target fails.
The [regression test](../tests/explore.sh) also corrupts the proposed
target in the Lean function and checks that its proof fails.

The search follows direct calls within a 2,048-byte contiguous expansion
budget. It tries five nonzero argument vectors with two memory patterns,
patching bytes at inferred table slots. Each simulation stops after 512
instructions by default. Raise this with `--search-steps 8192` for longer
loops. This limit only applies to searching for a witness. An accepted
theorem has no instruction budget. Up to three candidate descriptions are
tried, starting with those that need no memory observations.

* **Inputs** requires a zero link and a successful abstract check over
  argument registers, the stack pointer and RAM length.
* **Descriptors** additionally exposes a finite list of four-byte windows
  in the initial RAM. Locations may be absolute, relative to registers, or
  reached through another observed word. A byte or halfword load can use
  the low bytes of a known window at the same address. Actual access
  bounds, extension and overlapping writes are checked separately.
* **Restricted** prefixes either method if any structured fragment
  explicitly refuses an instruction. Look at `flow.blocked` in the JSON
  for the PCs and reasons. In `nested_tag`, for example, a negative
  halfword would reach an unresolved callback. The domain excludes it.
  `--focus` further restricts construction to instructions visited by the
  preferred probe, which can simplify a nested or recursive graph. Any
  unvisited continuation still has to be proved unreachable on accepted
  inputs. The separate whole-state theorem covers every decoded instruction
  in the selected image. Leaving that image produces an outside outcome.

The search is untrusted. Its predicted instruction and store counts are
diagnostics. Only Lean's `witness_ok` and `domain_inhabited` establish a
nonempty domain. Inspect `entryConditions`, `transform_correct` and
`transform_frame` to see the theorem a caller can use. An accepted
domain can describe an early error return or inputs that violate the
source library's API. Proving the desired application property and
coverage of its intended input set remains a separate task.
