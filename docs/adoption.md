# Verify your first linked RV32 function

Start from a trusted checkout containing this guide. The examples below use
Bash, Python 3.11 or later and [Elan](https://github.com/leanprover/elan).
The inventory command works without Lean. Elan downloads the repository's
pinned toolchain on first use. No cross compiler is required for the bundled examples.

## Install and inspect

```bash
python3 -m venv .venv
source .venv/bin/activate
python -m pip install .
rv2lean scan artifacts/c_caller.elf --report inventory.json
rv2lean doctor --prepare
```

The scan lists both `caller` and `square`. It enumerates defined ELF function
symbols, retaining ambiguous locations, misaligned extents and symbols outside
file-backed RX regions with diagnostic statuses. A candidate passed only these
preliminary checks. Stripped or inlined code may have no entries. Supply the
linked ELF with symbols, before stripping or conversion to a flash image.

To attempt a Lean scalar summary for **every candidate**, run

```bash
rv2lean scan artifacts/c_bigger.elf --check-scalar --report coverage.json
```

This can take considerable time on large firmware. The exit code is zero
only for a nonempty inventory where every entry is `scalar_checked`. The
lifter has proved a scalar expression in that case. Specifying what the
expression should do is a separate step.

## Check an unsigned maximum

```bash
rv2lean verify artifacts/c_bigger.elf --symbol bigger \
    --contract 'result == max(a0, a1)' \
    --output ContractCheck.lean --report result.json
```

Open the generated proof and find `ContractCheck.postcondition`. For every
initial state and every input triple the theorem supplies a return value
satisfying both the machine-level correctness relation and the requested
predicate. The theorem uses the RV2Lean entry convention, including return
address zero and cleared trap and halt flags. See the
[execution assumptions](../README.md#what-the-proofs-cover) for details.

Try `--contract 'result == a0'` instead. When a0 is 0 and a1 is 1, the maximum
is 1, so the equality fails. Expect a nonzero exit and an `unproved` report.
The general meaning of this status is that the proof attempt failed. It can
also indicate an unsupported program shape, a tactic limitation or a build error.

## Put the same intent beside C and Rust

Use a standalone line anywhere in your source file.

```c
//@ rv2lean bigger: result == max(a0, a1)
```

Compare [C](../examples/contracts/bigger.c) and
[Rust](../examples/contracts/bigger.rs). Both examples name the exported
symbol explicitly. The following commands use the corresponding existing
images compiled from the repository's kernels, so you can try this before
building your own code.

```bash
rv2lean verify artifacts/c_bigger.elf --symbol bigger \
    --contracts examples/contracts/bigger.c
rv2lean verify artifacts/rust_bigger.elf --symbol bigger \
    --contracts examples/contracts/bigger.rs
```

To compile the annotated C function yourself with Clang/LLD 19, run

```bash
clang-19 --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32 \
    -ffreestanding -O2 -c examples/contracts/bigger.c -o bigger.o
ld.lld-19 -m elf32lriscv --build-id=none -T examples/link.ld \
    -e bigger bigger.o -o bigger.elf
rv2lean verify bigger.elf --symbol bigger --contracts examples/contracts/bigger.c
```

The parser reads standalone lines as text, including those in inactive code.
It requires exactly one matching annotation. The annotation is an independent
specification. The user chooses the ELF, symbol and mapping from source inputs
to ABI registers. The proof concerns the selected code, regardless of how
that ELF was produced. It does not establish that the compiler used a
particular source file.

## Supported expressions

Write one or more comparisons joined by `&&`, e.g.
`result >= a0 && result >= a1`. Each comparison begins with `result`, followed
by `==`, `!=`, `<`, `<=`, `>` or `>=`. The right side can be

- an unsigned decimal constant between 0 and 4294967295,
- one of the incoming registers `a0`, `a1` or `a2` interpreted as unsigned
  32-bit words, or
- `max` or `min` applied to two of those registers.

The report prints the translated Lean predicate. Check it alongside the
generated theorem. The input parser, ELF selection and correspondence to
the loaded image remain trust boundaries. This first profile requires a
three-register scalar summary. It does not parse ACSL, infer preconditions,
or express signed arithmetic, pointers, loops, memory or concurrency contracts.
Use the [full lifter](../README.md#try-it) for other proof profiles.

## Use in CI

On a Linux runner that has checked out your project, installed Elan and
Python 3.11+, and built your linked ELF, add the following step. Replace
`FULL_COMMIT_SHA` with the reviewed RV2Lean revision containing the
[composite action](../examples/contracts/action.yml).

```yaml
- name: Prove unsigned maximum
  id: maximum
  uses: ANRGUSC/rv2lean/examples/contracts@FULL_COMMIT_SHA
  with:
    elf: build/firmware.elf
    symbol: bigger
    contract: 'result == max(a0, a1)'
```

The step exposes `steps.maximum.outputs.report`. Check the **exit status**
first. For verify, require `status == "verified"`, the expected `symbol` and
`contract`, and the current ELF SHA-256. The report also carries the proof
digest. Use unique output paths per run. A failed run leaves an older proof
file in place, and invalid CLI arguments or I/O errors can prevent a report
from being written. Use the same pinned revision for downstream Lean replay.
