# Proving a frozen contract

```sh
lake build
bin/rv2lean prove-contract CONTRACT_DIR --elf image.elf --samples inputs.bin --out build/contract
```

`CONTRACT_DIR` holds a [CC2Lean](../vendor/CC2Lean.lean) contract: `contract.json` with the parameter
kinds, and `Contract.lean` with `pre` and `post`. `image.elf` is the linked RV32IMC executable of the
compiled shim. The command looks for a proof that the bytes in the file meet the contract. It prints one
JSON record and exits 0 only if Lean accepted the proof. Nobody has to write an invariant or a hint.

The contract text is copied, not changed. Contracts written for another Lean version are elaborated under
Lean 4.35, against the same `CC2Lean` interface. The record says so if one doesn't elaborate.

## The theorem

The generated module `MeetsID.lean` ends in two theorems. [`Meets`](../RV2Lean/ContractMeets.lean) unfolds to this.

```lean
theorem meets : ∀ i ps s, contract.pre i = true → Entry target i ps s →
    ∃ t, Run (tick target.code) (look s 1) s t ∧ Exit target contract i ps s t

theorem inhabited : ∃ i ps s, contract.pre i = true ∧ Entry target i ps s
```

`i` is the input, `ps` the addresses of the regions and `s` the machine state at the call. `Run` says that
the machine fetches from the literal bytes of the code segment, and that `t` is the first state whose PC is the return address in `ra`.
`target` holds the bytes, the entry address, the parameter kinds and the number of stack bytes used below `sp`.

There is no bound on the input beyond `pre`, and no path is left out. `Entry` is the whole list of other premises:

| Field | Meaning |
|---|---|
| `halted`, `trap`, `pc` | The machine runs and is at the entry of the function |
| `size` | Memory has at most 2³² bytes |
| `fit`, `count` | Each scalar fits the width of its kind, and there is one region per `region` parameter |
| `even`, `outside` | The return address is even and not in the code segment |
| `align`, `room`, `top` | `sp` is a multiple of 16, the frame fits below it and stack arguments lie in memory |
| `args` | Arguments are placed by the ILP32 convention: `a0` to `a7`, then the stack |
| `regions` | Each region lies in memory at its address and holds the input bytes. An empty region may have any address |
| `data` | Constants and initial data of the file that the run reads are in memory. If some of it is writable, the label is `conditional`, because an earlier call may have changed it |
| `apart` | The frame, the regions and the file's data that the run uses don't overlap |

`Exit` says that `post` holds for the result and the final regions, that `sp`, `gp`, `tp` and `s0` to `s11`
have their old values, and that memory keeps its size. Every byte also keeps its value unless it is in a
region, in the frame, in the stack arguments or in a data segment that `target` marks as written.
A result narrower than 32 bits is read from the low bits of `a0`, as the interface declares it.

`inhabited` shows that the premises don't exclude every call. [`Room.entry`](../RV2Lean/ContractWitness.lean)
builds the state from an input and a placement. The input is one of the shortest frozen samples, or a simple
guess without `--samples`. The command requires both theorems and allows only the axioms propext,
Classical.choice and Quot.sound.

The command reads this from Lean's output for a module that imports the contract, and a Lean file can change what
later text means. `python3 benchmarks/contracts/judge.py CONTRACT_DIR ELF OUT` checks the compiled theorem in a separate
process that doesn't elaborate the contract file. It writes the target again from the ELF file and prints the frame
size that the theorem assumes. It refuses a module that lets the code change read-only data. The cohort command always does this. This is no sandbox: Lean runs code from a contract file
while it compiles it. Read a contract from a source you don't trust before you run it.

## How the proof is found

1. A [symbolic run](../RV2Lean/ContractTactic.lean) follows the bytes from the entry. It asks which branches are
   possible under the facts so far, and splits where both are. A pointer or table entry must have finitely many
   possible values, so calls through tables need no separate import. A first dry run finds the frame size and the data segments in use.
2. A second run builds the proof. Each instruction is one use of a [step lemma](../RV2Lean/ContractRun.lean) that Lean checks against the machine model.
   The kernel checks parts of up to 48 steps in the background.
3. At each return, [general rules](../RV2Lean/ContractLeaf.lean) for bytes, words, shifts, division by constants
   and linear arithmetic close `post`. A goal that depends on a few small numbers only, such as a byte or a six-bit
   digit, is checked as a finite table by the kernel. No rule names a function.

Three things keep long runs affordable. The path condition stays short: after `x ≠ 0`, `x ≠ 1` and so on it says `7 ≤ x`,
and when one value is left it says so. If a region may be too short, the run splits on an input with few values
that its length depends on, and reads powers and constant tables at the known value. High bits set above a small number become a sum.

The search itself is untrusted. If it makes a mistake, Lean rejects the module. The Python code that copies the
bytes, the entry address and the parameter kinds of the ELF into `target` is trusted. The function is the one named
`cc2lean_<id>`, and an ELF without that symbol is refused.

## Limits

* Loops are unrolled and paths are not merged. A loop must have a bound that `pre` gives. A copy whose length is an input costs one path
  per length, and two such lengths multiply. About 100,000 instructions over all paths fit in five minutes, less if the
  contract speaks about long regions. `--steps` stops a run earlier.
* `--limit` (300 seconds) and `--memory` (6 GB) apply to the whole attempt. Nothing is retried.
* An address must stay within one region, the frame or one data segment, at an offset that the facts bound.
* Equations that need reasoning about products of unknown words, or about XOR beyond bytes and masks, often stay open.
* `inconclusive` means that no proof was found. It says nothing about the function. `cause` gives the first obstacle.
* Instructions come from the literal bytes of the code segment, not from data memory. The premises don't mention
  a copy of the code in memory, so the theorem doesn't speak about code that is overwritten while it runs.
* Time and interrupts aren't modelled. The machine is the one that the rest of this repository uses.
* Regions don't overlap each other. A contract that allows aliasing isn't covered.

## Measuring a cohort

```sh
python3 benchmarks/contracts/run.py dev-v1 --out build/cohort --row row.json
```

This builds, imports, compares and proves every contract of a frozen cohort and writes its scorecard row.
[Its README](../benchmarks/contracts/README.md) says what each number means and how a contradiction is found.

[The test](../tests/contract.sh) proves a function that calls through a table. It also checks that a wrong
result, a region that may be too short and a precondition without inputs aren't proved.

## Result on the shared development cohort

[The row](../benchmarks/contracts/rv2lean-rv32imc-dev.json) records one run at `4873a14` over the 50 development functions. All 50 were
imported and agree with Unicorn on their 200 samples. 27 theorems were proved, each for all inputs in `pre`. For three functions
the search found an input that breaks the contract. The other 20 are inconclusive, with the first obstacle in `cause`.
Two of those 20 are contradicted as well, by the earlier separate check. The general search
doesn't find that, so this row doesn't claim it.

The rules were developed on these functions, so the count says nothing about how the command does on new ones.
