# Measuring a frozen contract cohort

```sh
pip install -r requirements.txt unicorn==2.1.4
python3 benchmarks/contracts/run.py COHORT --out build/cohort --row row.json
```

`COHORT` is a folder with the layout of the [CC2Lean](../../vendor/CC2Lean.lean) development set: `contracts/<side>/<id>/` with `contract.json`,
`Contract.lean` and a C or Rust shim, `samples/<id>.bin`, `kit/support/`, and one JSON file that lists the functions and
their pinned projects. The command writes one scorecard row and needs a clean checkout, because the row names a commit.
It needs Lean 4.35.0, clang and lld 18 (`CLANG`, `LLD`), rustc with the target `riscv32imc-unknown-none-elf`, `qemu-riscv32` and network access for the
project sources, or a folder that holds them (`--sources`). `--only ID ...` tries a few functions.

For each function:

| Stage | What happens | In the row |
|---|---|---|
| build | The shim is compiled for RV32IMC with the kit's flags and linked to one ELF file | `elf_sha256`, `absent_symbols` |
| import | `lift.py --reached --state-only` imports all code the entry can reach. Lean checks the module, and its bytes are compared with the file | `import` |
| prove | [`prove-contract`](../../docs/prove-contract.md) looks for the theorem over the same file | `label`, `theorem`, `cause` |
| judge | [Judge.lean](Judge.lean) reads the compiled theorem in a process of its own, without elaborating the contract file. The kernel checks it again. The target must be the one that the judge writes again from the ELF file, both claims must be the general ones, and only the three standard axioms may occur | `frame`, the stack bytes that the theorem asks for. A refused theorem is `inconclusive` |
| compare | The imported model and Unicorn run the 200 samples. Exit, PC, all registers and all of RAM must agree | `agree`, `disagree` |
| admit | Lean counts the samples that satisfy `pre` of a proved contract | `admitted`, or `admitted_conditional` |
| search | Only without a proof: look for an input that breaks the contract | `searched` |
| refute | Only with such an input: Lean checks [`¬ Meets target contract`](../../docs/prove-contract.md#a-contract-that-the-bytes-do-not-meet) from it, and the judge checks that statement and its axioms | `lean_refuted`, and `theorem`, `frame` or `refute_cause` |

`forms` runs 200 vectors for each instruction form of the [frozen list](rv32imc.json) on the model and in Unicorn.

**Contradicted** needs a concrete input. `input` says where it came from (`sample`, `given` or `searched`), and `lean_refuted` whether Lean also proved the negation of the contract from it. An input for a
function in the file that `CC2LEAN_COUNTEREXAMPLES` names is tried before the search, and must pass the same test. The search takes the samples and random changes of them (edge values, cut, grown or
overwritten regions) for at most 90 seconds. Lean evaluates `pre` and drops the inputs outside it. The rest run on the model. If `post` is false afterwards
and Unicorn ends in the same state, the label is `contradicted`. A run that traps isn't counted. The input goes to `evidence.json` in the work folder and never into the row, because it may show a
fault of another project that is not public yet. The search looks at neither the function nor its contract text. It can miss a
contradiction, and then the label stays `inconclusive`. `searched` gives the number of inputs in `pre` that were tried, or the error that stopped the search.

`unsupported` means that the build or the import failed. Functions without a contract or with a failed stage stay in the row with their cause.
`cause` names the first obstacle in fixed words. The full text is in the work folder.

**Limits:** two functions at a time, two cores each. Proof, import and comparison have 300 seconds and 6 GB each. There is no second try.
If a sample breaks a contract that was proved, the function is `inconclusive` and the cause names a fault in the tool.
Each result is also written to `rows/ID.json` in the work folder as soon as it exists. Compiler messages, symbol names and contract terms stay in the work folder.

[`rv2lean-rv32imc-dev.json`](rv2lean-rv32imc-dev.json) is the row of the development set. The prover was developed on these functions, so its count says nothing about new ones.
