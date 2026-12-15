# Indirect calls and switch tables on the development split

We scanned the 800 pinned development ELFs and ran two targeted experiments.
The [per-function ledger](dispatch.csv) separates conditional interface
proofs from automatic summaries. No held-out outcomes were used for tuning.
The [previous full scores](DOMAINS.md) remain historical results.

| Selection rule | Cases | Proofs with no blocked PC | Proofs with blocked PCs | Rejected | Checker errors |
|---|---:|---:|---:|---:|---:|
| Unresolved JALR in the selected entry body | 31 | 24 conditional | 5 conditional | 2 | 0 |
| Inferred indexed table in the explored graph | 41 | 21 automatic | 16 automatic | 3 | 1 |

The cohorts use different selection rules. A JALR can be a returning
call, a tail jump or a computed branch. Each row uses a sized function
from the original manifest. The table cohort may include a switch inside
a reached helper. Neither rule establishes how many indirect transfers
exist in a complete firmware image.

## Callbacks

For **29 of 31** functions Lean checked the caller under a typed callback
contract. The caller must supply an implementation proof on the same
machine, satisfy its destination guard and pass the layout checker.
Five of these callers have other blocked instructions. No automatic
nonemptiness or implementation coverage is claimed for this cohort.
The two failures were an earlier callee outside the span budget in
`mbedtls_debug_print_msg` and a loop without a rank in
`lv_img_decoder_get_info`. Both prevented generation of a reachable
callback contract.

The [separate-image example](../../tests/Linked.lean.in) actually discharges
the contract using a compiled loop helper. It proves a result of 8 for
input 255. [The regression suite](../../tests/dispatch.sh) also exercises
a mutable table with repeated entries and different write footprints,
a negative JALR offset, a source register aliased to the link, and a
tail callback obtained from a record.

## Tables

Of the **21 automatic summaries without a blocked PC**, 19 previously
needed explicit path exclusions and two had no total summary. All 37
successful results have kernel-checked nonempty domains. Just **8 of 37**
selected probes traversed an inferred table. The remaining witnesses
can enter other paths, including early exits. The last CSV column records
a producer observation. Only the Lean theorems certify behavior.

The three rejections were two missing returning probes and an unsuccessful
layout proof for `luaC_barrier_`. Its earlier restricted proof was recovered
in a separate `--focus` run. The ledger uses the same unfocused run for
every table case. Lean could not reduce the layout check for
`ZSTD_CCtx_setParams`. That failure is included in the denominator.

### A proof covering all six choices

For [Zstandard's compiled parameter getter](Parameters.lean.in), Lean
proves that for each parameter from 1000 to 1005 a matching entry state
exists. For every state matching that layout the machine terminates,
returns zero, respects the register frame and preserves RAM outside
bytes 8 through 11. Each layout fixes the public argument registers,
the stack pointer, a 1 MiB minimum RAM size and the relevant table word.
The context pointer is 256. The contents of the context are unconstrained.
The checker computes a known return value and an exact four-byte write
footprint for each arm. The theorem leaves the numerical value written
to the output unspecified. The [replay](parameters.sh) checks the six
table words against the pinned ELF.

## Reproduction

After [building the corpus](README.md#rebuild), run from the repository root

```sh
d=benchmarks/corpus
python3 "$d/dispatch.py" --jobs 4
diff -u "$d/dispatch.csv" "$d/build/dispatch.csv"
"$d/parameters.sh"
python3 "$d/symbols.py"
tests/dispatch.sh
```

The driver invokes the public CLI with `--auto --open-calls` for the
callback cohort and `--auto --explore --require-summary --search-steps 8192`
for the table cohort. Each attempt has a 90-second process limit. The
driver checks the digests, certificate names and exact selected instruction
bytes. Resource failures can vary across machines. The lighter
`python3 benchmarks/corpus/dispatch.py --check` validates ledger structure
and cohort counts only.

In a local [index comparison](symbols.py), the fixed-width ELF32 scan
took 0.306 CPU seconds across all 800 files and the pyelftools symbol
iterator took 9.249 seconds. Names, sizes and data boundaries agreed on
every file. Timing covers only symbol indexing, excluding file reads,
ELF construction and Lean checking. This is a local measurement with
pyelftools 0.33, with no claimed end-to-end speedup.
