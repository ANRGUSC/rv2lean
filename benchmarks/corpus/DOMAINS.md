# Extending automatic summaries beyond the initial corpus

[How to run the extractor](../../docs/contracts.md#exploring-additional-input-domains) · [Frozen implementation](https://github.com/ANRGUSC/rv2lean/commit/388467e6aee3bf031e14086d8d188f7a27ed6790) · [Development ledger](dev-domains.csv) · [Fresh ledger](fresh-domains.csv)

A successful result here is a Lean proof about the machine code under
the generated entry condition. The first number to compare is the count
**without blocked paths**. This includes the standard summaries and any
new ones where no reachable structured fragment explicitly refuses an
instruction. It still admits conditional domains. The other category
requires a restricted domain that excludes one or more explicit refusal
sites. Adding both measures how often a developer can obtain *some*
proved total summary. None of these percentages measures the fraction of
valid inputs covered, or the correctness of the library's intended behavior.

## Development

| Project | Functions | Standard | No blocked paths | Restricted | Combined |
|---|---:|---:|---:|---:|---:|
| cJSON | 25 | 17 | 19 | 5 | 24 |
| libyaml | 14 | 14 | 14 | 0 | 14 |
| littlefs | 12 | 1 | 3 | 4 | 7 |
| lua | 82 | 29 | 52 | 14 | 66 |
| lvgl | 240 | 68 | 75 | 40 | 115 |
| lz4 | 39 | 21 | 29 | 0 | 29 |
| mbedtls | 240 | 97 | 151 | 58 | 209 |
| nanopb | 26 | 2 | 3 | 14 | 17 |
| zstd | 122 | 77 | 88 | 12 | 100 |
| **All** | 800 | 326 | 434 | 147 | 581 |

The standard pass covered 40.8%. With exploration the share without explicit refusals was **54.25%**. Including restricted proofs brought it to **72.6%**. Of the 255 gains, 154 were previously rejected, 70 had guarded definitions, 29 had only whole-state proofs and two had an error or timeout. Among the other 219 functions, 191 had unsuccessful proposals, 17 encountered errors and 11 timed out.

The [previous results](CONTRACTS.md) concern the same 800 development
functions. All original total summaries were replayed. Two replays failed
during the initial build and both passed on a clean retry. The remaining
474 functions received an exploratory attempt. During development we also
tried longer probes when the default search did not return and focused
recovery when an ordinary structured graph could not be built. For
smaller graphs up to 256 instructions with a returning proposal but no
certificate, we also tried focusing the proof. The ledger records each
attempt separately. Only one successful certificate can count per function.

Development was iterative. Early exploratory attempts used a smaller Lean
memory limit and could report unsuccessful witness checks generically
as rejections. The frozen implementation uses a single Lean worker and
a 1,600 MiB limit on exploratory witness trials and surfaces unexpected
checker failures separately. A concurrent run or a replay with a different
worker count can change resource failures. The development count is a
cumulative engineering result. Use the fresh evaluation for a fixed test.

## Fresh projects

| Project | Functions | Standard | No blocked paths | Restricted | Combined |
|---|---:|---:|---:|---:|---:|
| libtomcrypt | 59 | 26 | 34 | 2 | 36 |
| miniz | 37 | 19 | 21 | 8 | 29 |
| mpack | 71 | 21 | 21 | 48 | 69 |
| parson | 26 | 16 | 21 | 5 | 26 |
| yyjson | 7 | 2 | 2 | 0 | 2 |
| **All** | 200 | 84 | 99 | 63 | 162 |

The standard pass covered 42.0%. With exploration the share without explicit refusals was **49.5%**. Including restricted proofs brought it to **81.0%**. The second stage added 78 proofs and finished with 32 rejections and six errors. All failures remain in the denominator.

MPack accounts for 48 of 63 restricted successes and had no gain without blocked paths. On LibTomCrypt and Parson, the stricter count grew by eight and five respectively. These differences make the aggregate sensitive to project mix.

The [new sample](fresh.jsonl) is independent of the original 800+200.
The five projects were selected for portable C builds under the same
RV32IM toolchain. [The builder](fresh.py) records repository revisions,
compilation flags and the deterministic selection rule. We excluded
duplicates by symbol, prelink bytes, linked entry bytes and full ELF digest
across all 1,200 rows. Upstream libraries can still share algorithms,
compiler idioms and callees. The original 200 held-out cases were left out
of this development cycle. Do not combine their earlier results with these.

We fixed the producer and [two-stage evaluation](evaluate.py) before
examining the fresh results. Each function first received ordinary
`--auto`. Only a non-total result triggered a second attempt with
`--auto --explore --search-steps 8192 --require-summary`. No focused
retries or function-specific hints were used in this evaluation. The
search can take up to three candidate descriptions through Lean within
one invocation. Each invocation had a 90-second wall-clock limit,
including startup. Three workers shared the host with development jobs.
This comparison measures additional coverage when spending more effort.
It does not hold runtime equal or isolate the effect of individual rules.

## What the witnesses show

| Additional automatic proofs | Development | Fresh |
|---|---:|---:|
| New summaries | 255 | 78 |
| Register and size conditions only | 27 | 3 |
| Exposes memory descriptors | 228 | 75 |
| Contains inferred read-only pointer slots | 41 | 0 |
| Has at least one generated loop rank | 118 | 34 |
| Selected text exceeds 768 bytes | 51 | 27 |
| Descriptor witness uses fill word 16 | 162 | 68 |
| Probe wrote at least one byte | 182 | 57 |
| Probe took ≤8 instructions and wrote no bytes | 41 | 15 |
| Median probe steps without blocked paths | 33.5 | 122 |
| Median probe steps with restrictions | 18 | 36 |

The 15 short, write-free probes on fresh projects are a reason to check the domain against an intended workload before using a proof. A larger instruction count or a store alone also does not establish useful behavior.

Every new summary generated by exploration includes a Lean theorem
exhibiting a concrete admissible input and a second theorem quantified
over **all** inputs satisfying the condition. Any external execution
used to find a witness is untrusted. Its observed instruction counts
and distinct written byte counts in the ledgers are diagnostics only.
They include stack traffic, and a short return may be a valid fast path
or an API error. A pattern of 16 repeats a little-endian word with three
zero bytes. Addresses can also refer to unaligned or overlapping windows.
A zero fill can include patches for table slots. The witness does not
establish coherence with the whole ELF data image.

## Remaining obstacles

Each count below is the number of restricted successes with at least
one refusal of the specified kind. A function can have several reasons.

| Reason for explicit refusal | Development | Fresh |
|---|---:|---:|
| Unresolved indirect call or jump | 69 | 53 |
| Callee outside the selected span budget | 33 | 24 |
| No loop ranking candidate | 31 | 11 |
| Outside the focused path | 24 | 0 |
| Non-ABI link register | 1 | 0 |

The highest priority is to verify more indirect destinations using
inferred sets of callable targets and reusable contracts. Other targets
include disjoint callee images, richer loop measures and reducing the
cost of kernel evaluation on larger functions. These counts describe
the proved restricted summaries only. A function with no successful
summary can fail before the producer even has a graph to inspect.

## An application theorem for an indirect call

The Mbed TLS image for `mbedtls_platform_zeroize` loads a pointer from
`0x21038` and jumps to `memset` at `0x2001c`. The automatic transformer
has a nonempty input domain. The additional, hand-written
[zeroization proof](Zeroize.lean.in) states a stronger property without
assuming acceptance by the automatic checker.

For every entry with zero return link, an in-bounds destination and
no RV32 wraparound, the compiled code terminates, returns with the original
destination in a0 and preserves the ABI frame. For nonzero length the
four-byte slot must be readable and the effective target must equal the
helper address after clearing bit zero. For zero length the theorem needs
no assumption about the slot. The loop proof inducts on remaining bytes
and uses the generated register invariant for the return link.
`Clear.erase_get` states that the final RAM reads zero throughout the
requested interval and is unchanged everywhere else. The destination
may overlap the slot in the separate ordinary RAM model. This proof
does not address physical flash permissions, caches or residual copies.
The hand-written proof adds no points to either table.

## Reproduce

Use the [corpus toolchain](README.md#rebuild) and the repository's pinned
Lean release. Build the original corpus first for the development replay.
The fresh builder only needs the original manifests to check duplicates.
From the repository root run

```sh
d=benchmarks/corpus
python3 "$d/fresh.py"
python3 "$d/evaluate.py" --jobs 3
python3 "$d/domains.py" fresh --record
python3 "$d/domains.py" dev --repeat --jobs 3
"$d/zeroize.sh" --rebuild
```

The fresh recording command rewrites its CSV after auditing local
artifacts. Use a scratch checkout for new results. The development
replay follows the attempts in the published ledger and writes
`build/dev-repeat.csv`. To check both tables without rebuilding the
images, run `python3 benchmarks/corpus/domains.py dev` and the corresponding
`fresh` command. Generation of either ledger requires matching the entire
selected Lean instruction image against the locked ELF, checking result
labels, restrictions and proof names, and rejecting duplicate wins.
The CSV checks alone do not rerun Lean.
