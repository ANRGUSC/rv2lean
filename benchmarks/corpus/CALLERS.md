# Certificates that hold for every caller

An ordinary certificate starts with `ra = 0` and stops at PC 0, so a jump through
a null pointer counts as a return. [`--every-caller`](../../docs/contracts.md#returning-to-every-caller)
asks for more: one result for every aligned return address outside the program.
This page counts which existing certificates get that theorem.

**This is a development result.** All functions were disclosed before this work. No
published count changes. Those keep the ordinary definition.

| Set | Certificates | Every caller | No extra premise | With `callerConditions` | Not extended |
|---|---:|---:|---:|---:|---:|
| Bundled functions | 18 | **18** | 18 | 0 | 0 |
| Development, first 200 functions, adaptive | 193 | **191** | 65 | 126 | 2 |
| The same 200 functions, joined | 194 | **192** | 0 | 192 | 2 |

- **Bundled.** 16 functions leave ra alone and use the general theorem. The two with a
  call are proved by hand, on RV32IM and RV32IMC, for every stack frame in RAM.
- **Development.** These are the adaptive certificates of [WIDER.md](WIDER.md), byte for
  byte. Seven of the 200 functions have none. Of the 191, 106 have no refused path and 85 are
  restricted to some paths, as before.
- **Joined.** These are the wider certificates of the same page. Six functions have none.
  The joined form always carries the premise, also where the adaptive one needs none.
- **No extra premise** means the whole domain of the ordinary certificate.
- **With `callerConditions`** the domain can be smaller. Each module proves that some entry
  state meets all conditions. The witness is the one that the certificate already had.
- **Not extended.** `LZ4_compress_fast` and `LZ4_compress_default` clear a 16 KB table one
  byte at a time. The check follows all 65,732 instructions of the witness and passes the
  6 GB limit. No certificate failed because its witness did not return to the caller.

Every theorem uses at most `propext`, `Classical.choice` and `Quot.sound`. A module took
3 s at the median and 19 s at the 90th percentile to check as a whole, ordinary proofs
included, with three jobs on a shared 4-core machine. The joined modules took 3.5 s and 30 s.

## What the extra premise costs

It is needed. A caller can pass a pointer to the saved return address, and a zero
stored there sends the function to 0. The ordinary certificate can admit that state.
[The test](../../tests/every.sh) shows one.

A side check looked at sampled inputs of the 128 functions that need the premise. 90 had
at least one sampled return. The check was given the words that each run
reads. Of 3,425 returning inputs, 3,063 passed. The other 362 leave the code that the
certificate selected, so the certificate itself does not cover them. None was refused for
the return address. This used a compiled copy of the check that is not in the
repository, so treat it as an observation.

## Reproduce

```sh
# One module
bin/rv2lean app.elf build/Selected.lean --symbol selected --adaptive --witnessed --every-caller

# The table. MODULES holds the adaptive certificates, named as in WIDER.md.
python3 benchmarks/corpus/callers.py SET.jsonl MODULES callers.csv --jobs 3
python3 benchmarks/corpus/callers.py SET.jsonl JOINED callers.csv --jobs 3 --joined
```

[Every function](callers-dev.csv) · [Joined](callers-dev-joined.csv) · [Bundled theorems](../../tests/EveryReturn.lean) ·
[Issue 20](https://github.com/ANRGUSC/rv2lean/issues/20)
