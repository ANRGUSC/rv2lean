# Why 84 development functions lacked a summary

Starting from [716/800](LATE.md), two targeted retries produced **12 new
Lean-checked summaries**, bringing cumulative coverage to **728/800 (91%)**.
483 have no explicit path refusals and 245 are restricted. All 12 gains
are restricted. This measures the existence of an inhabited input domain,
not the fraction of inputs handled or correctness of the intended algorithm.

[Per-function diagnosis](diagnosis.csv) · [Retry measurements](memory.csv) ·
[Recompute historical totals](history.py)

## What stopped the original attempts

The final Z3 or memory retry can obscure an earlier returning path. For each
unresolved function we replayed the original refinement search from the
same hash-checked ELF. This separated 48 functions with no accepted probe,
35 with returning probes rejected during layout checking and one prior timeout.
The table assigns one primary observation per function. Multiple barriers
can occur on different paths.

| Primary observation before the new retries | Cases | Recovered | Left |
|---|---:|---:|---:|
| Unresolved indirect transfer (JALR) | 17 | 0 | 17 |
| Unknown branch condition followed by a path outside the selected graph | 17 | 0 | 17 |
| Loop with no candidate decreasing measure | 16 | 0 | 16 |
| Return discarded at the 24-field limit | 11 | 3 | 8 |
| Stack-relative read above modeled RAM | 9 | 9 | 0 |
| Probe exhausted its step allowance | 7 | 0 | 7 |
| Unsupported link register | 4 | 0 | 4 |
| Load address register unknown during layout checking | 2 | 0 | 2 |
| Earlier 600-second timeout on mbedtls_sha1_ret | 1 | 0 | 1 |
| **Total** | **84** | **12** | **72** |

For probes, a return discarded at the field limit takes priority. Otherwise
we report the most frequent stop reason and its most frequent PC. The step
limit PC is the next instruction. The CSV retains all stop counts. A count
of zero returns excludes over-limit proposals. The timeout designation comes
from the archived run. We replayed its probe search only.

For the 35 layout failures we instrumented a private copy of the Lean
checker and replayed 217 rejected candidate checks. The first rejection
class was consistent across candidates for each function. The PC is the
blocked instruction, which can be downstream of the original loss of
information. Load-base failures and the timeout lack a localized PC.
The diagnostic copy stops at screening and never emits accepted proofs.

## Memory findings

* **Stack arguments.** The old witness placed the initial stack pointer at
  1,048,576, one byte beyond the last valid address. Space for downward
  stack growth was available, but a word load at offset zero or greater
  failed. For example, the first instruction of `mbedtls_ccm_star_encrypt_and_tag`
  loads a caller-supplied word at offset zero. Moving the initial stack
  pointer down 256 bytes keeps 16-byte alignment and leaves the modeled
  RAM size unchanged. This recovered seven Mbed TLS and two Zstandard cases.
* **Public memory fields.** Eleven functions had at least one returning
  execution discarded by the producer. With a limit of 128 fields,
  `mbedtls_aes_crypt_ecb` and `mbedtls_aes_crypt_cfb8` each used 31 fields,
  and `mbedtls_psa_get_stats` used 64. Five LVGL functions advanced to
  layout rejection, two functions still had no accepted probe and
  `mbedtls_des3_set3key_dec` reached the 120-second deadline.

| Retry | Attempts | New totals | CPU s | Summed wall s | Max RSS KiB |
|---|---:|---:|---:|---:|---:|
| Stack | 9 | 9 | 39.901 | 40.897 | 931248 |
| Fields | 11 | 3 | 122.333 | 242.315 | 1141656 |

These are incremental measurements with up to three workers. They exclude
diagnostic runs. The timeout can undercount child CPU and RSS. See
[measurement definitions](ADAPTIVE.md#resource-measurements). We reused
earlier successes, so the cumulative result is not a fresh timing run
on 800 cases. No evaluation functions were used.

## Next experiments

1. Trace which operation first lost the branch operand in the 17 omitted-edge
   cases. The current checker conservatively invalidates an overlapping
   word on narrow writes. Test byte tracking and explicit branch joins
   separately. An unknown condition can require both arms to succeed.
2. For the 16 loop refusals, distinguish single traversals from repeated
   iterations before investing in rank inference. A ranking failure can
   occur before the checker sees a memory access inside the loop.
3. For the 17 unresolved jumps, classify callback parameters separately
   from dispatch tables. A callback assumption alone cannot count as a
   total summary under this benchmark.

## Reproduce

After the [locked build](README.md#rebuild), run from the repository root.

```sh
lake build
python3 benchmarks/corpus/diagnose.py --jobs 3
diff -u benchmarks/corpus/{,build/}diagnosis.csv
python3 benchmarks/corpus/memory_retry.py --jobs 3
python3 benchmarks/corpus/memory_retry.py --check
python3 benchmarks/corpus/history.py
```

The first command after the build creates a temporary instrumented copy
under the corpus build directory. The retry script uses the ordinary,
unmodified Lean library and the committed diagnosis. It writes
`build/memory.csv`, checks the emitted proofs against the ELF and records
proof digests. The standalone check validates the archived ledger without Lean.
Timing and resource failures may vary by host. In a separate adaptive
spot check, the standard stage succeeded on the same ELF for
`mbedtls_psa_get_stats` in 29.896 s with a whole-state inputs certificate.
The archived standard run had rejected it. We kept the field retry in the
table for comparability. This function counts once, and we cannot attribute
its success uniquely to the higher field limit.
