# ESP32 component benchmark

Can RV2Lean lift production routines compiled for RV32IMC? This corpus exercises
15 unmodified C and C++ functions from Espressif. Each compiler and optimization setting produces one
multi-function ELF with separate code, read-only and writable load segments.
The tests execute that same ELF in QEMU and select individual functions for Lean.

| Compiler and flags | Functions | Total summary | Guarded | State-only | Rejected |
| --- | ---: | ---: | ---: | ---: | ---: |
| GCC 14.2.0 `-Os` | 15 | 15 | 0 | 0 | 0 |
| GCC 14.2.0 `-O2` | 15 | 15 | 0 | 0 | 0 |
| Clang 19.1.7 `-Os` | 15 | 15 | 0 | 0 | 0 |
| Clang 19.1.7 `-O2` | 15 | 15 | 0 | 0 | 0 |
| **All compilations** | **60** | **60** | **0** | **0** | **0** |
| **Distinct entry byte sequences** | **46** | **46** | **0** | **0** | **0** |

Each row of 15 includes 11 summaries proved without supplied layouts and four proved under [public layouts](layouts/). The same four layouts work on both compilers at both optimization levels. Omitting them reproduces the [earlier split](https://github.com/ANRGUSC/rv2lean/tree/7c133bd642517ad803812e8c875c80056507c83f/benchmarks/esp32) of 44 total and 16 guarded summaries.

Repeated builds can produce identical function bodies. [The comparison](compare.py)
groups the raw bytes in the sized entry symbol, excluding any additional
callees. It finds 29 distinct bodies from GCC and 17 from Clang. The grouping
measures code diversity only. Each image still gets its own proof, since placement,
data and callees can differ. A group with conflicting outcomes would be reported
as mixed by the comparison script.

## Power-of-two helpers

The application theorem
`Espressif.both_binaries` in [Power.lean](Power.lean) proves that **for every
32-bit input** both machine functions return 1 exactly when there exists a
natural number `k` with `n = 2^k`, and 0 otherwise. It uses Lean's
`Nat.isPowerOfTwo` and checks transitive axiom dependencies. The theorem applies
to the generated machine images with the RV2Lean entry convention and return
address zero. Both routines return with the callee-saved frame, memory and
event history unchanged. The result includes the high-bit-only word at the machine level.
No claim about C++ signed overflow is needed.

A second theorem, `Espressif.exponent_binaries`, covers the two compiled
`dsp_power_of_two` loops for every input. For nonnegative signed words they
return Lean’s `Nat.log2`, including zero at input zero. For negative words the
arithmetic right shift retains the sign bit and the search exhausts its 32
iterations, returning zero. GCC branches back to the counter update on a
nonzero shift. Clang branches directly to the return on a zero shift. The
[early-exit proof generator](../../tools/early.py) handles both orientations.

## Strided vectors

The [initial release](https://github.com/ANRGUSC/rv2lean/tree/55f7b0492237b57037afca779a6e2c823f890a5f/benchmarks/esp32)
proved one helper per compiler. [Adding the exponent loop](https://github.com/ANRGUSC/rv2lean/tree/06df422bba977b82bfffb667e3791fe769533ded/benchmarks/esp32)
brought the total to two per compiler. The same `-Os` ELF digests now yield **eleven total summaries per compiler**. The independently built `-O2` images reach the same coverage. The seven vector routines implement signed addition, subtraction and
multiplication on 8-bit and 16-bit elements, plus scaling a 16-bit stream.

[The generator](../../tools/stride.py) follows one or two load streams, the expression
feeding a store and two or three pointer updates. GCC tests an ascending index at the header
under `-Os`. Under `-O2`, GCC guards entry and compares the incremented index
with the bound at the latch. Clang guards entry and decrements the count
at the latch. The generated proof uses the remaining element count as a
decreasing measure in both cases. No symbol names select the rule.

[Vectors.lean](Vectors.lean) checks each pair against one specification.
It sign-extends the inputs, combines them in 32 bits, applies an arithmetic
shift and stores the low byte or halfword. The theorem covers all non-null
initial pointers, counts from 1 through 2³¹−1, and strides for which each
access satisfies [Safe](../../RV2Lean/Stride.lean). A zero stride is allowed,
as is aliasing. The result includes the status, preserved registers, exact
final memory and ordered events. The frame theorem protects every byte
outside the output footprints. These are machine-level theorems under the
RV2Lean calling convention. The null-pointer and nonpositive-count paths
remain covered by the state transformer.

For example, start with RAM `[0, 2, 7, 3]`, read consecutive bytes from address
1, repeatedly read address 3, and write two sums from address 2 with no shift.
The first sum overwrites 7 with 5. The second sum therefore uses 5 and writes
8. Lean checks that the resulting RAM is `[0, 2, 5, 8]`.

## Multiplication by a constant

[Scale.lean](Scale.lean) checks `dsps_mulc_s16_ansi` from the same images.
The generated definition reads a signed halfword and multiplies by the
loop-invariant argument. GCC uses SRAI and Clang uses SRLI, both by 15.
Only the low 16 bits are written. The proof shows that these bytes agree
for every product. [map_agreement](../../RV2Lean/Stride.lean) lifts this
to equal final RAM over arbitrary valid strides, counts and overlapping
buffers. Each generated theorem specifies its own sequence of events,
since the store event records all 32 source bits. The contract requires
positive signed counts and non-null starting pointers. `Pair.of_spans`
derives access safety from two affine ranges. `Pair.frame` preserves
every byte outside the output footprint.

## Signed dot product

[Dot.lean](Dot.lean) specifies `dsps_dp_s8_ansi` as an integer sum of signed
byte products, reduced modulo 2³² once at the end. [The extractor](../../tools/reduction.py)
recovers the two input streams, the accumulator expression and the exit test
from either a moving pointer with an end address or an ascending index.
The proof covers both compiler outputs at both optimization levels.

[`ValidRanges`](../../RV2Lean/Reduction.lean) requires a positive signed count,
two in-bounds streams with nonwrapping end addresses and a valid four-byte
output. All reads precede the store. Input and output regions can overlap,
and `Reduction.frame` preserves every byte outside the store. A separate
[XOR checksum](../../tests/reduce.c) exercises another accumulator operation.
The regression test changes XOR to addition in its generated definition
and requires Lean to reject the changed certificate.

## Camera conversion and nested loops

[The previous baseline](https://github.com/ANRGUSC/rv2lean/tree/16a8ba10884282b17579f5ed7760a96d88c29175/benchmarks/esp32) counted 40 total summaries and 20 state-only lifts. With unchanged ELF digests, all four `yuv2rgb` builds now have a total memory transformer. [The proof](../../RV2Lean/Domain.lean) derives a sufficient condition from the entry registers and RAM size. It checks access ranges on both arms of branches, quantifies over possible load values and checks the return address. The caller supplies the memory contents.

[Camera.both_binaries](Camera.lean) proves termination, ABI frame preservation and agreement with each compiler's generated transformer for **all 16,777,216 possible YUV triples**. The return address is zero, the three output bytes must fit in RAM without address wrap and the flat RAM model must extend through the table. The end address (exclusive) is `0x3c010a1c` for GCC and `0x3c010a1a` for Clang. Those addresses refer to the flat model. The hardware maps the table in DROM. Other registers, incoming log, RAM contents and possible output overlap are unconstrained. The `rv_domain_bounds sample` tactic follows the supplied ABI layout, removes overwritten register expressions and checks address arithmetic using the input ranges. Proving the intended color conversion also requires relating the DROM table to the ELF and specifying clipping and rounding.

The other 16 builds use [structured functions](../../RV2Lean/Flow.lean) with a proved domain. They use register values, RAM and events with no PC dispatch or fuel. The producer factors the control-flow graph into branches, ranked loops and proved calls. A call proves a segment ending at the saved link address. The matrix-vector loop composes the signed byte dot-product segment each iteration. The 16-bit matrix product nests three loops. The GCC size-optimized version calls both libgcc helpers and reloads an outer bound after the loop header. Here the variant measures distance to the signed endpoint.

## Certifying a layout

For the matrix-vector product, the [input file](layouts/dspm_mult_mxn_1xm_int8_ansi.json) is short.

```json
{"size": 176, "sp": 176, "args": [1, 7, 12, 2, 3]}
```

`size` is the minimum length of flat RAM in bytes. `sp` is the initial stack pointer. `args` lists consecutive register values starting at a0, up to a7. Here the three buffers start at offsets 1, 7 and 12 and the matrix has two rows and three columns. The return link is zero. Other registers, the incoming event log and RAM contents are arbitrary. Only the [2D filter](layouts/dspi_dotprod_u8_ansi.json) also specifies `words`, a list of nonoverlapping `[address, value]` pairs for little-endian descriptor words. Pixel data remains arbitrary.

The [Lean checker](../../RV2Lean/Layout.lean) tracks known values and the identities of saved registers. It invalidates overlapping words after a partial store. It follows branches, verifies a decreasing rank on each back edge, checks load and store bounds, checks return targets and verifies restoration of the ABI frame. An unknown branch operand or address causes rejection. This is a sufficient check and can reject safe functions. Its cost grows with the iterations for a given shape.

The generated `accepted` theorem verifies the layout once. For every state satisfying `certifiedLayout.Entry`, `transform_correct` then proves finite return with the result, RAM and event trace of `transform`. Callers can reuse `summary_correct` for other layouts by proving `accepts l = true`. No successful concrete execution is required as a hypothesis.

[Runs.lean](Runs.lean) witnesses every entry predicate with a smoke input and checks a second layout per build. Its separate numerical proofs check zero status and expected output bytes on the reference inputs, including matrix results `[6,18]` and `[14,20,30,44]`. The `*_memory` theorems use `transform_frame` to prove that every byte outside the output slice and the reserved stack region `[80,176)` stays unchanged for all matching inputs, including larger memories. The checker records each store as an address and byte width. `Flow.Layout.within` checks this list against the permitted regions. The remaining numerical task is to prove the independent formulas for arbitrary data.

## Reproduce

Run from the RV2Lean root with its Lean toolchain, Python 3.11+ and Python
dependencies installed. The reference build used Debian's
`gcc-riscv64-unknown-elf` with C++ support and libgcc, `clang-19`, `lld-19`
(19.1.7), `qemu-user` (10.0.13) and Git. GitHub access is required on the first run.

```sh
python3 benchmarks/esp32/run.py
python3 benchmarks/esp32/run.py --opt-level O2
python3 benchmarks/esp32/compare.py
```

For a fast compile and QEMU test use `--smoke-only`. Each full run
runs `bin/rv2lean --esp32-c3 --symbol` once per compiler and symbol, checks the
application proofs and their transitive axiom dependencies, and compares
ELF hashes and lift reports against [results.json](results.json) or
[results-O2.json](results-O2.json). Build artifacts, Lean files, per-symbol logs,
CFG reports and `actual.json` remain in `benchmarks/esp32/build/` for `-Os` and
its `O2/` subdirectory for `-O2`. An unexpected Lean
failure or timeout stops the run. To review a different compiler or lifter,
use `--write benchmarks/esp32/build/candidate.json` and inspect the differences
before changing the baseline.

After the default run, inspect the caller with its real callee.

```sh
d=benchmarks/esp32/build/gcc
bin/rv2lean "$d/esp32.elf" "$d/Matrix.lean" --esp32-c3 \
  --symbol dspm_mult_mxn_1xm_int8_ansi --include dsps_dp_s8_ansi \
  --layout benchmarks/esp32/layouts/dspm_mult_mxn_1xm_int8_ansi.json \
  --require-summary --report "$d/Matrix.json"
```

## Provenance and scope

| Pinned source | Workload |
| --- | --- |
| [ESP-DSP at 84c1e1a](https://github.com/espressif/esp-dsp/tree/84c1e1abdc8cac1e72d788c7a21c4cb5817b04c4/modules) · [Apache-2.0](https://github.com/espressif/esp-dsp/blob/84c1e1abdc8cac1e72d788c7a21c4cb5817b04c4/LICENSE) | Two C++ power-of-two helpers, seven strided integer vector operations, three dot products including a 2D image filter, matrix-vector and matrix-matrix multiplication |
| [esp32-camera at 823cf9d](https://github.com/espressif/esp32-camera/blob/823cf9d4056e47a926a095d9f7a3a250a9ee99cd/conversions/yuv.c) · [Apache-2.0](https://github.com/espressif/esp32-camera/blob/823cf9d4056e47a926a095d9f7a3a250a9ee99cd/LICENSE) | YUV to RGB conversion with indexed table loads, saturation and byte stores |

[run.py](run.py) fetches the pinned commits, checks for clean trees and verifies
a combined SHA-256 over source paths and contents, including upstream headers
in the selected include directories. Upstream sources remain in the build
cache. Compilation uses `-Os` or `-O2` with
`-ffreestanding -march=rv32imc -mabi=ilp32 -fno-unroll-loops`, separate
translation units, ESP-DSP simulator headers and the [minimal headers](include/)
needed without libc or an SDK. `IRAM_ATTR` is empty. The [linker
script](../../examples/firmware/c3.ld) places code in the C3 IROM range,
constants in DROM and writable data in DRAM.

The matrix-vector routine calls the actual 8-bit dot product. A separate negative
test omits that callee from each selection and requires explicit rejection
without a generated module. These four checks are outside the table. With `-Os`, GCC
emits calls to libgcc shift helpers for two routines with 64-bit accumulators.
With `-O2`, GCC emits shifts inline. Explicit
`--include` arguments extend the decoded span through these callees. The GCC
16-bit dot-product span also covers an intervening matrix function. Reported
span lengths and static call-site counts can therefore overlap. Loop counts
are CFG observations about the selected entry.

[smoke.c](smoke.c) exercises every function against hand-computed vectors,
including non-unit strides, untouched output slots, invalid arguments, empty
input and saturation. Its driver exits by Linux system call in QEMU user mode
and is outside the lifted selections. These are freestanding component builds.
The benchmark does not boot ESP-IDF or test physical peripherals.
