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

The default pass shares contracts within one lifted image. Auto expansion
allows a contiguous span of 768 bytes, including any intervening code. Every
selected instruction must decode. The producer still needs sized symbols
to expand to helpers outside the initial selection. The separate proof mode below supports disjoint images. Recursive contracts remain open.

## Supplying a callback destination

A register may hold an address supplied by the caller. In that case give
the virtual address of the JALR instruction and a proposed symbol. Repeat
`--target` for distinct sites or for several possible destinations at the
same site. Each distinct symbol must have a unique address and extent.
Duplicate addresses at a site are rejected.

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
and reports exits from the selected image. The strict pass rejects sites it cannot resolve.
The same checks apply to automatically proposed targets.

With several destinations, the extractor sorts them by address and
constructs a balanced tree of comparisons. Each leaf checks equality,
including the last leaf. `Flow.Sound.select` proves the choice between
simulations that start at the same PC. The comparison consumes no machine
step. A returning call shares its continuation across every arm, and the
layout checker uses the selected helper's writes. A tail jump follows the
selected block. A missing or incorrect pointer cannot select a default arm.

In a JSON report, `indirect` maps a site to a hex string for a singleton
or an array of hex strings for multiple targets. `calls` lists one row
per returning edge. An open callback has a null callee. Run
[`tests/dispatch.sh`](../tests/dispatch.sh) for the mutable table, negative
immediate, aliased link register, corrupted return slot and forged comparison
examples.

## Linking a sparse caller to an external ELF

Use [realize.py](../tools/realize.py) for a caller with a runtime callback and a separately linked RV32IM executable implementing it. Keep the executable segments disjoint. The regression test builds both images for the following example.

```sh
bash tests/realize.sh
python3 tools/realize.py build/realize/submit.elf build/Submit.lean \
  --provider build/realize/provider.elf --args 4096 768 8 4 2 1 3 5 \
  --word 4096=0x80000 --word 4100=8192 --word 8192=17
```

Here `a0` points to a pair containing a function pointer and an argument. The provider entry is `0x80000`. It receives `8192` and increments the word stored there. The other seven initial arguments are unused. The discovery probe requires eight nonzero ABI register values and accepts optional little-endian word patches. It starts with one MiB of RAM and an aligned stack at its upper edge. These are example inputs. The generated transformer reads the actual inputs and checks its entry predicate.

* `Caller.summary_correct` accepts a resolver whose contracts are proved on the same machine as the caller. The selected program can reject uncovered branches, missing implementations and mismatched targets.
* `Provider.contract` quantifies over aligned return addresses. `linked` installs that proved code at its own address. The overlay preserves selected caller fetches.
* `domain_inhabited` exhibits an accepted example. `provider_required` shows that replacing the contract with a refusal at the same target rejects the example. It makes no claim about every possible alternative implementation.
* `transform_loaded` proves a total return on a complete machine containing the selected bytes and the provider. `transform_frame` covers addresses outside the recorded writes. A successful instance proves a result on that combined machine. The original caller's proof still requires its callback.

Without `--provider` the same command attempts an original-image proof. The optional `--steps` limit controls untrusted discovery. Termination of the recovered function must follow from the checked control flow and loop ranks. The [development study](../benchmarks/corpus/COMPOSITION.md) gives worked examples with data-dependent callback dispatch, recursive construction and a dense lookup table.

## Linking separate proofs

When the implementation of an indirect call lives outside the selected
image, generate the caller and a closed helper separately. After the
build commands at the top of this page, run

```sh
bin/rv2lean build/contracts.elf build/Open.lean --symbol callback \
  --auto --open-calls --report build/open.json
bin/rv2lean build/contracts.elf build/Helper.lean --symbol countbits \
  --auto --export-contract
```

Import both generated modules into Lean and construct the link.

```lean
open RV2Lean
def linked : Flow.Linked Open.image :=
  Flow.link Open.image Helper.image (by decide) (by decide) Helper.contract

example : Open.accepts linked ⟨32,32,[255,Helper.image.entry],[]⟩ = true := by
  decide +kernel
```

[`linked_eight`](../tests/Linked.lean.in) proves that this invocation of the
compiled caller and shift-counting helper returns 8. The helper can have
a different ELF origin. The proof concerns the two specified instruction
images at their virtual addresses. It requires disjoint text and an
aligned entry. Data initialization remains a separate precondition.

* `--export-contract` generates one `Flow.Contract` for every aligned link
  under any transition function that agrees with the helper's bytes.
* `--open-calls` uses exploratory discovery and leaves unresolved JALR
  sites as explicit proof parameters. Inspect `flow.callbacks` and
  `flow.blocked`. The ordinary `correspondence` still describes the selected
  image alone. `summary_correct` and `summary_frame` take a `Flow.Linked`
  environment, an accepted layout and matching initial values.
* `Flow.link` supplies one verified helper to all such sites. For different
  helpers per site, construct a `Flow.Linked` with a site-specific map.
  Both caller and helpers must use the same transition function.
  `Flow.pairStep` fetches from the first image inside its span and from the
  second elsewhere.
* Neither flag claims automatic nonemptiness or accepts `--require-summary`.
  The former needs an accepted call context, and the latter needs an
  implementation and an accepted entry. An unresolved computed jump might
  be a switch. Supply a callback contract only if its return discipline
  is appropriate.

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

## Adaptive budgets

```sh
bin/rv2lean app.elf build/Selected.lean --symbol selected --adaptive --report result.json
```

Use a named RV32IM function, or pass `--address` and `--size`. Optional
`--target PC=SYMBOL` hints are forwarded to every stage. The policy supplies
`--auto --require-summary` and controls the exploration, focus and resource
limits itself. A host with POSIX process groups and `wait4` is required.
The larger attempts can use several GiB and take up to fifteen minutes **each**.

Add `--adaptive-seconds 60` to cap total subprocess wall time across all
attempts for one function. This clips the last deadline and keeps the
best completed proof. Startup outside the child processes, output and
cleanup can add some elapsed time. The report records `limit_seconds`,
`exhausted`, cumulative `wall_ms` and `cpu_ms`, and the largest `rss_kib`.
The default uses the individual stage limits only.

Each attempt starts from the same ELF. A checked result with no explicit
refusal ends the search. If several attempts yield restricted summaries,
the first one wins. Their input domains can differ. Review the conditions
in the generated module before applying its theorem. `--check` repeats the
search and compares the winning source to the requested output. Resource
differences can change which attempt completes, so the report also identifies
the exact stage. For example, reproduce the expanded pass with
`--auto --require-summary --sparse --expanded`. A failed search leaves the
existing Lean file alone and reports a null winner. See the
[budget schedule and measurement definitions](../benchmarks/corpus/ADAPTIVE.md).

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

Here the caller loads a function pointer from initialized ELF data and
tail-calls it. The producer tracks LUI, AUIPC, ADDI and LW through nearby
instructions and proposes a target from the file. The RAM model does not
enforce ELF permissions. The checker follows the actual memory value, adds
the immediate and clears bit zero. A different effective target fails.
The [regression test](../tests/explore.sh) also corrupts the proposed
target in the Lean function and checks that its proof fails.

The producer recognizes word indexing by a shift of two and an address
addition. It scans up to 256 contiguous entries in initialized R or RW
data, stopping at a symbol boundary or an unsuitable destination. A
computed jump can target local blocks. A returning call requires function
entries. The `tables` report lists proposed bases, entry counts and distinct
targets. These hints need not be complete. The theorem uses the effective
address read at runtime and only accepts the enumerated destinations.

The search follows direct calls within a 2,048-byte contiguous expansion
budget. It starts with five nonzero argument vectors and two memory
patterns. It can retry with a suggested argument or memory word derived
from an indirect guard or a table range test. Each attempt restarts at
entry. At most 40 distinct probes run, each limited to 512 instructions
by default. The witness retains only patch bytes actually read.
`witness.transfers` records the probe's proposed indirect edges.
Raise the step limit with `--search-steps 8192` for longer
loops. This limit only applies to searching for a witness. An accepted
theorem has no instruction budget. Up to three candidate descriptions are
tried. For inferred tables the search prefers a probe that uses one,
then fewer memory assumptions.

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

## Covering more inputs

An adaptive result can be restricted to the path of one probe, or limited to a
list of memory words fixed in advance. Add `--wide` to join it with proofs for
the inputs it misses.

```sh
bin/rv2lean app.elf build/Selected.lean --symbol selected --adaptive --witnessed \
  --wide build/SelectedWide.lean --report result.json
python3 tools/admission.py app.elf build/SelectedWide.lean --seed 7
```

`Selected.lean` is the same file as without the option. `SelectedWide.lean`
repeats it, adds zero or more further proofs called arms, and ends with these
theorems.

* **`preserve`** shows that every input accepted before is still accepted.
* **`retain`** shows that the result on those inputs is unchanged, including all
  registers.
* **`transform_correct`** covers every state for which *some* arm accepts *some*
  finite list of initial memory words. Its only premises are the instruction
  bytes of the arms. They hold for the given ELF, and the tool compares them.
* **`transform_frame`** bounds the memory that can change, using any accepted
  list of any arm.

* **`tested`** gives a Boolean test that suffices. It reads a fixed list of words,
  computed from the arguments and from other listed words.

Prefer `test` when it accepts your inputs. The full domain is wider, but it only
asks that a suitable list exists, so it has no general test. To use it, supply
the words that your caller knows. `Flow.Arm.member` in
[Joined.lean](../RV2Lean/Joined.lean) checks proposed lists on a concrete state,
and `member_sound` turns a positive answer into the precondition. That check
evaluates the function's abstract semantics on the state, so it says little about
a whole class of inputs.

The arms come from sampled executions. The stage first tries the whole function
with loop measures learned from many runs. If that yields no proof or misses
some runs, it tries the sampled paths together and then smaller groups, up to
four arms. When no run returns within 2,048 steps, training follows runs of up to
40,000 steps. Sampled runs also supply destinations of indirect calls, recursion
depths and single bytes that a run reads back from its stack. All of these are
hints. A wrong one makes Lean reject the arm.

Within this stage, an inner loop may have exits that never meet again, for
example a `return` inside two loops. [Repeat.lean](../RV2Lean/Repeat.lean) gives
the rule. The other stages still decline such a loop. A walk along `next` or
`parent` links is measured by the number of links left, up to 4,095. A cyclic
list has no such measure and stays outside the domain.

The stage needs an RV32IM image linked below address `0x80000`, because the
sampler places its objects there. It adds seconds to minutes per function.

## Returning to every caller

An ordinary certificate starts with `ra = 0` and stops at PC 0. A jump through a
null pointer reaches the same PC, so it counts as a return. Add `--every-caller`
to prove, and require, a return to every aligned address outside the program. A caller
inside the same image is not covered.

```sh
bin/rv2lean app.elf build/Selected.lean --symbol selected --adaptive --witnessed --every-caller
```

The module keeps its usual theorems and gains `returns_to_every_caller`. Which form
you get depends on the code.

| Code | Extra premise | Conclusion |
|---|---|---|
| Never touches ra except in the final `ret`, and has no other indirect jump | None | `EveryCaller`, with the same result, memory and events for every caller |
| Any other | `callerConditions v` | `ToEveryCaller`, the same with memory that differs only where the caller's address was saved |

The result named in the theorem is the one that `transform_correct` already
names. `every_caller_inhabited` shows that some state meets all conditions.

**What `callerConditions` asks.** Lean follows the caller's address through
registers and the stack, on the same public words that the certificate reads. Every
path must end in a jump to exactly that address. A branch on unknown data is
followed on both sides. `null_link` in [the test](../tests/every.sh) is `mv ra, a1; ret`.
It has an ordinary certificate for `a1 = 0`, and the flag refuses it.

**Why it is needed.** The ordinary conditions can admit a pointer to the saved
return address. A store of 0 through it makes the function return to 0. The
ordinary theorem accepts that state, and the stricter one is false there. So for code that spills ra,
the stricter theorem can cover fewer states than the ordinary one.

The proof is general. [`Return.every_caller`](../RV2Lean/EveryReturn.lean) runs the
original bytes twice, with return address 0 and with an arbitrary one, and shows
that the runs stay in step. A module only evaluates the check. Its instruction
proofs are not repeated. [`Return.leaf_every_caller`](../RV2Lean/LeafReturn.lean) covers
code that leaves ra alone, on RV32IM and RV32IMC.

- `Return.leftover` lists the bytes that can still hold a part of the caller's
  address after the return. Loads, stores, addresses and their order in the log do
  not depend on the caller. The theorem says nothing about the values stored in the log.
- Sparse modules also get `every_caller_loaded` for a full image with the same bytes.
- With `--wide`, the joined module gets the theorem as well. One arm has to follow
  the caller's address.
- Return addresses are 4-byte aligned for RV32IM and 2-byte aligned for RV32IMC.
- `--layout`, `--open-calls`, `--export-contract` and `--state-only` are not supported.
  Neither is the direct-call template behind `call_correct`. The two bundled functions of
  that kind are proved by hand, in [EveryCaller.lean](../tests/EveryCaller.lean) and
  [EveryReturn.lean](../tests/EveryReturn.lean).

[CALLERS.md](../benchmarks/corpus/CALLERS.md) counts the certificates that get it.
Published counts elsewhere keep the ordinary definition.

## Late witness search

The adaptive policy only considers these stages after refinement fails with
no returning probe or no accepted layout and no previous proof. Existing
successes, checker errors and timeouts skip these stages. Install the optional
dependency with `python3 -m pip install '.[smt]'` or install `z3-solver` directly.
Without it, or with `--adaptive --no-z3`, memory retries still run.

1. A rejected layout triggers `repair` (30 seconds). Try separated buffers,
   aliases, alternative fill words and small counts.
2. Either failure can reach `regions` (60 seconds). Track access ranges,
   relocate arguments and patch loaded pointers into fresh or shared regions.
   Replay from entry to discover nested pointers. Limit search to 96 distinct
   layouts, 12 relocated roots and 8,192 concrete steps per trial.
3. For an original probe miss, `smt` (60 seconds) searches for nonzero
   argument values with zero-filled initial RAM and known fixed bytes.
4. `joint` (90 seconds) can additionally synthesize initial bytes. Little-endian
   byte arrays model overlapping loads and stores. The solver materializes only
   the initial bytes read by the selected execution. Layout misses skip the
   argument-only solver.

The solver uses incremental path constraints, at most 80 checks of 250 ms
each, a 512 MB solver setting, a six-second search deadline checked between
operations, 4,096 instruction visits overall, 512 per path, four visits per PC,
32 branch levels, 64 reads per path and 12 candidate models. The surrounding
CLI deadlines include concrete replay and Lean. The stage limits are upper
bounds on search effort. A failure cannot establish infeasibility.

To isolate one stage, use `--auto --require-summary --sparse --expanded --focus --refine --rescue joint`
or substitute another stage name. Z3 runs only inside the late child process.
Candidates pass through the existing concrete simulator, layout screen and full
Lean proof. The trusted Lean definitions are unchanged. See the
[development results](../benchmarks/corpus/LATE.md).

### Targeted stack and field retries

When refinement has no accepted probe and a return exceeded 24 descriptor
fields, adaptive mode tries `--rescue fields` with a ceiling of 128. If every
probe stopped at an out-of-bounds SP-relative access, it instead tries
`--rescue stack` with 256 bytes reserved above the initial stack pointer.
Each retry has a 120-second cap subject to the cumulative deadline. Both
run before region and SMT search and work with `--no-z3`. An unsuccessful
retry leaves the original fallback stages available. As with other rescue
stages, isolated replay requires `--auto --require-summary --sparse --expanded --focus --refine`.
See [failure analysis](../benchmarks/corpus/DIAGNOSIS.md).

### Late byte, loop and callback checks

All of these stages require an unsolved function. A previously verified
restricted summary also suppresses these retries. The 800-function ledger
replay checks this property. No optional solver is required.

| Trigger | Attempt | Wall limit |
|---|---|---:|
| No accepting layout, or a failed field retry | `deep` | 120 s |
| Rejected byte layout | `latch` | 120 s |
| Indirect target or alternate link dominates failed probes | `callee` | 90 s |
| Step exhaustion dominates indirect failures | `wide` | 150 s |
| Timeout during refinement, fields or deep checking | `extended` | 900 s |

The late attempts use the expanded, focused sparse generator. To reproduce
a particular attempt, use the following command and substitute a rescue
name from the table. For `extended`, use `--extended-check` with the
timed-out configuration instead. The adaptive parent enforces deadlines.

```sh
bin/rv2lean app.elf build/Selected.lean --symbol selected --auto --require-summary \
  --sparse --expanded --focus --refine --rescue deep --report result.json
```

* `deep` replays at most eight proposals. It exposes an initial byte via
  the low byte of a word at that address. It retains byte facts across
  overlapping stores and reassembles little-endian loads. An unknown
  stored value invalidates the affected bytes. Spills can still retain
  register identity. A bound of 512 applies separately to probe fields
  and additional input byte addresses.
* Loop hints use up to 128 visits per instruction in the first trace.
  The search tries monotone registers, complements, modular differences
  and small finite orders. A zero measure allows only an immediate exit.
  The `latch` pass compares successive header visits only when the latter
  arrived via a loop back edge. This allows a counter to restart on each
  invocation. Lean checks the proposed measure at each actual back edge.
* `wide` raises the initial seed limit from 65,536 to 262,144 steps.
  A matching four-instruction byte fill has a proved invariant for the
  pointer, remaining count, bounds, untouched memory and final registers.
  The proof checker can skip the unrolling. The lifted machine still
  records the exact individual stores.
* `callee` considers up to eight small symbol starts referenced by
  aligned words in allocated, non-executable data. Such a reference is
  only a hint. Every selected target needs a guard and a proved body.
  See `callback_candidates` and `callback_bindings` in the report.
  Alternate x5 returns are guarded too.
* The extended fields retry keeps the original memory limits. Other
  extended retries allow 4,096 MiB for screening, 7,680 MiB for checking
  and a larger Lean stack. Prefer one large job at a time on small hosts.
  Use `--adaptive-seconds` for an overall deadline.

When no callback implementation can be established, a separate command
can export conditional obligations over a common ambient machine.

```sh
bin/rv2lean app.elf build/Caller.lean --symbol caller --auto \
  --sparse --expanded --open-calls --report caller.json
```

A `Sparse.Linked` environment must agree with every selected instruction
and supply proved callback contracts for the same transition. A layout
must still be accepted. This command does not prove that such an environment
and layout exist. It cannot satisfy `--require-summary`.
