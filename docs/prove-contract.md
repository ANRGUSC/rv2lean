# Proving a frozen contract

```sh
lake build
bin/rv2lean prove-contract CONTRACT_DIR --elf image.elf --samples inputs.bin --out build/contract
```

`CONTRACT_DIR` holds a [CC2Lean](../vendor/CC2Lean.lean) contract: `contract.json` with the parameter
kinds, and `Contract.lean` with `pre` and `post`. `image.elf` is the linked RV32IMC executable of the
compiled shim. The command looks for a proof that the bytes in the file meet the contract. It prints one
JSON record and exits 0 only if Lean accepted the proof. Nobody has to write an invariant or a hint. The contract is copied and
compiled again on every run, so a folder that an earlier run used can be used again.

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
| `regions` | Each region lies in memory at its address, holds the input bytes and ends strictly below 2³², so the address one past its last byte doesn't wrap to 0. An empty region may have any other address |
| `nonnull` | No region is at address 0, an empty one included |
| `data` | Constants and initial data of the file that the run reads are in memory. If some of it is writable, the theorem speaks about its start values, and an earlier call may have changed them: see [the class `start-data`](#the-class-start-data) |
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
process that doesn't elaborate the contract file. It compiles the contract of `CONTRACT_DIR` again into `OUT` first, alone, so
the theorem is judged against the contract file that the caller names and not against one that lies compiled in `OUT`.
It writes the target again from the ELF file and prints the frame
size that the theorem assumes. It refuses a module that lets the code change read-only data. The cohort command always does this. This is no sandbox: Lean runs code from a contract file
while it compiles it. Read a contract from a source you don't trust before you run it.

## The class `start-data`

A theorem that assumes no start value of writable data is `unconditional`. One that does is in the class `start-data` if its premise is this one:
**all writable sections of the ELF file hold their start values**, initialised ones (`.data`) and zero-filled ones (`.bss`), each in full. It says nothing about the padding that the linker leaves between them.
The premise is read from the file alone and is the same for every function, whichever part the function reads. The two classes are counted apart and never added up.
The class was added on 31 December 2026, after development results had been seen.

* Order: the first run shows whether the function reads a start value. If it does, a proof without that premise is tried first, with a sixth of the time that is left. `any_data` in the record says why that proof failed. `time limit` there means that
  nobody knows whether the stronger theorem holds.
* The judge doesn't take the class from the prover. It reads the writable segments and sections from the ELF headers with a reader of its own, and Lean's kernel evaluates [`classOf`](../RV2Lean/ContractStart.lean) on the target that the judge has compared with the module.
  A target that assumes one section of two, or a whole segment with its padding, is `conditional`, with the reason in `not_start_data`, and doesn't count. So is one that assumes start values of a writable segment
  in a file with a writable section that is thread-local, overlaps another one or isn't in one writable data segment.
* What is writable is decided by the flags of the load segment, as the loader does. Data in a segment without the write flag counts as constant, even if its section has the write flag: `Entry` fixes it to the
  bytes of the file, and a theorem that uses it alone is `unconditional`.
* `meets_free` proves that such a theorem is the `unconditional` statement with exactly this one premise more, and `inhabited` still shows that a state with all premises exists.

What it doesn't say: nothing checks that a caller is in such a state. A program that has changed this memory, for instance by an earlier call of the same function, is outside of the theorem.

## A contract that the bytes do not meet

```sh
bin/rv2lean prove-contract CONTRACT_DIR --elf image.elf --counterexample inputs.json --out build/contract
python3 benchmarks/contracts/judge.py CONTRACT_DIR image.elf build/contract refuted
```

`inputs.json` holds `{"ID": {"scalars": [..], "regions": [[..], ..]}}`, one input per contract. The variable
`CC2LEAN_COUNTEREXAMPLES` names such a file too. With an input for this contract, the command first looks for this theorem in
`RefutesID.lean`. It reports `"refuted": true` and the label `contradicted`, and exits with code 3, only if Lean accepted it with
the three standard axioms. If Lean didn't, the record says `"refuted": false` with the cause, and the command goes on to look
for a proof of `meets` in the time that is left, as it does without an input.

```lean
theorem refuted : ¬ Meets target contract
```

It is the exact negation of `meets`. The proof gives one input with `pre`, one entry state with all of `Entry`
([`Room.entry`](../RV2Lean/ContractWitness.lean) builds it), and the run from that state. The run is the symbolic run of a
proof, with the values of the input as its conditions, so every instruction is again one checked step lemma and the kernel
evaluates `post` on the result. A run ends at its first arrival at the return address, so it has one end
([`Run.unique`](../RV2Lean/ContractRefute.lean)), and `Meets` would need `post` to hold there.

Which failure the theorem needs: `Meets` asks for a run that returns and for all of `Exit`. So a run that returns with `post`
false refutes it, and so would a run that traps or never returns, or one that returns with a saved register or a foreign
byte changed. This command proves the first kind only. An input whose run traps gives no theorem.

The target of a refutation leaves the search no choice that could make the claim easy. Every data segment of the file
is in it as loaded, and as written exactly where the file makes it writable, and the frame is 4096 bytes. A proof may ask for
less data or a smaller frame, and then claims more. So this negation refutes every `meets` with a frame of at most 4096 bytes,
whatever data it lists, the conditional ones too. It says nothing about a claim with a larger frame. This order between
targets is an argument on paper, not a Lean theorem. The judge writes this target again from the ELF file and refuses any other
frame: with too small a frame, `Meets` is false of correct code that uses its stack, and the negation would say nothing. It
checks the statement and the axioms as it does for `meets`.

The input is not searched for here. The cohort command passes the input that its own search found, or one from
`CC2LEAN_COUNTEREXAMPLES` after the model and Unicorn agree that it breaks the contract. The row then says
`"lean_refuted": true` next to the label `contradicted`. A row that is `contradicted` with `"lean_refuted": false` has no Lean proof.

## How the proof is found

1. A [symbolic run](../RV2Lean/ContractTactic.lean) follows the bytes from the entry. It asks which branches are
   possible under the facts so far, and splits where both are. A pointer or table entry must have finitely many
   possible values, so calls through tables need no separate import. A load from constant data at an index with many values
   has [a rule of its own](#constant-tables-at-a-long-index). A first dry run finds the frame size and the data segments in use.
2. A second run builds the proof. Each instruction is one use of a [step lemma](../RV2Lean/ContractRun.lean) that Lean checks against the machine model.
   The run follows every RV32IMC instruction that computes, branches, jumps, loads or stores. A system instruction ends the path.
   The kernel checks parts of up to 48 steps in the background.
   RV32IMC has no instruction that counts leading zeros. Compilers OR a word with itself shifted by 1, 2, 4, 8 and 16 and count
   the bits that are left. The run reads that chain as the word with all bits below the highest set bit of `x`, written `V.ones (V.len x)`.
   A branch that depends on one such bit length only is decided by a table of at most 65 lengths, which the kernel checks, and one bound
   such as `x < 2 ^ 16`. When the run splits on an input `n`, it also drops the values that a premise with a power `b ^ n` excludes.
3. At each return, [general rules](../RV2Lean/ContractLeaf.lean) for bytes, words, shifts, division by constants
   and linear arithmetic close `post`. A goal that depends on a few small numbers only, such as a byte or a six-bit
   digit, is checked as a finite table by the kernel. No rule names a function.
   A goal about two or more bytes, and nothing else, can close by [classes](../RV2Lean/ContractClass.lean) as a
   whole, before its conditionals are split. The plain rules go first, and classes come in when they leave a case open. A goal
   with so many comparisons, wraps, sign bits and conditionals that they could make more than 4096 cases starts with classes. Often each byte matters only through a few numbers, such as a flag or two bits of a digit. Words that mix bytes by
   shifts, OR, AND, XOR or sums without carries are taken apart into bit fields, each from one byte. The kernel checks over the
   256 values of each byte which combinations of these numbers it gives, and then the goal once per choice, up to the 4096 cases
   of the table rule. If it doesn't fit, the goal goes on to the other rules unchanged.
   A goal about a product of words that is spread over several words is closed by an [integer normal form](../RV2Lean/ContractFloor.lean):
   both sides become a sum of multiples of input bytes and of quotients `p / m`. The low and high word of a product are remainder and
   quotient, a carry `sltu` is a quotient, and a quotient of a quotient is one quotient. When the run split on whether a sum of words is
   equal to one of its summands, as compilers do to compare 64-bit sums, that fact replaces one quotient by others. The kernel compares the lists of
   coefficients by evaluation (`Int.Internal.Linear.norm_eq` of Lean's library). In this rule `omega` proves only bounds.
   A product of two inputs isn't covered: one factor must be a constant.
   A remainder by a power of two up to 256 is passed on to the operands of sums, products, differences and bit operations, so that a goal
   about the low bits of long words becomes a table over a few bits. This runs before the general solver, which can search for minutes on
   the facts of a wide product.
   A contract may hand a word of at most 32 bits to a function that these rules don't open, such as a shift register that it
   states by its single moves while the code reads a table. If the word is built from XOR, AND, OR, shifts by a constant and
   cuts of the inputs, it is rewritten as four bytes, operation by operation. A path fact that fixes one of those bytes, such
   as the index of a constant table that the run split on, puts a constant there, and the table rule checks what is left.
   This is the last rule of all: a leaf reaches it only after every other rule, `contract_arith` included, left it open.
   `set_option trace.RV2Lean.contract true` reports each leaf that it closes.

Three things keep long runs affordable. The path condition stays short: after `x ≠ 0`, `x ≠ 1` and so on it says `7 ≤ x`,
and when one value is left it says so. If a region may be too short, the run splits on an input with few values
that its length depends on, and reads powers and constant tables at the known value. High bits set above a small number become a sum.

### Loops with an open count

A loop with a count that is an input is unrolled, one path per count, as long as at most 64 iterations may follow. If more may
follow, or the run can't go on at an address inside the loop, the run looks for a summary:

1. It goes back to the state at the head of the loop and tries one iteration a few times. These trial runs are thrown away. They suggest
   how much each register grows, where the iteration stores, and bounds on the index from the conditions to stay in the loop.
2. The proof is an induction over the index ([`count_up`](../RV2Lean/ContractLoop.lean)), with a statement at the head of the loop only.
   One symbolic iteration, by the same step lemmas as any other code, leads from iteration `i` to `i + 1` or out of the loop. The bounds, the
   place of each store, the stored value and that the index doesn't wrap are proved there. So the theorem holds for every count, and it says
   that the loop ends.
3. What a loop has stored is a filled part of the block: `n` bytes from some place on, given by a function of the index, and the old bytes elsewhere.
   The length may be any number, so at the return the region is compared with the contract at one index that stands for all.

#### The second run

If the run fails and there was a loop, a second run starts from the beginning. It starts early if the splits on inputs along one path
multiply to more than 2000, which is about as many paths as fit in five minutes. The second run

* doesn't split on an input with more than 8 values, and takes a summary whatever the count,
* lets an address have an unknown part anywhere, such as a block behind another one of unknown length in a buffer of the program,
* splits on a truth value that masks a word, as in `x ? p : 0` without a branch,
* takes the start value of a byte as unknown if the code writes to the data around it. So a counter that goes up before it is set to 0
  doesn't make the theorem conditional.

A loop that ends on a 0 it reads, such as the search for the end of a string, has a summary only in the second run, and only if `pre`
speaks of the first 0 of the region (`l.idxOf 0`). The place of the first 0 then bounds the index. For such a contract the first run is made
without proofs first, because an end that it can't prove may take minutes. Here, also a loop with a count that is a number above 64 has a summary.

At the end of a path, one byte of a region that a loop filled is compared with one byte of the list in `post`, in both runs. The conditionals
of that goal are resolved from the outside, one at a time. If that fails or leaves something open, all of them are split at once.

If the second run fails too, the error of the first one is reported. If that one was only stopped early, it goes on to its own end.
Rows that end `inconclusive` can therefore take longer than before.

#### What is tried and in which order

A dry run that takes more than a quarter of the step limit (100000 of 400000 steps) and unrolls a loop that has a plan is a *long* run. Then the proof starts with the run that
takes summaries, and unrolls only if that fails. `route` in the record says which of the two closed the proof, `summaries_seconds` how long the first one took. The quarter is a share
of the tool's own limit. A long run alone changes nothing: where no loop has a plan, 300000 steps are unrolled and proved in two minutes, as before.

**What this order can cost.** In a long run the attempt with summaries gets at most two thirds of the time that is left, so unrolling is sure of one third only: with the limit of 300 seconds and a dry run of
10 seconds, 97 seconds, and 65 seconds if the dry run took 65 and the attempt without start values 39. Before, it had all of the time that was left. A function whose proof by unrolling takes
longer than that third is lost if the attempt with summaries neither proves it nor fails early. Mostly it fails early: for `mill` in `tests/long` it takes 5 of 56 seconds. Outside of long runs nothing changes.

**Scope.** The gain is for a short loop that fills bytes, with a count that only another input bounds, followed by long work that doesn't depend on the count and computes words from constants. With a literal as
the bound of the count (`n <= 37`) the run splits the count into its values first, no loop is left with a plan, and the function is unrolled as before (`kettle_chime`). Work on many bytes isn't covered: `bakery_oven`, where 64 bytes are
each changed eight times, is a long run and stays open at the memory limit, by both ways. `tram_battery` ends there too, and `beehive_honey` at the time limit in the dry run. `bell_tower` is no long run; its two formulas for a byte are not matched at the end.

The attempt without start values of writable data ([above](#the-class-start-data)) always goes as for any other function, also in a long run, so a proof that it finds keeps its label.

In the run that takes summaries a loop may read one byte more than the loop before has filled, if a single store wrote that byte (`over_sel1_else`). A value that a path shifts up, stores and reads
back is replaced by the input that it came from, if the facts of the path prove that they are equal.

Two rules at the end of a path hold for every function: a list that gives each byte by a formula in its index, `(List.range n).map f`, is compared byte by byte with a region that a loop has filled, and, as
a last try, the xor of two words is 0 exactly if they are equal.

A wrong guess ends as a failed proof, never as an accepted one. Unrolling comes first where a loop may run at most 64 times, and it is the
only way for a loop without a plan. A loop that may run longer and has a plan gets a summary at once, and the run doesn't go back to unrolling
if the proof then fails. The number 64 is that of the sibling tools: about as many paths as a run can afford for one
loop. It only decides what is tried, so a bad value can cost a proof and nothing else. A run without an open branch in a loop
takes the same steps as before. `loops` in the line `contract-run` counts the summaries that a run used, `loop_trials` the attempts to find one.
`set_option trace.RV2Lean.loop true` says why a loop has none. [tests/loops.sh](../tests/loops.sh) has loops for every
count, and cases that must stay open.

### Loops that go on until their own results let them go

A loop may repeat a computation on its own results and leave when a test on them passes. No count bounds it in the code. Only the
contract can, by a premise about what holds after so many rounds. Unrolled in the usual way such a loop has three problems: a branch that
only chooses how a carry is computed doubles the paths in every round, the terms of a round contain those of the round before, and
the solver is asked about terms that hold several rounds. For such loops there is a second way of running, the run by rounds:

1. A branch forward over at most eight computing instructions is not split. The run takes both ways to the place where they meet,
   gives each register that differs one value, and goes on once. The carry out of a sum of three words, which compilers compute
   as "if the sum word is equal to a summand, the carry that came in, otherwise the comparison", becomes the quotient
   `(x + s + c) / 2 ^ 32` ([`N.carry_same`, `N.carry_other`](../RV2Lean/ContractFold.lean)). Any other pair of values becomes a conditional.
2. At the head of a loop each register that holds a computed value gets a name: a number below `2 ^ 32` with an equation
   ([`Goal.fresh`](../RV2Lean/ContractFold.lean)) that is written with the names of the smaller values. The next round is about the names.
   The facts during the run know the bounds only.
3. A load from constant data at an index that is not a constant is a table term (next section), not one path for each index.
4. At the head of the loop the premises are asked, with the goal `False`, whether they exclude another round. If nested conditionals of the
   premises are left open, as many more rounds could decide them, and the question comes again only then. A dry run stops after 16 rounds.
5. At the end of a path the [matcher](../RV2Lean/RoundMatch.lean) finds which number of the contract is which word of the run, or which pair of
   words, by computing both on eight made-up inputs. That is only a guess: it proves each as a closed statement about one round, with the older
   names as plain numbers, and the ends of all paths share these statements. A guess that is wrong or not proved changes nothing.
   Conditionals are then decided from the outside in by the tests of the path, and each remaining goal is again a closed statement that
   all ends share. This file knows no machine; [`roundTool`](../RV2Lean/ContractRounds.lean) is what it needs from this tool.

The old way comes first. The first dry run stops where a run by rounds could help: a path in a loop meets a second open branch that only
skips a few instructions, or the same open branch again while a register holds a computed value, and no loop summary was found. Then the dry
run of the old way gets 15 seconds (`OLD_WAY` in [tools/contract.py](../tools/contract.py)). If it ends, everything is as without this rule. If not, the run by
rounds follows, with at most 180 seconds for its dry run and its proof together (`ROUNDS`), and if that fails the old way has what is left of the time. So a function
whose dry run needs more than 15 seconds in the old way, and whose proof by rounds fails, has about 200 of its 300 seconds less than before.

`joined`, `named` and `cut` in the line `contract-run` count the joined branches, the names and the paths that the premises excluded. The
axioms of a proof by rounds are listed by a second process from the compiled module: in the process that made the proof this can
take a minute. The judge collects the axioms itself, as for every proof. With the variable `RV2LEAN_NOTES` set, a run prints lines of plain
words and numbers on standard error while it goes on (from a thread of its own, so that they are there when a run is stopped).

[tests/rounds.sh](../tests/rounds.sh) has five loops of this kind that were written by an author who knew only a general description of the
rule. Three prove by rounds and not without them: a height and a speed with a sign test, a count of rounds with a product of two
arguments, and a 64-bit pattern whose test combines two of its bits. Two stay open: a loop with work on both sides of a branch, and a loop that counts in memory. Not
covered further: a loop whose rounds differ in their code, a bound on the rounds that follows only from arithmetic over several rounds
(the premise must speak of the state after some round), and words of more than two registers. A 32-bit argument must be stated as such
in `pre`, as `x.toNat < 2 ^ 32`, and then used as `x.toNat`: with `x.toNat % 2 ^ 32` in the contract the run and the contract speak of different numbers.

### Constant tables at a long index

A table lookup is one path per index as long as the index has at most about a thousand values. For more, such as a table with an entry for each of
100,000 codes or a table in two stages, the loaded value stays a term, and the end of the path compares the whole table with the contract. The
method is the one of ARM2Lean.

1. [The load](../RV2Lean/ContractTable.lean). A data segment is one number, and so is each table in it. The value is `V.tab T n i`, the word of `n` bytes at
   place `i` of the table `T`: a shift and a mask. The kernel checks once per table that the memory block holds it (`tab_of`). The path
   condition gets the largest entry that the index can reach (`tab_le`), which bounds the index of the next table.
2. [The end of the path](../RV2Lean/ContractTruth.lean). For `N` open input bits, a truth table is one number with `2 ^ N` bits, and a comparison or a sum in the contract is
   a few operations on such numbers, for all inputs at once. [The tactic](../RV2Lean/ContractTruthTac.lean) reads the contract as it stands.
3. The block rule (`TV.blk`). Inside a block of `2 ^ o` inputs the index of the last table runs through consecutive entries, whatever the first table says. So the
   truth table of the loaded value, and of everything computed from it alone (further tables, shifts, masks), is a stretch of the table's bits there. The kernel checks these bits against the
   entries, and one stretch per block.
4. An input beyond every number that the contract compares it with needs no truth table: bounds decide each comparison, one element of a list after the other.

5. [Sorted runs](../RV2Lean/ContractRuns.lean). A contract may give a number by a list of runs, `L.foldl (fun k p => if start p ≤ c then value p else k) k0`, also with
   the comparison the other way round, and over a list of lists. With increasing starts that is a step function of `c`. From 256 runs on it is read as one: on the inputs of a run
   each bit of its value is constant, so one shift and one mask of each bit plane check it, and no comparison needs a truth table (`TV.runs`). `c` must be the input itself and
   the starts must be increasing and within the inputs. Any other list is read a comparison at a time.
   For inputs that no start separates, the value is one number (`RunsBetw`).
6. The cut (`cut_value`), tried when the truth tables leave the goal open. If the code makes its result from one value of a table and the contract makes it from one number of
   the input, the search looks for that number by its values at 24 inputs, proves by truth tables that the two are equal for every input, and the kernel then tries the rest of the goal
   for each number below a bound of at most 4096. So output bytes, texts and signed entries need no truth table. Conditions of the contract that bounds decide are replaced by their branch.

The kernel keeps all numbers of one check until its end. So each check is small and a theorem of its own: 512 entries, 128 blocks, 128 runs, 1024 entries for a
bound, and each comparison when there are more than 20 input bits. The first run counts such loads (`tables` in the line `contract-run`). If there are none, the
generated module is the same as without this rule. `set_option trace.RV2Lean.contract true` shows the steps. [tests/tables.sh](../tests/tables.sh) has a lookup
through two tables, one that the contract gives by a list of limits, one of signed bytes at a signed argument, and contracts that differ
from the code, two of them at one argument, which must stay open. [tests/runs.sh](../tests/runs.sh) has contracts
with 300 to 1500 runs: a field of a table entry, a table in two stages, output bytes computed from the number, and a list of lists. It also has seven contracts that differ from the code
in one run or outside the range, two contracts whose list is no step function
of the input, and a correct function that stays open. Another way to search the list, such as from its end, is read by the older rules, one comparison at a time: that closes for some
hundred runs and gets slow for thousands. A wrong contract with more than a thousand runs can end at the time limit for the same reason.

A two-stage table with a small first stage still takes the old route of one path per entry and can hit the memory limit: with 512 first-stage entries a correct function ended at 6 GB, with 2048 it proves in seconds.

The search itself is untrusted. If it makes a mistake, Lean rejects the module. The Python code that copies the
bytes, the entry address and the parameter kinds of the ELF into `target` is trusted. The function is the one named
`cc2lean_<id>`, and an ELF without that symbol is refused.

## Limits

* Paths are not merged. A loop that has no summary is unrolled. It must have a bound that `pre` gives, costs one path
  per count, and two such counts multiply. About 100,000 instructions over all paths fit in five minutes, less if the
  contract speaks about long regions. `--steps` stops a run earlier.
* A loop has a summary only if its body has no call, no loop inside and at most four branches, each register grows by a constant or gets a value
  that doesn't depend on earlier iterations, the exit is linear in the index, and an iteration stores at most once into a
  block, next to the store before it and going up. So sums and checksums, loops that end on other data than the first 0 of a region that `pre` speaks of,
  and fills from the end have none. The lemmas cover stores of 2 and 4 bytes, but no example here shows that a contract about them closes.
  A region may be written both at constant places and by such a loop.
* `--limit` (300 seconds) and `--memory` (6 GB) apply to the whole attempt: the first run, the second one if there is one, and every other way that is tried at the end of a path.
* An address must stay within one region, the frame or one data segment, at an offset that the facts bound.
* A table at a long index needs one input word with at most 22 open bits, an index that is linear in the low bits of the input and in the entry of at most one
  earlier table, and constant data that the path hasn't written. The contract must use comparisons, sums, products with constants, bit operations, and division and
  remainder by powers of two. A table inside a loop with a summary isn't covered, nor are three stages with input bits at each stage. A list of ranges in another
  shape than the sorted runs above costs one truth table for each comparison. The cut needs one table value and one number of the contract that are equal, and nothing else in the
  goal may depend on the input. A table entry for a group of consecutive inputs, such as one byte for eight of them, is outside the block rule.
* Equations that need reasoning about products of unknown words often stay open. For bit operations the byte-wise rule covers
  this much: the word is at most 32 bits, shifts in it are by 8, 16 or 24 bits, a path fact fixes whole bytes of it (the fact
  may be about a word or about one byte of a word), and the bytes left unknown have at most 4096 combinations together, which
  in practice is one byte. So a 16-bit register that takes a byte through a table closes, whether the index comes from its
  high or its low byte. The same on a 32-bit register leaves three unknown bytes and stays open, and so does an index of
  four bits. Every value of the index is a path, about half a second each.
* The rule by classes needs a goal over whole input bytes: a halfword or word parameter in it stops the rule, and so do sums that carry
  from one byte's field into another's, products of two bytes, shifts by an input, and more than 4096 combinations.
* A refutation needs an input from outside, a run that returns, and a frame of at most 4096 bytes. Each byte of the input is one
  condition of the run, so inputs of a few hundred bytes are the practical size.
* `inconclusive` means that no proof was found. It says nothing about the function. `cause` gives the first obstacle.
* Instructions come from the literal bytes of the code segment, not from data memory. The premises don't mention
  a copy of the code in memory, so the theorem doesn't speak about code that is overwritten while it runs.
* Time and interrupts aren't modelled. The machine is the one that the rest of this repository uses.
* Regions don't overlap each other. A contract that allows aliasing isn't covered.
* A theorem says nothing about a call with a region whose last byte is the last byte of the address space. The address one past that
  byte wraps to 0, and code that compares a pointer with it can stop too early. C and Rust have no such objects. The
  statements of CortexM2Lean and ARM2Lean exclude them too. Wasm2Lean's statement allows them. A refutation can't use such a placement either.
* A theorem says nothing about a call with a region at address 0. C and Rust have no object there, and code may test a pointer for null.
  CortexM2Lean and ARM2Lean exclude it too. A refutation can't use such a placement either.

## Measuring a cohort

```sh
python3 benchmarks/contracts/run.py dev-v1 --out build/cohort --row row.json
```

This builds, imports, compares and proves every contract of a frozen cohort and writes its scorecard row. For one function,
the proof, the search for a breaking input and the refutation share 300 seconds.
[Its README](../benchmarks/contracts/README.md) says what each number means and how a contradiction is found.

[The test](../tests/contract.sh) proves a function that calls through a table. It also checks that a wrong
result, a region that may be too short and a precondition without inputs aren't proved. The contract with the wrong result is
refuted in Lean from one input, and the judge accepts that. A 16-bit shift register that takes a byte through a table of 256
constants is proved against a contract that states it by its single moves. [tests/Words.lean](../tests/Words.lean) has the
ends of such paths for registers that move up and down, and one with a wrong constant that must stay open. A function that grades
four input bytes without a branch and packs the grades into a word is proved against a contract that states a grade by cases;
[tests/Classes.lean](../tests/Classes.lean) has more shapes of this, and two goals that must stay open. The same input doesn't refute the true contract, also not in the
folder where the false one was refuted before. The judge refuses that module as a refutation of the true contract, the proof
of the true contract as a proof of the false one, a negation that uses another axiom, and one with a smaller frame.

## Result on the shared development cohort

[The row](../benchmarks/contracts/rv2lean-rv32imc-dev.json) records one run at `d421855` over the 50 development functions. All 50 were
imported and agree with Unicorn on their 200 samples. 27 theorems were proved, each for all inputs in `pre`. For three functions
the search found an input that breaks the contract. The other 20 are inconclusive, with the first obstacle in `cause`.
Two of those 20 are contradicted as well, by the earlier separate check. The general search
doesn't find that, so this row doesn't claim it.

The rules were developed on these functions, so the count says nothing about how the command does on new ones.
