# Proving unfamiliar loops

Run the lifter with `--report loop.json`. The report describes the reachable
caller. A direct call has a separate target and a continuation. A proposed
return edge still requires a callee proof. The graph never supplies a Lean
hypothesis.

## Find the cutpoints

`cycle_regions` lists maximal strongly connected regions that contain a cycle.
It gives entry and exit addresses and a set of cutpoints intersecting every
cycle. For a region marked `irreducible`, at least one DFS feedback edge
targets a node that does not dominate its source. A single invariant at a
natural header can miss such a cycle. Use a predicate for each relevant PC,
including the function entry, and cover every outgoing path.

`loops` gives the natural loops inside those regions, one record per latch.
RV2Lean computes immediate dominators with predecessor intersections in
reverse postorder, then numbers the dominator tree. Neither traversal uses
Python recursion. Keeping one parent per instruction removes the need for
a full matrix of dominator sets. Listing nested loop bodies can still
require quadratic space.

## Follow several paths through one loop

The [structured extractor](../tools/flow.py) groups back edges with the same
header. It searches for counters whose updates all move in the same direction.
If the exit test precedes all updates, a countdown can use the counter itself.
For a test after the update, starting at the bound can mean a full cycle, so
the proposed rank uses the modular distance minus one. The guard checks a
strict decrease before **every** recursive call, including alternate latches.

A normal exit and a break can perform different cleanup before reaching the
same continuation. The extractor includes linear cleanup paths in the loop
body. At the outermost level, separate return paths can each continue to the
caller's link. Inner exits that would require two different continuations,
loops without an exit and irreducible cycles fall back to the state proof.
The report records `flow_skipped` when the structured extractor declines.
The [guided stage](contracts.md#covering-more-inputs) accepts inner exits with
different continuations.

[The test harness](../tests/flow.sh) builds two examples for RV32IM and IMC.

* [walk](../tests/exits.S) has two back edges, two returns and signed DIV
  and REM. Its [proof](../tests/Exits.lean.in) supplies an invariant for
  the link, saved registers, memory and events. It proves the generated
  guard succeeds for every initial register assignment with a zero link.
  Each continuing path decreases a1, including the final step from one to
  zero. The resulting `all_words` theorem gives a finite return even when
  the divisor is zero. Concrete checks also cover signed overflow.
* [visit](../tests/break.S) has a nested loop. The two inner exits update
  the accumulator differently before joining the outer loop. Lean checks
  concrete cases with zero rows, a full traversal and early exits.

## Check automatically proved register invariants

For RV32IM `--auto`, each structured loop exports a theorem named
`loop_<address>_<index>_invariant`. It applies to every successful
evaluation of that loop. To show that a register keeps its initial value,
supply the evaluation equation and reduce the loop certificate's
`effect.stable` predicate on the register. The [effect proof](../RV2Lean/Effect.lean)
combines both branch arms, nested loops and callee effects. It makes no
ABI assumption and can conservatively discard a register that was written
and then restored. The [two-call example](contracts.md) checks the stack
pointer through a shift loop and verifies that its counter is excluded.

If an exit test uses loaded data, the extractor also searches for a
monotone increment, decrement or logical right shift on every back-edge
path. Each candidate must cover every latch. An ascending pointer uses
the remaining distance to the maximum word. Decrements and shifts use
the current value. A wrap or stalled shift that fails the decrease check
stops the structured evaluation. The register invariant alone does not
establish termination or a numerical loop result.

## Read the proposed invariants

* `invariant_registers` omits syntactically assigned registers and the
  ABI's caller-saved registers at calls. The analysis assumes a returning
  ABI-compliant call. A proof must justify that assumption at the call.
* `candidate_strides` lists syntactic increments. The stricter `induction`
  list requires an update of the form `r := r + delta` that dominates the
  latch, one writer to that register, a single latch and no internal cycle
  avoiding the header. Multiple writers and conditional updates can defeat
  this analysis.
* A stream address at iteration `i` is the initial header register plus
  `offset + i * byte_step`, modulo 2³². The offset includes the first
  increment when the update dominates the access. The report omits
  ambiguous orderings. Prove bounds for the full width of each access.
  Overlapping streams also need the right read and write order.
* A rank candidate names a continuing comparison against a stable register.
  For an ascending loop with a strict unsigned bound, try the remaining
  distance to the bound. For a non-strict comparison account for the last
  iteration. For a non-unit step with `!=`, prove that the limit is hit.
  Signed comparisons require signed values. Prove the counter cannot wrap
  across the comparison, or use a modular variant. An early exit may
  discharge the postcondition directly.

## Prove the step

State-only modules expose `prove_return` for a natural rank and
`prove_return_wf` for any well-founded relation. For example, take
`(α := Nat × Nat)` and a rank of remaining rows and columns. Lean uses
lexicographic order. Use `Prod.Lex.right` for a decrease within a row and
`Prod.Lex.left` when the row count drops and the column count resets.
The [firmware example](../examples/firmware/Proof.lean.in) demonstrates
a phase decrease with an arbitrary new second component.

At each cutpoint either show a return satisfying the postcondition, or give
a finite segment to another cutpoint preserving the invariant and strictly
decreasing the rank. The segment equality quantifies over all remaining
fuel. It prevents skipping faults or silently imposing a fixed unrolling
bound. [The rule](../RV2Lean/Rules.lean) then proves termination for the
original image. Include the required output, memory and register frame in
your postcondition.

[Graph regressions](../tests/test_cfg.py) compare dominance against node
deletion and cycle membership against mutual reachability on 4,200
deterministically generated control-flow graphs. They also check that
deleting the proposed cutpoints leaves no cycle, and exercise a 12,001
instruction chain. The tests check graph analysis only.
