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
