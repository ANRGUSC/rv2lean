# Gateway queue refinement checkpoints

For the compiled refinement, see the [branch and store proof](GatewayExecution.lean),
[serialized dispatch proof](GatewayOrderedDispatch.lean), and [replay instructions](README.md).
The abstract checker below specifies the event order those proofs derive.

This is a **specification proof**, not a verdict on GW-ORDER or GW-ACCOUNT.
`lake env lean -DwarningAsError=true benchmarks/firmware-c3/GatewayLedger.lean`
proves two list equalities for every valid abstract trace from initialization:
removed ++ resident = admitted, and classified ++ in-flight = removed
(ignoring the outcome label for the latter). It identifies records by
occurrence, not JSON text or a function's return code. In an implementation
mapping assign an occurrence ID at successful push. The evaluator checks the
observed identity at removal/classification, so wrong observed identities do
not disappear into a model-generated event.

| Source point in the pinned unmodified gateway | Abstract event or obligation |
|---|---|
| `enqueueJsonObject(doc, timeout)`, after successful `std::queue::push` | `push occurrence`. Empty input returns true without admitting a record; full and producer lock timeout return false. Associate those with separate rejections. A pre-lock size read is not an atomic capacity reservation. |
| `emptyQueue`, one eligible consumer, while holding mutex | `pop occurrence`, connecting the actual deque front deserialized to the actual popped occurrence. Queue-empty branch and consumer lock timeout are non-removal outcomes. |
| `emptyQueue`, after release of mutex | Classify the same in-flight occurrence as parser failure or completed dispatch attempt; preserve real dispatch return. Permit producers to run in the interval. A successful local return is not broker delivery. |
| `loop` and lifecycle | There is one normal source call site of `emptyQueue` in this snapshot. Prove the concrete binary/task binding for the single eligible drainer and the length/lock observations; do not infer scheduler seriality merely from the one source call site. Administrative queue clearing is outside the stated interval. |

Binary refinement is still required across the exact queue, string, parser, and
mutex effects, with separate observation points and nonvacuity controls. No
assumptions about producer arrival order, external delivery, or cryptographic
operations are made. All frozen application-contract verdicts remain unchanged.
