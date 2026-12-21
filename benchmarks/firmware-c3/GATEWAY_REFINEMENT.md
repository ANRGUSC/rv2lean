# Gateway queue refinement checkpoints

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

## Replay bridge for independently observed transitions

`./benchmarks/firmware-c3/check_gateway_trace_bridge.sh` checks
`GatewayTraceBridge.lean` with the pinned Lean version and no build artifacts
written to the checkout. The theorem `observed_order_and_accounting` lifts an
accepted observation stream into the existing ledger invariants. It checks
each projected queue and active record after the event, enforces unique
admission IDs and a single in-flight record, and requires separate matching
IDs for the copied front record and the actual removed record. The tests
reject wrong ordering, wrong copy identity, duplicate admission ID, dropped
records, removal with an active consumer, false empty drains, and queue
change on a rejection.
The positive trace interleaves an admission between a removal and its
classification and distinguishes parser failure from a failed dispatch.

This is a checker for observations, not a machine-code refinement theorem.
The next proof must map the exact enqueue, front/read, and pop transitions to
independently derived queue snapshots and stable occurrence IDs. In
particular, evidence for mutex ownership across front-copy and pop, the
single-drainer task binding, and the parser/dispatcher label must come from
the pinned executable and its environment assumptions, not from the
checker. A rejection checks absence of queue mutation at these boundaries (and an
empty snapshot for an empty drain), not which concrete control path produced
the label. The tool
does not equate local dispatch success with external broker delivery. An
accepted finite trace is not evidence of coverage over all firmware runs;
the frozen application verdicts are unchanged.
