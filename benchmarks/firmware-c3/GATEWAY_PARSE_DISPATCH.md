# Gateway parser-result to dispatch-entry checkpoint

On the same pinned [complete linked gateway build](https://github.com/ANRGUSC/rv2lean/actions/runs/50650005454/artifacts/17376439496), `GatewayParseDispatch.lean` composes
the parser-result branch, the argument setup, the direct linked call, and
the first instruction of the actual dispatch callee. With the ABI error
result in `a0` and the ready-board preconditions, Lean checks:

- Nonzero: takes the next instruction on the parser-error arm, not the dispatch call.
- Zero: enters the actual `jsonDispatch` command at its linked address,
  passing `sp+8`, setting `ra` to the actual post-call address, and
  allocating the callee's 32-byte stack frame. No writes or I/O occur in
  these four steps.

Exact windows: `emptyQueue:0x42054156=15c5`,
`emptyQueue:0x42054182=2800eff07fdf`,
`jsonDispatch:0x42053f7a=0111`.
The host check in `tools/firmware_gateway_counter.py` binds all the windows
to independently preflighted ELF/BIN before hosted Lean checks.
It does not model interrupts or validate both branches all the way to
return, close the deque semantics, or prove the parser's return. It is a
machine-code obligation toward the FIFO/accounting refinement; it does not
change either frozen application verdict.

## Dispatch configuration gate

`GatewayMQTTGate.lean` validates another 14-byte compiled window at
`jsonDispatch:0x42053fbe`. From the actual first flag read, with the
configuration base in `a5` and readable relevant flag bytes, Lean verifies:

- MQTT disabled, or enabled but offline: route to shared cleanup, without
  entering the publish path.
- MQTT enabled and not offline: route to the publication path entry.

Both routes leave the modeled write overlay, I/O, and architectural memory
unchanged before crossing the next boundary. The disabled/offline route
leaves `a0=0` going into cleanup; the proof stops before stack restoration
and makes no claim about eventual delivery or parser/refinement closure.
The same trusted host binder compares these exact gate bytes against the
paired preflighted image in CI.

## Exact cleanup and caller-resume witnesses

`GatewayCleanupWitness.lean` proves by Lean kernel reduction two concrete
valid modeled resume traces. The disabled and offline gate configurations
both run the actual nine-instruction epilogue, restore the prior configured
gateway-state word from its saved register, restore stack and link, take the
actual zero-return caller branch, and reach cleanup past the counter block
without observable I/O or a counter write. The witness with a different
saved return PC fails, rather than assuming a return.

These are nonvacuity and composition checks on two concrete modeled frames.
They do not replace an all-state cleanup/refinement theorem. The gateway
script also validates the actual 20-byte epilogue window at `0x42053ffc`.
