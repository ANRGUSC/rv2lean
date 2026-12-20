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
