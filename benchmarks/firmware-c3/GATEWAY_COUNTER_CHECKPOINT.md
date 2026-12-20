# Gateway dispatch-return counter checkpoint

Gateway build evidence: [CI run 50650005454](https://github.com/ANRGUSC/rv2lean/actions/runs/50650005454),
[gateway intake artifact 17376439496](https://github.com/ANRGUSC/rv2lean/actions/runs/50650005454/artifacts/17376439496).
The 18-byte packet sequence at `0x42054188` was recovered from the same
`emptyQueue` bytes in the Lean edge certificate and in the disassembly.
The caller takes this path after returning from `jsonDispatch` at `0x42054184`.

- `python tools/firmware_gateway_counter.py firmware.elf firmware.bin` checks that
  the paired executable files preflight, the frozen function exists, and
  the exact selected bytes match. This is a trusted host extraction step.
- `lake env lean -DwarningAsError=true benchmarks/firmware-c3/GatewayDispatchReturn.lean`
  checks the code-slice theorem. A zero return branches to cleanup without
  changing writes or modeled I/O. A nonzero return, with valid readable and
  writable counter RAM, changes only the four modeled bytes at
  `0x3fca1c80` to the old word plus one modulo 2^32, before cleanup. The
  architectural CPU memory field and the modeled I/O trace are unchanged;
  the board RAM update is modeled in the separate write overlay.

No interrupt steps are modeled in this slice. This does not establish
which return value the actual dispatch procedure produces; the parser,
mutex, deque/effect correspondence, and full application claims remain open.
The counter tracks successful dispatches at this source location, not
all removed records and not external delivery. Frozen denominator unchanged.
