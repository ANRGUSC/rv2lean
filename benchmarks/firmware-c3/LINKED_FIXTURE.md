# Linked call/return regression

This is an ESP-IDF C3 toolchain fixture, **not** one of the frozen industrial
applications or an application-level proof. It is useful because the real
linked call, both feasible callee branches, and return span two executable
windows at their original addresses.

Source: [archived paired ELF/BIN](https://github.com/ANRGUSC/rv2lean/actions/runs/50222443619/artifacts/17194221326).

- ELF SHA-256: `3e6530149d77174b24b739d43165a3f744671b4b38d40ef9db9b0bef7f0278ae`
- BIN SHA-256: `4b897b2bd724eea72682a8a028bcb508aa8ab60a8d09e0c4ed39f8fdd2f34c47`
- `app_main` call: `0x42004b50` = `1d20`; linked callee
  `merge_component` entry `0x42004b76` = `6373b5002e858280`;
  return PC is `0x42004b52`.

Check that both exact executable slices match the preflight-validated pair
before interpreting the theorem as evidence for the archive. This correspondence
uses trusted host parsing and is not proved by the theorem. Run
`lake env lean -DwarningAsError=true tests/C3FixtureCall.lean`
to check the functional argument over the two literal windows. For any initial
register operands in a ready modeled board state at the call PC, both compare
paths return the unsigned maximum and leave memory, modeled writes, and modeled
I/O unchanged. The proof runs only ordinary CPU steps and makes no claim about
interrupts, caller behavior before/after this call, or end-to-end applications.
