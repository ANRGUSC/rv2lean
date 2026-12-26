# Dispatch classification on GW-D

The dispatch return register answers a different question from the queue
cursors. A failed local attempt still consumes an admitted occurrence. The
gateway counter increments only on local success.

## Reproduce

From the repository root with the pinned Lean toolchain and the Python
requirements installed, run

```sh
lake build GatewayPublishFIFO GatewayPublishWitness GatewayPublishJoined GatewayOrderedDispatch
python tools/firmware_gateway_publish.py firmware.elf firmware.bin --require-original
python tools/firmware_gateway_replay.py firmware.elf firmware.bin
```

The original pair is [GW-D artifact 17398568244](https://github.com/ANRGUSC/rv2lean/actions/runs/50679508275/artifacts/17398568244).
It expires on January 4, 2027. The same archive is one of the preserved
[original pairs](README.md#rebind-all-proof-inputs-to-the-original-firmware).
The strict check expects ELF
`1c7f1cafd589e27cc12e9e4b1ff834676434189d7925bd8a466976fbf5fce83b`
and app BIN
`7051d62967dc8622a6ce798fd5e7f7229dc3a5255f77b8d81f88c2ff4c1d402d`.
For a fresh development rebuild, omit `--require-original` to check the
selected windows and report both new hashes and whether the pair is original.
The host checks executable-section agreement and reconstructs the dispatch
packet lists and two DROM keys. The broader replay also checks boundaries
inside the enclosing functions in Lean. The fixture RAM and the scheduler
are independent of these extraction checks.

## General proof

`GatewayPublish.label_iff` characterizes exactly when the checker accepts a
completion. It needs a unique active ID matching the observed one and a
matching independently sampled resident queue. `GatewayPublish.classify`
connects that observation to the linked parser-result and dispatch-return
gates. On the successful parse arm, both `GatewayPublish.Returned` and
the resulting `execution` require an uninterrupted sequence of `.run`
steps from dispatch entry through return. No dispatch, counter mapping or
successful return is assumed on the parse-error arm. Success requires a
readable and writable counter, with increment modulo 2^32.

`GatewayPublishFIFO.compiled_classification` derives the new coherent ledger
and machine representation from a same-block physical history ending in an
active slot. The last event can be a producer admission. A frame premise
connects that last event to the parser gate on error or the caller return on
successful parse. The proof derives preservation of both cursors across the
counter store from disjoint addresses. The event label comes from the ABI
registers. Coverage of the history premises and of the supplied callee
continuation remains open.

[GatewayOrderedDispatch.ordered](GatewayOrderedDispatch.lean) allows both
ordinary advances and switches between blocks on a stable deque map.
The occurrence is the map entry and slot index. A second removal requires
completion of the first. Producers can commit between removal and completion.
The proof fixes the dispatch image to the linked windows in this directory.
It obtains the label from the ABI and proves preservation of all eight
iterator words through the caller branch and any counter store. The
single-consumer rule and correspondence of parser state to the active
record still need justification at the application level.

`GatewayOrderedDispatch.Completion.noExternalInputs` excludes interrupt
entry, interrupt return and ROM UART results anywhere in a completed
dispatch attempt. Matching the caller PC alone would allow an interrupt
return to restore an unrelated saved CPU or an interrupt to enter the
epilogue directly. The board model still supports these inputs for other
proofs. Extending this dispatch proof to interrupted runs would require
showing how handlers preserve the state used by the callee.

## Concrete runs

For the single-key object fixture in `GatewayPublishWitness`, the successful
parse gate at `0x42054156` leads into the actual linked dispatch. ArduinoJson
looks up `origin`, then `topic`, then `origin` again. The slot key resides
outside the two DROM literals, forcing the compiled `strcmp`. Disabled and
offline configurations return zero with the original stack pointer and
gateway state, reaching the caller after 205 and 208 instructions respectively.
The next instruction skips the increment. Enabled and online reaches
`0x42053fcc`, outside the return witness, and cannot reuse its result.

`GatewayPublishJoined` carries one board through the linked copy of
`{"topic":1}`, the reader argument setup, the pop, the mutex-give call,
both compiled error conversions, the disabled dispatch and the caller
branch. It checks the restored gateway state, unchanged counter, empty
physical queue and failed classification. Two explicit models bridge gaps.

* At `parseVariant`, a restricted model reads the actual range and constructs
  an ArduinoJson object for the exact five-character key and a decimal digit.
  The object uses the owned-key bit, unsigned integer tag, head/tail pointers
  and slot layout observed at `0x4205372e`, `0x42036c1a` and `0x42051310`.
  This models only the fields used here. It does not replay the parser.
* At `xQueueGenericSend`, the model requires the compiled target, return
  address, mutex handle and arguments, then resumes at the saved link with
  success and no other modeled effects. It does not prove mutex semantics.

The producer serializer, general parser, FreeRTOS handoffs, concurrency,
enabled publication path and device execution remain outside these witnesses.
Neither frozen GW-D claim closes from these results alone.
