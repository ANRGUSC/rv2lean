# Working with a firmware ELF

To reproduce the RV2Lean 0.3 application experiments, use the
[ESP32-C3 development guide](../benchmarks/firmware-c3/README.md).
It covers paired ELF and app inputs, kernel replay, and the limits of the
gateway, Tasmota and ESPHome results. The freestanding example below
shows how to start with a smaller executable.

The [reproduction script](../tools/firmware.sh) builds a freestanding RV32IMC example with GCC, links it at ESP32-C3 addresses and invokes RV2Lean on both individual functions and the application. Use the Debian 13 toolchains listed in [CI](../.github/workflows/check.yml).

```bash
tools/firmware.sh
bin/rv2lean build/fw.elf build/Key.lean --symbol mix_key --esp32-c3 \
  --require-summary --report build/Key.json
bin/rv2lean build/fw.elf build/ByAddress.lean --address 0x42010028 --size 12 \
  --require-scalar
bin/rv2lean build/fw.elf build/Whole.lean --symbol app_main --include mix_key \
  --esp32-c3 --state-only --uart-rom --report build/Whole.json
```

## Selection and trust

* Use a unique, sized `STT_FUNC` or supply a virtual address and byte length. A stripped binary needs an explicit size. Repeating `--include` extends the contiguous span through the specified callees. Every instruction in the span must decode, including intervening padding and functions. Targets must land on decoded instruction boundaries. Unrelated text outside the selection receives no certificate.
* One file-backed RX segment must contain the entire chosen span. The ELF can have multiple segments. Writable-executable, overlapping, malformed and wrapping mappings, dynamic loading, TLS and allocated relocations are rejected. Without a selector the small-image profile requires one RX load segment and at most 4096 bytes.
* The producer emits the selected instructions, entry and base plus `dataImage` with non-executable segment contents, permissions and zero-fill extents. `initialized` relates them to the ordinary machine's initial memory. The data image alone does not prove that the program starts in that state. A read-only theorem states the actual load premises it needs. Data that shares an RX segment is outside this loading model.
* `--report` records ELF and segment SHA-256 hashes, file offsets, virtual and physical addresses, selected extent, call continuations, loop headers, latches and exits. It proposes parent loops, invariant registers, constant strides, stack adjustments and memory addresses relative to entry arguments or sp. Conflicting offsets at joins become unknown. The analysis treats calls as returning and clobbering volatile registers. These are analysis hints. Lean checks the proposed execution and any generated summary separately.
* The theorem concerns the bytes in the module. The ELF parser, symbol choice, external loader, physical flash mapping and deployment process remain outside that theorem. Use `--check` and compare the manifest with the deployed artifact.

## Two execution models

The [base machine](../RV2Lean/Core.lean) uses bounded, zero-based RAM. A store to a peripheral address with empty RAM faults. The [C3 environment](../RV2Lean/ESP32C3.lean) is a separate interpreter with sparse virtual memory. It decodes the same packets, delegates ordinary register arithmetic and control flow, and implements aligned loads and stores using ELF region permissions and a write log. It has a single hart and explicit inputs for ROM status and interrupts. A failed board step returns `none`.

The [application proof](../examples/firmware/Proof.lean.in) checks this specific execution using kernel reduction.

1. Start `app_main` at 0x42010048 with a 64-byte stack, sp = 0x3fc90080, zero return address, initialized counter 5 and zero-filled packet count.
2. Follow the compiled calls to increment the counter, add a read-only key byte, XOR the result, write the UART FIFO and call the UART ROM routine.
3. Supply UART status zero at the ROM entry. After 43 local instructions and the one ROM event, the PC is zero, sp and s0 are restored, the counter is 6, the packet count is 1, and the ordered observations are FIFO byte 72 and ROM byte 6.

The opt-in `--uart-rom` flag admits an AUIPC/JALR pair targeting the [C3 ROM UART entry](https://github.com/espressif/esp-idf/blob/master/components/esp_rom/esp32c3/ld/esp32c3.rom.ld) at 0x40000068. It requires `--esp32-c3 --state-only` and an explicit IMC selection. The base execution leaves the selected code there. Only the board model consumes an external status and resumes at ra. It assumes the other registers survive the call.

The FIFO model records the low byte of a word written to the [UART0 register base](https://github.com/espressif/esp-idf/blob/master/components/soc/esp32c3/register/soc/reg_base.h) using the [UART register map](https://github.com/espressif/esp-idf/blob/master/components/soc/esp32c3/register/soc/uart_reg.h). The [memory bounds](https://github.com/espressif/esp-idf/blob/master/components/soc/esp32c3/include/soc/soc.h) screen virtual ranges. An interrupt may transfer to a decoded handler in the image. A modeled return restores the interrupted context and preserves memory and effects. Nested interrupts are refused.

These are environment contracts. They omit boot, MMU aliases, actual ROM internals, UART timing and readiness, CSR-level interrupt entry, RTOS scheduling, radio and DMA. The [Espressif component benchmark](../benchmarks/esp32/) executes real component code in QEMU user mode. Neither experiment establishes physical device behavior.

## Bootable ESP-IDF images

The [separate C3 boot test](../examples/esp-idf/) uses the official SDK,
bootloader, partition table and Espressif QEMU. Pass `--esp32-c3 --idf-app app.bin`
with a symbol or a bounded address in the application ELF. This profile
recognizes linker padding, DROM, writable instruction RAM and initialized
application segments. It checks the selected instruction bytes in both
files and writes the exact application offset to the JSON report. The
application descriptor binds its ELF digest, including ELF debug data.
Keep the original ELF with its generated BIN. A stripped or relinked copy
has a different digest. Code on hardware that can write IRAM must still
establish that the selected code remains unchanged during execution.
