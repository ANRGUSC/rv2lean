# Booting and proving a function in ESP-IDF firmware

From the repository root, with [ESP-IDF v5.4.2](https://github.com/espressif/esp-idf/tree/v5.4.2)
and [Espressif RISC-V QEMU](https://docs.espressif.com/projects/esp-idf/en/v5.4.2/esp32c3/api-guides/tools/qemu.html)
on PATH, run `tools/esp-idf.sh`. It builds the C3 project and checks that the
merged flash contains the application at the offset in the flasher manifest.
A GPTimer alarm notifies a FreeRTOS task from its interrupt handler. The task
calls the merge function on four pairs and writes a success marker with
`esp_rom_printf`. CI requires the marker and return from app_main in the boot log.

Then use the repository's Python dependencies and Lean toolchain to run
`tools/check-idf.sh`. The underlying lift is

```sh
bin/rv2lean build/idf/rv2lean_c3.elf build/idf/IdFMerge.lean \
  --symbol merge_component --esp32-c3 --idf-app build/idf/rv2lean_c3.bin \
  --require-scalar --report build/idf/IdFMerge.json
```

[Merge.lean](Merge.lean) proves unsigned maximum for **all** input words
under the generated entry assumptions. Inspect the JSON for the ELF, application,
selected byte range and each initialized segment. The untrusted reader checks
the app descriptor's ELF digest, app digest, checksum, C3 chip ID, boot entry,
flash mapping, segment extents, RAM aliases and the selected instruction bytes.
It supports plain SHA-appended images with the standard app descriptor. It
excludes BSS, noinit and instruction RAM aliases from the initialized data view.
The hashes check consistency and provide no signature or secure boot guarantee.

The kernel checks the selected bytes under RV2Lean semantics. The loader,
boot chain, timer, interrupt, ROM call, scheduler and task context are outside
that theorem. The emulated run exercises them. No board or radio is required.
