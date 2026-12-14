#!/bin/bash
# Run with ESP-IDF 5.4.2 and Espressif's RISC-V QEMU on PATH.
set -euo pipefail
cd "$(dirname "$0")/.."
out="$PWD/build/idf"
mkdir -p "$out"
export IDF_TARGET=esp32c3 IDF_COMPONENT_MANAGER=0 SOURCE_DATE_EPOCH=1735689600
idf.py -C examples/esp-idf -B "$out" -D SDKCONFIG="$out/sdkconfig" build
(cd "$out" && python -m esptool --chip esp32c3 merge_bin --fill-flash-size 4MB -o merged.bin @flash_args)
python tools/boot_c3.py "$out"
