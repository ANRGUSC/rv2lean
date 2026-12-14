#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
riscv64-unknown-elf-gcc -march=rv32imc -mabi=ilp32 -O2 -ffunction-sections \
  -msmall-data-limit=0 -ffreestanding -nostdlib -c examples/firmware/firmware.c -o build/fw.o
ld.lld-19 -m elf32lriscv --build-id=none -T examples/firmware/c3.ld build/fw.o -o build/fw.elf
lake build RV2Lean
lift() {
  local name=$1
  shift
  bin/rv2lean build/fw.elf "build/$name.lean" --esp32-c3 --report "build/$name.json" "$@"
}
lift MixKey --symbol mix_key --require-summary
lift AdvanceCounter --symbol advance_counter
lift TxFifo --symbol tx_fifo
lift RomTx --symbol rom_tx --uart-rom --state-only
lift Echo --address 0x42010028 --size 12 --require-summary
lift Fallback --symbol echo --state-only
lift App --symbol app_main --include mix_key --state-only --uart-rom
{
  echo 'import Lean'
  echo 'import RV2Lean.ESP32C3'
  # Keep the dependency of each generated proof when concatenating modules.
  modules=(MixKey AdvanceCounter TxFifo RomTx Echo Fallback App)
  for name in "${modules[@]}"; do
    sed -n '/^import /p' "build/$name.lean"
  done | sort -u
  for name in "${modules[@]}"; do
    sed '/^import /d' "build/$name.lean"
  done
  cat examples/firmware/Proof.lean.in
} >build/Firmware.lean
lake env lean -DwarningAsError=true build/Firmware.lean
python3 tests/firmware.py
