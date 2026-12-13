#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LC_ALL=C SOURCE_DATE_EPOCH=0
mkdir -p build artifacts/imc
clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -ffreestanding -ffunction-sections -fno-unroll-loops -O2 -c examples/kernels.c -o build/c3.o
rustc +1.85.0 --edition=2021 --target riscv32imc-unknown-none-elf --crate-type lib -C opt-level=s -C panic=abort --emit=obj examples/kernels.rs -o build/rust3.o
for lang in c rust; do
    names=(mix bigger square_n)
    if [[ $lang == c ]]; then names+=(bump caller nested); fi
    for name in "${names[@]}"; do
        ld.lld-19 -m elf32lriscv --build-id=none --gc-sections -T examples/esp32c3.ld -e "$name" "build/${lang}3.o" -o "artifacts/imc/${lang}_$name.elf"
    done
done
