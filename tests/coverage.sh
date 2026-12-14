#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
clang-19 --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32 -c tests/opcodes.S -o build/ops.o
ld.lld-19 --no-relax -m elf32lriscv -T examples/link.ld -e entry build/ops.o -o build/ops.elf
python3 tools/sail-corpus.py --check-ops build/ops.elf
./bin/rv2lean build/ops.elf build/AllOps.lean
test "$(awk '$1 == "/-" {print $3}' build/AllOps.lean | sort -u | wc -l)" -eq 45

# Compose a branch and unsigned subtractions in a total scalar proof.
clang-19 --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32 -O2 -ffreestanding \
  -c tests/absdiff.c -o build/absdiff.o
ld.lld-19 -m elf32lriscv -T examples/link.ld -e absdiff build/absdiff.o -o build/absdiff.elf
./bin/rv2lean build/absdiff.elf build/AbsDiff.lean --require-scalar
./bin/rv2lean build/absdiff.elf build/AbsDiff.lean --require-scalar --check
echo '-- stale' >> build/AbsDiff.lean
if ./bin/rv2lean build/absdiff.elf build/AbsDiff.lean --check 2>build/stale.log; then
  echo 'stale module accepted' >&2
  exit 1
fi
grep -q 'generated file is stale' build/stale.log
grep -q '^-- stale$' build/AbsDiff.lean
sed -i '$d' build/AbsDiff.lean

# Prove the same countdown induction after relinking at an unrelated address.
sed 's/0x80010000/0x2000/' examples/link.ld >build/relocated.ld
clang-19 --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32 -ffreestanding \
  -ffunction-sections -fno-unroll-loops -O2 -c examples/kernels.c -o build/relocated.o
ld.lld-19 -m elf32lriscv --gc-sections -T build/relocated.ld -e square_n \
  build/relocated.o -o build/relocated.elf
./bin/rv2lean build/relocated.elf build/Relocated.lean --require-scalar
grep -q 'base := 0x00002000' build/Relocated.lean

if ./bin/rv2lean artifacts/c_mix.elf build/Invalid.lean --esp32-c3 2>build/profile.log; then
  echo 'invalid ESP32-C3 code address accepted' >&2
  exit 1
fi
grep -q 'outside ESP32-C3' build/profile.log

# An unseen loop with several updates and a loop-invariant third argument.
for isa in rv32im rv32imc; do
  clang-19 --target=riscv32-unknown-elf -march="$isa" -mabi=ilp32 -ffreestanding \
    -fno-unroll-loops -O2 -c tests/recurrence.c -o build/recurrence.o
  ld.lld-19 -m elf32lriscv -T examples/link.ld -e recurrence build/recurrence.o -o build/recurrence.elf
  ./bin/rv2lean build/recurrence.elf build/Recurrence.lean --require-scalar
  grep -q '^def update (z x' build/Recurrence.lean
done
./bin/rv2lean artifacts/imc/c_bump.elf build/ArrayProof.lean --require-summary --esp32-c3
if ./bin/rv2lean artifacts/imc/c_bump.elf build/BadScalar.lean --require-scalar 2>build/array.log; then
  echo 'array contract mistaken for scalar' >&2
  exit 1
fi
grep -q 'scalar extraction profile' build/array.log
if ./bin/rv2lean build/ops.elf build/BadSummary.lean --require-summary 2>build/state.log; then
  echo 'whole-state theorem mistaken for total summary' >&2
  exit 1
fi
grep -q 'no total summary' build/state.log

# Exercise the strided rule without compressed instructions or an SDK. A
# different functional expression must fail against the unchanged bytes.
clang-19 --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32 -Os -ffreestanding \
  -c tests/stride.c -o build/stride.o
ld.lld-19 -m elf32lriscv -T examples/link.ld -e combine build/stride.o -o build/stride.elf
./bin/rv2lean build/stride.elf build/Streams.lean --require-summary
grep -q '^theorem array_correct' build/Streams.lean
sed '/^  let v := mask/s/ + / * /' build/Streams.lean >build/Changed.lean
if cmp -s build/Changed.lean build/Streams.lean || \
   lake env lean build/Changed.lean >build/Changed.log 2>&1; then
  echo 'Failed to reject an incorrect strided summary' >&2
  exit 1
fi
grep -q 'error:' build/Changed.log

# A second operator and a non-compressed code layout use the reduction rule.
clang-19 --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32 -O2 -ffreestanding \
  -fno-unroll-loops -c tests/reduce.c -o build/checksum.o
ld.lld-19 -m elf32lriscv -T examples/link.ld -e checksum build/checksum.o -o build/checksum.elf
bin/rv2lean build/checksum.elf build/Checksum.lean --require-summary
grep -q '^def combine .*\^\^\^' build/Checksum.lean
sed '/^def combine /s/\^\^\^/+/' build/Checksum.lean >build/BadReduction.lean
if lake env lean build/BadReduction.lean >build/BadReduction.log 2>&1; then
  echo 'Incorrect accumulator operation was accepted' >&2
  exit 1
fi
grep -q 'error:' build/BadReduction.log
