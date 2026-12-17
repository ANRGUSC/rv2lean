#!/bin/bash
# Two callback sites transfer to different functions in one external RX segment.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
d=$(mktemp -d build/bank.XXXXXX)
trap 'rm -rf "$d"' EXIT
cat > "$d/client.S" <<'ASM'
.text
.globl client
.type client, @function
client:
  addi sp, sp, -16
  sw ra, 12(sp)
  sw a0, 8(sp)
  lw t0, 0(a0)
  jalr t0
  lw a1, 8(sp)
  lw t0, 4(a1)
  jalr t0
  lw ra, 12(sp)
  addi sp, sp, 16
  ret
.size client, .-client
ASM
cat > "$d/helpers.S" <<'ASM'
.text
.globl helpers
.type helpers, @function
helpers:
  addi a0, a0, 3
  ret
.size helpers, .-helpers
.globl second
.type second, @function
second:
  addi a0, a0, 7
  ret
.size second, .-second
ASM
for part in client helpers; do
    clang-19 --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32 -c "$d/$part.S" -o "$d/$part.o"
    base=0x20000
    if [[ "$part" == helpers ]]; then base=0x80000; fi
    ld.lld-19 --no-relax -m elf32lriscv -Ttext=$base -e "$part" "$d/$part.o" -o "$d/$part.elf"
done
python3 tools/realize.py "$d/client.elf" "$d/Proof.lean" --args 4096 768 8 4 2 1 3 5 \
    --provider "$d/helpers.elf" --provider-entry 0x80008 --word 4096=0x80000 --word 4100=0x80008
grep -q 'def cb1 ' "$d/Proof.lean"
sed 's/then cb1 else/then cb0 else/' "$d/Proof.lean" >"$d/Wrong.lean"
if lake env lean "$d/Wrong.lean" > "$d/reject.log" 2>&1; then
    echo "two sites unexpectedly accepted one target"
    exit 1
fi
grep -q 'is false' "$d/reject.log"
