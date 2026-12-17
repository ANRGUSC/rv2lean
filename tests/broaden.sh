#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
d=$(mktemp -d build/broaden.XXXXXX)
trap 'rm -rf "$d"' EXIT
cat > "$d/test.S" <<'ASM'
.text
.globl choose
.type choose, @function
choose:
  li t0, 1
  beq a0, t0, first
  addi a0, a0, 3
  ret
first:
  addi a0, a0, 7
  ret
.size choose, .-choose
ASM
clang-19 --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32 -c "$d/test.S" -o "$d/test.o"
ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e choose "$d/test.o" -o "$d/test.elf"
python3 tools/lift.py "$d/test.elf" "$d/Prior.lean" --symbol choose --auto --require-summary \
    --witnessed --sparse --focus --report "$d/report.json"
python3 tools/broaden.py "$d/test.elf" "$d/Prior.lean" "$d/report.json" "$d/Joined.lean"
sed 's/prior.strict extra/prior.strict prior/' "$d/Joined.lean" > "$d/Invalid.lean"
if lake env lean "$d/Invalid.lean" > "$d/reject.log" 2>&1; then
    echo "unexpected acceptance of redundant arm"
    exit 1
fi
grep -q 'error:' "$d/reject.log"
printf 'import RV2Lean.Inputs\ntheorem local_only : True := trivial\n' > "$d/A.lean"
printf 'import RV2Lean.Inputs\nexample : True := local_only\n' > "$d/B.lean"
printf 'import RV2Lean.Fields\nexample : True := trivial\n' > "$d/C.lean"
lake env lean --run tools/Batch.lean "$d/A.lean" "$d/A.lean" > "$d/pass.log"
grep -q 'verified 1 ' "$d/pass.log"
for bad in B C; do
    if lake env lean --run tools/Batch.lean "$d/A.lean" "$d/$bad.lean" > "$d/$bad.log" 2>&1; then
        echo "accepted leaked state or a changed import header"
        exit 1
    fi
done
grep -q 'local_only' "$d/B.log"
grep -q 'different imports' "$d/C.log"
