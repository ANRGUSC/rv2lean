#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/realize
d=build/realize
cc=(clang-19 --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32)
ld=(ld.lld-19 --no-relax -m elf32lriscv)
"${cc[@]}" -c tests/realize.S -o "$d/jobs.o"
"${cc[@]}" -Os -ffreestanding -ffunction-sections -c benchmarks/corpus/providers.c -o "$d/provider.o"
"${ld[@]}" -Ttext=0x80000 --gc-sections -e count_job "$d/provider.o" -o "$d/provider.elf"
for sym in submit countdown; do
    "${ld[@]}" -Ttext=0x20000 -e "$sym" "$d/jobs.o" -o "$d/$sym.elf"
done
python3 tools/realize.py "$d/submit.elf" "$d/Jobs.lean" --args 4096 768 8 4 2 1 3 5 \
    --provider "$d/provider.elf" --word 4096=0x80000 --word 4100=8192 --word 8192=17
python3 tools/realize.py "$d/countdown.elf" "$d/Countdown.lean" --args 3 768 8 4 2 1 3 5
grep -q 'theorem provider_required' "$d/Jobs.lean"
grep -q 'Flow.blocked ' "$d/Countdown.lean"
lake env lean -DwarningAsError=true tests/Realize.lean
python3 - <<'PY'
from pathlib import Path
p = Path("build/realize")
jobs = (p/"Jobs.lean").read_text()
a,b = jobs.split("namespace Provider\n")
bad = {
    "WrongBytes": a + "namespace Provider\n" + b.replace("text := [","text := [(0,0,0,0),",1),
    "WrongTarget": jobs.replace("(4098, 8)","(4098, 9)"),
    "TooDeep": (p/"Countdown.lean").read_text().replace("| 10 => 3\n","| 10 => 4\n")
}
for name,src in bad.items():
    assert src != (p/("Countdown.lean" if name=="TooDeep" else "Jobs.lean")).read_text()
    (p/(name+".lean")).write_text(src)
PY
for name in WrongBytes WrongTarget TooDeep; do
    if lake env lean "$d/$name.lean" >"$d/$name.log" 2>&1; then
        echo "Unexpected success for $name" >&2
        exit 1
    fi
    grep -q 'error:' "$d/$name.log"
done
