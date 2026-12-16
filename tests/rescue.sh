#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
clang-19 --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32 -c tests/rescue.S -o build/rescue.o
ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e product build/rescue.o -o build/rescue.elf
for pair in 'product smt' 'packet joint'; do
  read -r symbol stage <<<"$pair"
  bin/rv2lean build/rescue.elf "build/Late${symbol}.lean" --symbol "$symbol" --adaptive --report "build/$symbol.json"
  python3 - "$symbol" "$stage" <<'PY'
import json,sys
from pathlib import Path
symbol,stage = sys.argv[1:]
r = json.loads(Path("build/"+symbol+".json").read_text())
assert r["adaptive"]["winner"]==stage, r["adaptive"]
assert r["solver"]["models"]>0
assert "theorem domain_inhabited " in Path("build/Late"+symbol+".lean").read_text()
PY
done
