#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
clang-19 --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32 -c tests/adaptive.S -o build/adaptive.o
ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e threshold build/adaptive.o -o build/adaptive.elf
run=(bin/rv2lean build/adaptive.elf build/Budget.lean --symbol threshold --adaptive)
"${run[@]}" --report build/budget.json
"${run[@]}" --check
bin/rv2lean build/adaptive.elf build/Guided.lean --symbol threshold --adaptive \
  --prior-report build/budget.json --report build/guided.json
python3 - <<'PY'
from pathlib import Path
import json
r = json.loads(Path("build/budget.json").read_text())
g = json.loads(Path("build/guided.json").read_text())
tiers = [a["tier"] for a in g["adaptive"]["attempts"]]
assert tiers[:2] == ["refine","standard"] and len(set(tiers)) == len(tiers)
assert g["certificate"] == r["certificate"]
assert r["adaptive"]["winner"] == "refine"
assert [a["tier"] for a in r["adaptive"]["attempts"]] == ["standard","explore","sparse","expanded","refine"]
assert r["screen"][0] == "true" and r["witness"]["args"][0] == 73
assert r["certificate"] == "total restricted-inputs + sparse state"
src = Path("build/Budget.lean").read_text()
assert "#eval" not in src and "decide +kernel" in src
bad = src.replace("(.leaf 0x20000 ", "(.leaf 0x20004 ", 1)
assert src != bad
Path("build/WrongIndex.lean").write_text(bad)
PY
cat >>build/Budget.lean <<'LEAN'
example : Budget.accepts ⟨64,64,[73],[]⟩ = true := by decide +kernel
example : Budget.accepts ⟨64,64,[72],[]⟩ = false := by decide +kernel
#print axioms Budget.transform_loaded
LEAN
lake env lean -DwarningAsError=true build/Budget.lean
if lake env lean build/WrongIndex.lean >build/index-reject.log 2>&1; then exit 1; fi
grep -q "error:" build/index-reject.log
