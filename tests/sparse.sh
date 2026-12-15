#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
clang-19 --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32 -c tests/sparse.S -o build/sparse.o
ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e remote build/sparse.o -o build/sparse.elf
run=(bin/rv2lean build/sparse.elf --symbol remote --auto --sparse --require-summary)
"${run[@]}" build/Remote.lean --report build/remote.json
"${run[@]}" build/Remote.lean --check
"${run[@]}" build/RemoteFocus.lean --focus --report build/remote-focus.json
python3 - <<'PY'
from pathlib import Path
import json
full = json.load(open("build/remote.json"))
focused = json.load(open("build/remote-focus.json"))
assert full["certificate"] == "total inputs + sparse state"
assert full["sparse_selection"]["discovered"] == 10
assert focused["certificate"] == "total restricted-inputs + sparse state"
assert focused["flow"]["blocked"] == {"0x2001c":"outside sparse selection"}
s = Path("build/Remote.lean").read_text()
bad = s.replace("(0x13, 0x5, 0x75, 0x0)", "(0x13, 0x5, 0x85, 0x0)", 1)
assert bad != s
Path("build/RemoteForged.lean").write_text(bad)
PY
cat >>build/Remote.lean <<'LEAN'
example : Sparse.fetch Remote.image 0x20500 = none := by decide +kernel
example : Remote.accepts ⟨64,64,[0],[]⟩ = true := by decide +kernel
example : Remote.accepts ⟨64,64,[1],[]⟩ = true := by decide +kernel
def dense : Image := ⟨0x20000, 0x20000, Remote.image.text.take 8 ++
  List.replicate 1024 (255,255,255,255) ++ Remote.image.text.drop 8⟩
theorem loaded : Sparse.Loaded Remote.image dense := Sparse.Loaded.of_check (by decide +kernel)
example : Sparse.checkLoad Remote.image {dense with base := 0x20004} = false := by decide +kernel
#print axioms loaded
#print axioms Remote.transform_loaded
LEAN
cat >>build/RemoteFocus.lean <<'LEAN'
example : RemoteFocus.accepts ⟨64,64,[0],[]⟩ = false := by decide +kernel
example : RemoteFocus.accepts ⟨64,64,[1],[]⟩ = true := by decide +kernel
#print axioms RemoteFocus.transform_loaded
LEAN
lake env lean -DwarningAsError=true build/Remote.lean
lake env lean -DwarningAsError=true build/RemoteFocus.lean
if lake env lean build/RemoteForged.lean >build/remote-forged.log 2>&1; then exit 1; fi
grep -q 'error:' build/remote-forged.log
