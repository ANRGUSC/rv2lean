#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
clang-19 --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32 -c tests/frontier.S -o build/frontier.o
ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e overlap build/frontier.o -o build/frontier.elf
for pair in 'overlap deep' 'invoke callee' 'fill wide' 'scatter wide' 'reduce wide' 'transfer wide' 'rows wide' 'signedcopy wide' 'stream wide'; do
  read -r symbol mode <<<"$pair"
  bin/rv2lean build/frontier.elf "build/Checked$symbol.lean" --symbol "$symbol" --auto --sparse --expanded \
    --focus --refine --require-summary --rescue "$mode" --report "build/Checked$symbol.json"
done
bin/rv2lean build/frontier.elf build/OpenCaller.lean --symbol invoke --auto --sparse --expanded --open-calls
python3 - <<'PY'
from pathlib import Path
import json
for name in ("overlap","invoke"):
    code = Path("build/Checked"+name+".lean").read_text()
    assert "theorem domain_inhabited " in code and "theorem transform_loaded " in code
assert "Cert.byteStore" in Path("build/Checkedoverlap.lean").read_text()
assert "Cert.fill " in Path("build/Checkedfill.lean").read_text()
assert "Cert.stridedFill 4 8" in Path("build/Checkedscatter.lean").read_text()
assert "Cert.fold " in Path("build/Checkedreduce.lean").read_text()
assert "Cert.copy " in Path("build/Checkedtransfer.lean").read_text()
assert "Cert.copy " in Path("build/Checkedsignedcopy.lean").read_text()
stream = Path("build/Checkedstream.lean").read_text()
assert "Cert.fill " in stream and "Cert.copy " in stream
assert "Cert.stridedFill 2 2" in Path("build/Checkedrows.lean").read_text()
assert json.loads(Path("build/Checkedinvoke.json").read_text())["callback_bindings"]
code = Path("build/OpenCaller.lean").read_text()
assert "Sparse.Linked image" in code and "theorem summary_correct " in code
assert "domain_inhabited" not in code
PY
bin/rv2lean build/frontier.elf build/Multiplier.lean --symbol multiplier --auto --require-scalar
grep -q 'theorem scalar_correct' build/Multiplier.lean
grep -q 'Nat.mul_comm' build/Multiplier.lean
