#!/bin/bash
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -m venv --system-site-packages "$tmp/venv"
"$tmp/venv/bin/python" -m pip install ${PIP_BUILD_ARGS:-} "$repo"
cd "$tmp"
export XDG_CACHE_HOME="$tmp/cache"
cp "$repo/lean-toolchain" .
cat >lakefile.toml <<TOML
name = "consumer"
[[require]]
name = "rv2lean"
path = "$repo"
[[lean_lib]]
name = "Consumer"
TOML
"$tmp/venv/bin/rv2lean" "$repo/artifacts/c_mix.elf" Consumer.lean --require-scalar
lake build RV2Lean Consumer
cat >Proof.lean <<'LEAN'
import RV2Lean
import Consumer
open RV2Lean Machine.RiscV
example (s : State) (x y z : Nat) :
    Correct Consumer.image (enter Consumer.image.entry x y z s) (Consumer.scalar x y z) :=
  Consumer.scalar_correct x y z s
LEAN
lake env lean -DwarningAsError=true Proof.lean

# Exercise the installed commands in a consumer directory without repository imports.
cli="$tmp/venv/bin/rv2lean"
"$tmp/venv/bin/python" "$repo/tests/test_adoption.py"
cp "$repo/artifacts/c_bigger.elf" firmware.elf
"$cli" doctor --prepare
"$cli" scan firmware.elf --report inventory.json
"$cli" verify firmware.elf --symbol bigger --contract 'result == max(a0, a1)' --report check.json
"$tmp/venv/bin/python" - <<'PY'
from pathlib import Path
import hashlib
import json

scan = json.loads(Path("inventory.json").read_text())
assert scan["status"] == "inventory", scan
assert any(f["name"] == "bigger" and f["status"] == "candidate" for f in scan["functions"]), scan
result = json.loads(Path("check.json").read_text())
assert result["status"] == "verified" and result["symbol"] == "bigger", result
assert result["sha256"] == hashlib.sha256(Path("firmware.elf").read_bytes()).hexdigest(), result
PY

# Reuse the path deliberately. A failed proof must not leave a green report.
if "$cli" verify firmware.elf --symbol bigger --contract 'result == a0' --report check.json; then
    echo 'Accepted a false contract for bigger(0, 1)' >&2
    exit 1
fi
"$tmp/venv/bin/python" - <<'PY'
from pathlib import Path
import json

result = json.loads(Path("check.json").read_text())
assert result["status"] == "unproved", result
PY

# Compare the two inline forms on the bundled C and Rust images.
"$cli" scan firmware.elf --check-scalar --report checked.json
for lang in c rust; do
    ext=c
    if [[ $lang == rust ]]; then ext=rs; fi
    "$cli" verify "$repo/artifacts/${lang}_bigger.elf" --symbol bigger \
        --contracts "$repo/examples/contracts/bigger.$ext" \
        --output ContractCheck.lean --report inline.json
    "$tmp/venv/bin/python" - <<'PY'
from pathlib import Path
import hashlib
import json

result = json.loads(Path("inline.json").read_text())
assert result["status"] == "verified" and result["contract"] == "result == max(a0, a1)", result
assert result["proof_sha256"] == hashlib.sha256(Path("ContractCheck.lean").read_bytes()).hexdigest()
assert json.loads(Path("checked.json").read_text())["counts"] == {"scalar_checked": 1}
PY
done
