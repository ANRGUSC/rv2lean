#!/bin/bash
# Runs after frontier.sh, which builds the ELF and independent certificates.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 tools/compose.py build/frontier.elf build/Resolved.lean --symbol invoke
lake env python3 tools/parts.py build/Checkedsignedcopy.lean --limit 3000
lake env python3 tests/check_parts.py
sed 's/witnessRegs 1048576) = true/witnessRegs 1) = true/' build/Checkedscatter.lean >build/Invalid.lean
lake env lean --run tools/Retry.lean build/Invalid.lean build/Checkedscatter.lean >build/retry.log 2>build/retry.err
grep -Fxq 'verified 1' build/retry.log
if lake env lean --run tools/Retry.lean build/Invalid.lean >build/retry-negative.log 2>&1; then exit 1; fi
if lake env lean --run tools/Batch.lean build/Checkedscatter.lean build/Invalid.lean >build/batch-negative.log 2>&1; then exit 1; fi
grep -q 'is false' build/batch-negative.log
lake env lean --run tools/Batch.lean build/Checkedscatter.lean build/Checkedscatter.lean
# Even if a helper is valid in isolation it cannot be installed at an address
# with different bytes in the final image.
python3 - <<'PY'
from pathlib import Path
p = Path("build/Resolved.lean")
src = p.read_text()
prefix,body = src.rsplit("def image : Image where",1)
body = body.replace("text := [", "text := [(0,0,0,0),",1)
Path("build/FalseRom.lean").write_text(prefix+"def image : Image where"+body)
PY
if lake env lean build/FalseRom.lean >build/false-rom.log 2>&1; then exit 1; fi
grep -q 'error:' build/false-rom.log
