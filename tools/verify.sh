#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
(cd vendor && sha256sum -c SHA256SUMS)
(cd artifacts && sha256sum -c SHA256SUMS)
lake build
lake env lean -DwarningAsError=true Audit.lean
python3 tests/test_lift.py -v
tools/compile.sh
(cd artifacts && sha256sum -c SHA256SUMS)
tools/regenerate.sh
git diff --exit-code -- artifacts Generated
lake build
lake env lean -DwarningAsError=true Audit.lean
python3 tests/differential.py
