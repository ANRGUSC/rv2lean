#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
out="$PWD/build/idf"
bin/rv2lean "$out/rv2lean_c3.elf" "$out/IdFMerge.lean" --symbol merge_component \
  --esp32-c3 --idf-app "$out/rv2lean_c3.bin" --report "$out/IdFMerge.json" --require-scalar
lake env lean -DwarningAsError=true -R "$out" -o "$out/IdFMerge.olean" "$out/IdFMerge.lean"
LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}" lake env lean -DwarningAsError=true examples/esp-idf/Merge.lean
python3 tests/idf.py
