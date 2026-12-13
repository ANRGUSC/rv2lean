#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
for item in artifacts/*.elf; do
  name=$(basename "$item" .elf | sed -E 's/(^|_)(.)/\U\2/g')
  python3 tools/lift.py "$item" "Generated/$name.lean" --require-summary
done
for item in artifacts/imc/*.elf; do
  name=$(basename "$item" .elf | sed -E 's/(^|_)(.)/\U\2/g')
  ./bin/rv2lean "$item" "Generated/IMC$name.lean" --esp32-c3 --require-summary
done
