#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
for item in artifacts/*.elf; do
  name=$(basename "$item" .elf | sed -E 's/(^|_)(.)/\U\2/g')
  python3 tools/lift.py "$item" "Generated/$name.lean"
done
