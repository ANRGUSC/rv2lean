#!/bin/bash
# Check the exact linked LVGL function and the independently written theorem.
set -euo pipefail
cd "$(dirname "$0")/../.."
d=benchmarks/corpus
if [[ ${1:-} == --rebuild ]]; then
  (cd "$d" && python3 - <<'BUILD'
import build
for step in [build.fetch,build.compile_lib,build.link]:
    step("lvgl")
BUILD
  )
fi
elf="$d/build/lvgl/images/_lv_ll_get_len.elf"
sha=8abbc786d82744613c6c01956956f22a6ea5c95d31ccf81b5858dfc5a513051f
printf '%s  %s\n' "$sha" "$elf" | sha256sum -c -
module="Case${sha:0:16}"
bin/rv2lean "$elf" "$d/build/$module.lean" --symbol _lv_ll_get_len --auto --require-summary
cat "$d/build/$module.lean" "$d/ListLength.lean.in" > "$d/build/ListLength.lean"
lake env lean -j1 -DwarningAsError=true "$d/build/ListLength.lean"
