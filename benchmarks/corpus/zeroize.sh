#!/bin/bash
# Bind the independently stated RAM theorem to the locked Mbed TLS ELF.
set -euo pipefail
cd "$(dirname "$0")/../.."
d=benchmarks/corpus
if [[ ${1:-} == --rebuild ]]; then
  (cd "$d" && python3 - <<'BUILD'
import build
for step in (build.fetch,build.compile_lib,build.link):
    step("mbedtls")
BUILD
  )
fi
elf="$d/build/mbedtls/images/mbedtls_platform_zeroize.elf"
sha=22c5f95f3045143b004103cc2dc70b1627d58181418a14b2e0cf71236e8f5f19
printf '%s  %s\n' "$sha" "$elf" | sha256sum -c -
bin/rv2lean "$elf" "$d/build/Zeroize.lean" --auto --explore --symbol mbedtls_platform_zeroize \
  --report "$d/build/Zeroize.json" --require-summary
cat "$d/build/Zeroize.lean" "$d/Zeroize.lean.in" > "$d/build/Clear.lean"
lake env lean -j1 -DwarningAsError=true "$d/build/Clear.lean"
