#!/bin/bash
# Test of the hosted script mode (agent ci-adhoc): what a script finds on the runner. Not for merging.
[ -f lean-toolchain ] || cd lean
lake env lean --version > "$ADHOC_OUT/lean-version.txt" 2>&1
echo "lean exit status $?"
echo "toolchain file $(cat lean-toolchain)" > "$ADHOC_OUT/toolchain.txt"
echo "cohort folder set $([ -d "${CC2LEAN_COHORT:-/none}" ] && echo yes || echo no)"
echo "given inputs set $([ -f "${CC2LEAN_COUNTEREXAMPLES:-/none}" ] && echo yes || echo no)"
echo "images folder set $([ -d "${ADHOC_IMAGES:-/none}" ] && echo yes || echo no)"
echo "image files $(find "${ADHOC_IMAGES:-/none}" -type f \( -name 'image.elf' -o -name '*.wasm' \) 2>/dev/null | wc -l)"
echo "compiled lean files $(find .lake/build -name '*.olean' 2>/dev/null | wc -l)"
echo "processors $(nproc)"
