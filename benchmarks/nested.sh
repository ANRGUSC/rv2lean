#!/bin/bash
# Run after benchmarks/run.py produced fresh compiler-specific modules.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build RV2Lean.Rules Spec
for cc in clang gcc rustc; do
  f=build/probes/Probe${cc}_nested
  lake env lean -DwarningAsError=true -R build/probes -o "$f.olean" "$f.lean"
done
LEAN_PATH="$PWD/build/probes${LEAN_PATH:+:$LEAN_PATH}" lake env lean -DwarningAsError=true benchmarks/Nested.lean
