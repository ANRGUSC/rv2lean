#!/bin/bash
set -euo pipefail
dir=$(realpath "$1")
cd "$(dirname "$0")/.."
mkdir -p build
export VOTE_SOURCE="$dir/protocols/two-phase-commit/src/transition.rs"
echo "2adfd53cbc04450e14007583ad3498bc2fcaaa374ef4ccb6d90d1effe1480b7a  $VOTE_SOURCE" | sha256sum --check -
rustc +1.85.0 --edition=2021 --target riscv32im-unknown-none-elf --crate-type lib \
  -C opt-level=3 -C panic=abort -C llvm-args=-inline-threshold=2000 --emit=obj \
  examples/protocol/vote.rs -o build/vote.o
ld.lld-19 -m elf32lriscv --gc-sections --build-id=none -T examples/esp32c3.ld -e vote build/vote.o -o build/vote.elf
./bin/rv2lean build/vote.elf build/Vote.lean --esp32-c3 --require-scalar
lake env lean -DwarningAsError=true -o build/Vote.olean build/Vote.lean
lake build RV2Lean.Schedule
LEAN_PATH="$PWD/build" lake env lean -DwarningAsError=true examples/protocol/RecordProof.lean
