#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
for isa in rv32im rv32imc; do
  clang-19 --target=riscv32-unknown-elf -march="$isa" -mabi=ilp32 -c tests/flow.S -o build/flow.o
  ld.lld-19 --no-relax -m elf32lriscv -T examples/link.ld -e apply_twice build/flow.o -o build/flow.elf
  bin/rv2lean build/flow.elf build/Calls.lean --report build/flow.json
  grep -q 'guarded structured' build/flow.json
  cat >>build/Calls.lean <<'LEAN'
def input (sp link : Nat) : Flow.Values :=
  ⟨fun r => if r = 1 then link else if r = 2 then sp else if r = 10 then 100
    else if r = 11 then 2 else 137, List.replicate 16 0, []⟩
example : (Calls.structured (input 16 0)).map (fun p => p.1.get 10) = some 6 := by decide +kernel
example : (Calls.structured (input 0 0)).isNone := by decide +kernel
example : (Calls.structured (input 16 8)).isNone := by decide +kernel
LEAN
  lake env lean -DwarningAsError=true build/Calls.lean
  # Check the proof binds the helper's arithmetic.
  sed 's/Flow.assign 10 (fun v => (v.get 10) \/ 2\^1)/Flow.assign 10 (fun v => (v.get 10) \/ 2^2)/' \
    build/Calls.lean | sed '/^def input /,$d' >build/Corrupt.lean
  if lake env lean build/Corrupt.lean >build/flow-mutation.log 2>&1; then
    echo "accepted altered helper" >&2
    exit 1
  fi
done
