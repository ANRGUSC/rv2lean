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
example : Calls.accepts ⟨16,16,[100,2],[]⟩ = true := by decide +kernel
example : Calls.accepts ⟨16,16,[0,4],[]⟩ = true := by decide +kernel
example : Calls.accepts ⟨16,0,[100,2],[]⟩ = false := by decide +kernel
-- An unknown branch operand cannot justify a fixed path.
example : Calls.accepts ⟨16,16,[],[]⟩ = false := by decide +kernel
-- A partial overwrite invalidates the spill even if it straddles the boundary.
def spills : Flow.Layout.Store := (Flow.Layout.initial ⟨16,16,[],[]⟩).write 8 4 (.saved 9)
example : (spills.write 7 2 (.known 0)).cell 8 = .unknown := by decide +kernel
example : (spills.write 11 1 (.known 0)).cell 8 = .unknown := by decide +kernel
example : (spills.write 12 4 (.known 0)).cell 8 = .saved 9 := by decide +kernel
LEAN
  lake env lean -DwarningAsError=true build/Calls.lean
  printf '%s\n' '{"size":16,"sp":0,"args":[100,2]}' >build/invalid.json
  rm -f build/Unsafe.lean
  if bin/rv2lean build/flow.elf build/Unsafe.lean --layout build/invalid.json \
      >build/invalid.log 2>&1 || test -e build/Unsafe.lean; then
    echo "accepted unsafe stack layout" >&2
    exit 1
  fi
  grep -q 'accepts certifiedLayout' build/invalid.log
  # Check the proof binds the helper's arithmetic.
  sed 's/Flow.assign 10 (fun v => (v.get 10) \/ 2\^1)/Flow.assign 10 (fun v => (v.get 10) \/ 2^2)/' \
    build/Calls.lean | sed '/^def input /,$d' >build/Corrupt.lean
  if lake env lean build/Corrupt.lean >build/flow-mutation.log 2>&1; then
    echo "accepted altered helper" >&2
    exit 1
  fi

  # Two early returns, both back edges and DIV/REM exceptional cases.
  clang-19 --target=riscv32-unknown-elf -march="$isa" -mabi=ilp32 -c tests/exits.S -o build/exits.o
  ld.lld-19 --no-relax -m elf32lriscv -T examples/link.ld -e walk build/exits.o -o build/exits.elf
  bin/rv2lean build/exits.elf build/Exits.lean --report build/exits.json
  grep -q 'guarded structured' build/exits.json
  { echo "import Lean"; cat build/Exits.lean; } >build/CheckExits.lean
  # Only substitute generated Lean names. The invariant and proof are shared.
  blocks=$(awk '/^def loop_/ {exit} /^def (body|block)_/ {printf "%s, ",$2}' build/Exits.lean)
  body=$(awk '/^def body_/ {print $2}' build/Exits.lean)
  machine=machine
  if [[ "$isa" == rv32imc ]]; then machine=C.machine; fi
  sed -e "s/BLOCKS, /$blocks/" -e "s/BODY/$body/g" -e "s/MACHINE/$machine/g" \
    tests/Exits.lean.in >>build/CheckExits.lean
  lake env lean -DwarningAsError=true build/CheckExits.lean

  clang-19 --target=riscv32-unknown-elf -march="$isa" -mabi=ilp32 -c tests/break.S -o build/break.o
  ld.lld-19 --no-relax -m elf32lriscv -T examples/link.ld -e visit build/break.o -o build/break.elf
  bin/rv2lean build/break.elf build/Breaks.lean --report build/break.json
  grep -q 'guarded structured' build/break.json
  cat >>build/Breaks.lean <<'LEAN'
def visit (rows count stop : Nat) :=
  let regs := fun r : Reg => if r = 11 then rows else if r = 12 then count else
                            if r = 13 then stop else 0
  (Breaks.structured ⟨regs, [], []⟩).map (fun p => p.1.get 10)
example : visit 0 5 2 = some 0 := by decide +kernel
example : visit 3 5 0 = some 45 := by decide +kernel
example : visit 3 5 2 = some 69 := by decide +kernel
example : visit 3 5 5 = some 60 := by decide +kernel
LEAN
  lake env lean -DwarningAsError=true build/Breaks.lean
done
