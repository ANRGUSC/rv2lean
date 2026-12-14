#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
for isa in rv32im rv32imc; do
  for cc in clang gcc; do
    out="$PWD/build/$cc$isa"
    mkdir -p "$out"
    compiler=(clang-19 --target=riscv32-unknown-elf)
    linker=()
    if [[ $cc == gcc ]]; then
      compiler=(riscv64-unknown-elf-gcc)
      linker=(--no-relax)
    fi
    "${compiler[@]}" -march="$isa" -mabi=ilp32 -ffreestanding -O2 -c tests/pipeline.c -o "$out/pipe.o"
    ld.lld-19 -m elf32lriscv -T examples/link.ld -e pipeline "${linker[@]}" "$out/pipe.o" -o "$out/pipe.elf"
    bin/rv2lean "$out/pipe.elf" "$out/Pipeline.lean" --require-summary --report "$out/info.json"
    # The first callee is used twice, with different return addresses.
    test "$(grep -c 'from leaf_segment invoke' "$out/Pipeline.lean")" -eq 2
    test "$(grep -c 'from leaf2_segment invoke' "$out/Pipeline.lean")" -eq 1
    lake env lean -DwarningAsError=true -R "$out" -o "$out/Pipeline.olean" "$out/Pipeline.lean"
    LEAN_PATH="$out" lake env lean -DwarningAsError=true tests/Composition.lean
    ld.lld-19 -m elf32lriscv -T examples/link.ld -e shared "${linker[@]}" "$out/pipe.o" -o "$out/shared.elf"
    python3 tests/spills.py "$out"
    lake env lean -DwarningAsError=true -R "$out" -o "$out/Shared.olean" "$out/Shared.lean"
    LEAN_PATH="$out" lake env lean -DwarningAsError=true tests/SharedProof.lean
  done
done
# Substituting the first leaf for the other callee must invalidate the proof.
sed 's/from leaf2_segment invoke/from leaf_segment invoke/' "$out/Pipeline.lean" > "$out/Substituted.lean"
if lake env lean "$out/Substituted.lean" >"$out/substitution.log" 2>&1; then
  echo 'Incorrect callee substitution was accepted' >&2
  exit 1
fi
grep -q 'error:' "$out/substitution.log"
