#!/bin/bash
# Independent checkout only. No ANRG source is redistributed here.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
src=$(realpath "$1/protocols/g-counter/src/transition.rs")
echo "fbfdce68edd2207b13417e14166abe1c3f6627030303ba807d70635e93479740  $src" | sha256sum --check -
cat >build/gcounter.rs <<'RS'
#![no_std]
include!(env!("GCOUNTER_SOURCE"));
#[no_mangle]
pub extern "C" fn merge(x: u32, y: u32) -> u32 { merge_word(x,y) }
RS
GCOUNTER_SOURCE="$src" rustc +1.85.0 --edition=2021 --target riscv32im-unknown-none-elf --crate-type lib -C opt-level=s -C panic=abort --emit=obj build/gcounter.rs -o build/gcounter.o
ld.lld-19 -m elf32lriscv --build-id=none --gc-sections -T examples/link.ld -e merge build/gcounter.o -o build/gcounter.elf
python3 tools/lift.py build/gcounter.elf build/Merge.lean --require-scalar
PYTHONPATH=tools python3 - <<'PY'
from lift import extract
from pathlib import Path
def image(path):
    base, entry, _, code = extract(Path(path).read_bytes())
    return base, entry, code
actual = image("build/gcounter.elf")
assert actual == image("artifacts/rust_bigger.elf")
print("Same entry and instruction image as RustBigger:", actual[2].hex())
PY

# Check identity once more inside the kernel and transport the all-input theorem.
lake build Examples
{
  echo 'import Examples'
  cat build/Merge.lean
  cat <<'LEAN'

theorem same_image : Merge.image = RustBigger.image := rfl

theorem merge_word_correct (x y : Spec.U32) (z : Nat) (s : State) :
    Correct Merge.image (enter Merge.image.entry x y z s) (Spec.bigger x y) := by
  rw [same_image]
  exact (Application.both_bigger x y z s).2

#print axioms merge_word_correct
LEAN
} >build/MergeProof.lean
lake env lean -DwarningAsError=true build/MergeProof.lean
