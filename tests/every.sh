#!/bin/bash
# --every-caller emits and requires the stricter return theorem.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
clang-19 --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32 -c tests/every.S -o build/every.o
ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e null_jump build/every.o -o build/every.elf
lift() { bin/rv2lean build/every.elf "build/$2.lean" --symbol "$1" --adaptive --witnessed "${@:3}"; }

# `mv ra, a1; ret` has an ordinary certificate with a1 = 0. The flag refuses it.
lift null_link NullLink
rm -f build/NullLinkEvery.lean build/NullJump.lean
if lift null_link NullLinkEvery --every-caller 2>build/every.log; then exit 1; fi
grep -q "does not end in a jump to its caller's address" build/every.log
if lift null_jump NullJump --every-caller 2>/dev/null; then exit 1; fi
[ ! -e build/NullLinkEvery.lean ] && [ ! -e build/NullJump.lean ]

lift twice Twice --every-caller --report build/twice.json
lift twice Twice --every-caller --check
bin/rv2lean build/every.elf build/TwiceSparse.lean --symbol twice --auto --require-summary --sparse --witnessed --every-caller
grep -q "theorem every_caller_loaded" build/TwiceSparse.lean
lift either Either --every-caller --report build/either.json
lift around Around --every-caller --report build/around.json
ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e around build/every.o -o build/joined.elf
bin/rv2lean build/joined.elf build/AroundOne.lean --symbol around --adaptive --witnessed --every-caller \
  --report build/joined.json --wide build/AroundWide.lean
bin/rv2lean artifacts/imc/c_square_n.elf build/SquareEvery.lean --every-caller --report build/square.json
python3 - <<'PY'
import json
kind = {n:json.load(open(f"build/{n}.json"))["every_caller"] for n in ("twice","either","around","square")}
assert json.load(open("build/joined.json"))["joined"]["every_caller"] == "checked"
assert kind == dict(twice="leaf",either="checked",around="checked",square="leaf"), kind
PY

# The premise is needed. A pointer to the saved ra makes the reload return 0.
{ cat build/Around.lean; cat <<'LEAN'
def onSlot : Flow.Values := ⟨fun r => if r = 2 then 64 else if r = 10 then 60 else 0, List.replicate 64 0, []⟩
example : Around.entryConditions onSlot.regs onSlot.ram.length := ⟨rfl, by decide +kernel⟩
example : ¬ Around.callerConditions onSlot := by unfold Around.callerConditions; decide +kernel
#print axioms Around.returns_to_every_caller
#print axioms Around.every_caller_inhabited
LEAN
} > build/AroundUse.lean
lake env lean -DwarningAsError=true build/AroundUse.lean
