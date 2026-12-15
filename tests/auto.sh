#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
clang-19 --target=riscv32-unknown-elf -march=rv32im -mabi=ilp32 -c tests/auto.S -o build/auto.o
ld.lld-19 --no-relax -m elf32lriscv -T examples/link.ld -e bump build/auto.o -o build/auto.elf
run=(bin/rv2lean build/auto.elf build/Auto.lean --symbol bump)
if "${run[@]}" >build/closed.log 2>&1; then exit 1; fi
grep -q 'invalid target' build/closed.log
"${run[@]}" --auto --report build/auto.json --require-summary
"${run[@]}" --auto --require-summary --check
python3 - <<'PY'
import json
r=json.load(open("build/auto.json"))
assert len(r["direct"])==2 and r["certificate"]=="total inputs + whole state"
PY
# Another layout, a corrupted return link and a store changing the masked return target.
cat >>build/Auto.lean <<'LEAN'
open Auto
def regs (p link : Nat) (r : Reg) := if r = 1 then link else if r = 2 then 48 else if r = 10 then p else 0
example : entryConditions (regs 4 0) 48 := by
  refine ⟨rfl,?_⟩
  decide +kernel
example : ¬entryConditions (regs 4 12) 48 := by
  intro h
  have bad : (Flow.sketch (regs 4 12)).get 1 ≠ 0 := by decide +kernel
  exact bad h.1
example : ¬entryConditions (regs 44 0) 48 := by
  intro h
  have bad : accepts (Flow.Layout.inputs (regs 44 0) 48) = false := by decide +kernel
  exact Bool.false_ne_true (bad.symm.trans h.2)
#print axioms Auto.domain_inhabited
#print axioms Auto.transform_correct
LEAN
lake env lean -DwarningAsError=true build/Auto.lean
bin/rv2lean build/auto.elf build/Unknown.lean --auto --symbol uncertain --report build/unknown.json
grep -q 'guarded structured' build/unknown.json
if bin/rv2lean build/auto.elf build/Remote.lean --auto --symbol remote >build/distant.log 2>&1; then exit 1; fi
grep -q 'direct call span exceeds' build/distant.log
