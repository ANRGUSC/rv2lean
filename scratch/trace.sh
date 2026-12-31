#!/bin/bash
# Which goals start with classes: only counts are printed. Not for merging.
for i in "$@"; do
  e=$(find "$ADHOC_IMAGES" -path "*$i*" -name '*.elf' | head -1); d=build/scratch/$i; mkdir -p $d
  bin/rv2lean prove-contract "$CC2LEAN_COHORT"/contracts/dev/$i --elf "$e" --out $d --limit 290 > $d/log 2>&1
  echo "$i label $(grep -o '"label": "[a-z]*"' $d/log | head -1)"
  python3 - $d/Meets$i.lean <<'P'
import sys
t = open(sys.argv[1]).read()
t = t.replace('set_option linter.all false', '''set_option linter.all false
set_option trace.RV2Lean.contract true
open Lean Elab Tactic RV2Lean.Contract.Auto in
elab_rules : tactic
  | `(tactic| contract_end) => do
    let gs ← getUnsolvedGoals
    for g in gs do
      let (b, n) ← onlyBytes g
      IO.println s!"END bytes {b} first {b && decide (2 ^ n > tableLimit)}"
    throwUnsupportedSyntax''', 1)
open(sys.argv[1] + '.tr.lean', 'w').write(t)
P
  LEAN_PATH=.lake/build/lib/lean:$d lean $d/Meets$i.lean.tr.lean > $d/tr.log 2>&1; echo "$i trace exit $?"
  echo "$i goals $(grep -c '^END' $d/tr.log) bytes $(grep -c '^END bytes true' $d/tr.log) first $(grep -c 'first true' $d/tr.log) closed by classes $(grep -c 'a leaf closed by' $d/tr.log)"
done
true
