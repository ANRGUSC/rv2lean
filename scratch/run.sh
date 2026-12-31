#!/bin/bash
# Refusal tests of the reviewer of pull request 53. Not for merging.
o=${ADHOC_OUT:-build/scratch}; mkdir -p "$o" build/scratch
lake env lean scratch/Goals.lean > "$o/goals.txt" 2>&1; echo "goals exit $?"
for p in carry:carry ok-carry:carry oneoff:oneoff ok-oneoff:oneoff order:order; do
  v=${p%:*}; n=${p#*:}
  bin/rv2lean prove-contract scratch/$v --elf scratch/$n.elf --out build/scratch/$v --limit 200 > "$o/$v.txt" 2>&1
  echo "$v label $(grep -o '"label": "[a-z]*"' "$o/$v.txt" | head -1)"
  if grep -q '"unconditional"' "$o/$v.txt"; then python3 benchmarks/contracts/judge.py scratch/$v scratch/$n.elf build/scratch/$v 2>&1 | cut -c1-60; fi
done
true
