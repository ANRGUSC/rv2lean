#!/bin/bash
# pair.sh BASE CASE... : own controls with this tree, then with the prover of BASE, then this tree again, on one machine
b=$1; shift; echo "head" >> "$ADHOC_OUT/ladder.txt"; python3 scratch/ladder.py 300 "$@"; H=$(git rev-parse HEAD)
echo "base" >> "$ADHOC_OUT/ladder.txt"; bash scratch/ladder.sh $b 300 "$@"; git checkout -q $H -- RV2Lean tools; lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness CC2Lean > /dev/null 2>&1
echo "head" >> "$ADHOC_OUT/ladder.txt"; python3 scratch/ladder.py 300 "$@"
