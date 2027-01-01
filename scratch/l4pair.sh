#!/bin/bash
# l4pair.sh BASE CASE...: clean functions with this tree, then with the prover of BASE, on one machine
b=$1; shift; echo "head" >> "$ADHOC_OUT/late3.txt"; python3 scratch/late3.py 300 "$@"; echo "base" >> "$ADHOC_OUT/late3.txt"; bash scratch/late3.sh $b "$@"; exit 0
