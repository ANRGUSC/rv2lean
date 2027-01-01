#!/bin/bash
# review attacks: run.sh [base]
rm -rf build/r62; mkdir -p build
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge > "$ADHOC_OUT/build.txt" 2>&1; echo "build $?"
python3 scratch/r62/drive.py build/r62 $1 > "$ADHOC_OUT/drive.txt" 2>&1; echo "drive $?"
grep -c WRONG "$ADHOC_OUT/drive.txt"; true
