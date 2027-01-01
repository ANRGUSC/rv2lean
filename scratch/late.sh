#!/bin/bash
# late.sh BASE|- CASE...
if [ "$1" != - ]; then git fetch -q --depth 1 https://github.com/ANRGUSC/rv2lean "$1"; git checkout -q FETCH_HEAD -- RV2Lean tools; git cat-file -e FETCH_HEAD:RV2Lean/ContractStart.lean 2>/dev/null || rm -f RV2Lean/ContractStart.lean
  lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness CC2Lean > "$ADHOC_OUT/build.txt" 2>&1; echo "build $?"; fi
shift; python3 scratch/late.py scratch/late2 300 "$@"
