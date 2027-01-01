#!/bin/bash
# ladder.sh BASE|- LIMIT J... : with this tree, or with the prover of another commit
if [ "$1" != - ]; then git fetch -q --depth 1 https://github.com/ANRGUSC/rv2lean "$1"; git checkout -q FETCH_HEAD -- RV2Lean tools; rm -f RV2Lean/ContractStart.lean; git cat-file -e FETCH_HEAD:RV2Lean/ContractStart.lean 2>/dev/null && git checkout -q FETCH_HEAD -- RV2Lean/ContractStart.lean
  lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness CC2Lean > "$ADHOC_OUT/build.txt" 2>&1; echo "build $?"; fi
shift; python3 scratch/ladder.py "$@"
