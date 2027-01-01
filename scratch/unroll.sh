#!/bin/bash
# unroll.sh CASE...: this tree's prover with the trigger off, and the unit tests of the end rules
lake env lean tests/Ends.lean > "$ADHOC_OUT/ends.txt" 2>&1; echo "ends $?"
sed -i 's#^LONG = 1 / 4#LONG = 2#' tools/contract.py; grep -n "^LONG" tools/contract.py; python3 scratch/late3.py 300 "$@"; exit 0
