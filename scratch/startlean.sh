#!/bin/bash
lake build RV2Lean.ContractStart RV2Lean.ContractWitness > "$ADHOC_OUT/b.txt" 2>&1; echo "build $?"; lake env lean -DwarningAsError=true tests/Start.lean > "$ADHOC_OUT/t.txt" 2>&1; echo "test $?"
