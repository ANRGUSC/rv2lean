#!/bin/bash
# hosted-run --no-build: compile the prover and return the messages
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge > "$ADHOC_OUT/build.txt" 2>&1; r=$?
grep -v "^trace\|^✔\|^⚠\|^ℹ" "$ADHOC_OUT/build.txt" | grep -c "error" | sed 's/^/errors /'
echo "build $r"
