#!/bin/bash
# build the prover, and run the named cases of tests/loops.sh
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge > "$ADHOC_OUT/build.txt" 2>&1; r=$?
echo "build $r"; [ $r = 0 ] || exit 1
mkdir -p build/shim; for p in clang ld.lld; do command -v $p-19 > /dev/null || ln -sf "$(command -v $p-18 || command -v $p)" build/shim/$p-19; done; export PATH=$PWD/build/shim:$PATH
for c in "$@"; do tests/loops.sh $c > "$ADHOC_OUT/$c.txt" 2>&1; echo "$c exit $?"; head -c 6000 build/loops/$c.json >> "$ADHOC_OUT/$c.txt"; for f in build/loops/$c/out/*.log; do echo "-- $f"; head -c 14000 "$f"; done >> "$ADHOC_OUT/$c.txt"; done
