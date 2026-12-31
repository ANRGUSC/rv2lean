#!/bin/bash
# scratch: the tests of the class, and the build log
b=$(mktemp -d); for t in clang:clang-19 ld.lld:ld.lld-19; do p=$(command -v ${t%:*}-18 || command -v ${t%:*}); ln -s "$p" $b/${t#*:}; done; export PATH=$b:$PATH
mkdir -p build; lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge > "$ADHOC_OUT/build.txt" 2>&1; echo "build $?"
for t in start contract; do bash -x tests/$t.sh > build/$t.txt 2>&1; echo "$t $?"; tail -c 6000 build/$t.txt > "$ADHOC_OUT/$t.txt"; done
lake env lean -DwarningAsError=true tests/Start.lean > "$ADHOC_OUT/Start.txt" 2>&1; echo "Start $?"
python3 tests/test_contract_row.py > "$ADHOC_OUT/row.txt" 2>&1; echo "row $?"
lake env lean scratch/ax2.lean > "$ADHOC_OUT/ax2.txt" 2>&1; echo "ax2 $?"
