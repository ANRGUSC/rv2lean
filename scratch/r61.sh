#!/bin/bash
# reviewer's scratch: r61.sh REFS CASES : each case with the prover of each ref (comma lists), on one machine; label, seconds, cause
b=$(mktemp -d); for t in clang:clang-19 ld.lld:ld.lld-19; do p=$(command -v ${t%:*}-18 || command -v ${t%:*}); ln -s "$p" $b/${t#*:}; done
export PATH=$b:$PATH; o=build/r61; python3 scratch/gen61.py $o
for f in $o/*.c; do n=$(basename $f .c); clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -c $f -o $o/$n.o
  e=$(grep -o 'cc2lean_[a-z]*' $f | head -1); ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e $e $o/$n.o -o $o/$n.elf || echo "link $n failed"; done
for ref in ${1//,/ }; do
  if [ $ref != head ]; then
    git fetch -q --depth 1 https://github.com/ANRGUSC/rv2lean $ref && git checkout -q FETCH_HEAD -- RV2Lean tools
    for f in RV2Lean/Contract*.lean; do git cat-file -e FETCH_HEAD:$f 2>/dev/null || mv $f $f.off; done
  fi
  lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge > "$ADHOC_OUT/build-$ref.txt" 2>&1 || echo "build failed"
  for c in ${2//,/ }; do
    bin/rv2lean prove-contract $o/$c --elf $o/${c%-*}.elf --out $o/$c/out-$ref --limit 300 > $o/$c.json 2> $o/$c.err
    python3 - $o/$c.json "$ref" $c <<'P' | tee -a "$ADHOC_OUT/rows.txt"
import json, sys
try:
    j = json.load(open(sys.argv[1])); print("row", sys.argv[2][:7], sys.argv[3], j["label"], j["seconds"], "tables", (j.get("run") or {}).get("tables"), "cause", (j.get("cause") or "")[:110])
except Exception as e: print("row", sys.argv[2][:7], sys.argv[3], "failed", e)
P
    if grep -q '"unconditional"' $o/$c.json; then python3 benchmarks/contracts/judge.py $o/$c $o/${c%-*}.elf $o/$c/out-$ref > $o/j.txt 2>&1 && echo "judge accepted" || echo "judge refused"; fi | tee -a "$ADHOC_OUT/rows.txt"
  done
done
