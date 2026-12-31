#!/bin/bash
# reviewer's scratch: rule61.sh CASES : the rule alone, without the older rules after it, on my own wrong contracts; and the axioms of a correct one
b=$(mktemp -d); for t in clang:clang-19 ld.lld:ld.lld-19; do p=$(command -v ${t%:*}-18 || command -v ${t%:*}); ln -s "$p" $b/${t#*:}; done
export PATH=$b:$PATH; o=build/r61; python3 scratch/gen61.py $o
for n in beacon; do clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -c $o/$n.c -o $o/$n.o; ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e cc2lean_$n $o/$n.o -o $o/$n.elf; done
for c in ${1//,/ }; do
  d=$o/$c/out; bin/rv2lean prove-contract $o/$c --elf $o/beacon.elf --out $d --limit 100 > $o/$c.json
  sed 's/first | (intros; contract_truth) | contract_leaf \[.*\]/(intros; contract_truth)/; s/^set_option linter.all false/set_option linter.all false\nset_option trace.RV2Lean.contract true/' $d/Meetsbeacon.lean > $d/Rule.lean
  grep -c contract_leaf $d/Rule.lean
  LEAN_PATH="$PWD/.lake/build/lib/lean:$d" timeout 280 lean $d/Rule.lean > $d/rule.log 2>&1; echo "row $c rule exit $?" | tee -a "$ADHOC_OUT/rows.txt"
  grep -E "cut: |bounds: false|bounds: numbers|contract_truth: open|tt: false for|closed by|depends on axioms|error" $d/rule.log | cut -c1-200 | sort | uniq -c | tail -25 | tee -a "$ADHOC_OUT/rows.txt"
done
