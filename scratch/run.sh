#!/bin/bash
# Reviewer's own loops for pull request 54. Not for merging.
o=$(mktemp -d); python3 scratch/gen.py "$o"
C=$(command -v clang-19 || command -v clang); L=$(command -v ld.lld-19 || command -v ld.lld)
$C --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -c scratch/loops.c -o $o/a.o || exit 1
for x in smear:smear stopz:stopz brink:spill spill:spill once:once endless:endless gapped:gapped keeps:spill slide:slide ends:endless pairs:pairs; do
  c=${x%%:*}; f=${x##*:}
  $L --no-relax -m elf32lriscv -Ttext=0x20000 -e cc2lean_$f $o/a.o -o $o/$f.elf || exit 1
  bin/rv2lean prove-contract $o/$c --elf $o/$f.elf --out $o/$c/out --limit 120 --memory 5.5 --steps 3000 > $ADHOC_OUT/$c.json 2> $o/$c.err
  e=$?; j=none
  if [ $e = 0 ]; then j=$(python3 benchmarks/contracts/judge.py $o/$c $o/$f.elf $o/$c/out | cut -c1-60); fi
  echo "case $c exit $e judge $j" | tee -a $ADHOC_OUT/summary.txt
done
exit 0
