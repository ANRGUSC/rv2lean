#!/bin/bash
# Reviewer's own loops for pull request 57. Not for merging. Arguments: case:function ...
o=$(mktemp -d); python3 scratch/gen.py "$o"
C=$(command -v clang-19 || command -v clang); L=$(command -v ld.lld-19 || command -v ld.lld)
$C --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -fno-builtin -c scratch/own.c -o $o/a.o || exit 1
for x in "$@"; do
  c=${x%%:*}; f=${x##*:}
  $L --no-relax -m elf32lriscv -Ttext=0x20000 -e cc2lean_$f $o/a.o -o $o/$f.elf || exit 1
  bin/rv2lean prove-contract $o/$c --elf $o/$f.elf --out $o/$c/out --samples $o/$c/s.bin --limit 280 --memory 5.5 --steps 6000 > $ADHOC_OUT/$c.json 2> $o/$c.err
  e=$?; j=none
  if [ -f $o/$c/out/Meets$f.olean ]; then j=$(python3 benchmarks/contracts/judge.py $o/$c $o/$f.elf $o/$c/out | cut -c1-200); fi
  echo "case $c exit $e judge $j $(python3 -c 'import json,sys; r=json.load(open(sys.argv[1])); s=r.get("run") or r.get("probe") or {}; print(r["label"], r["seconds"], "loops", s.get("loops"), "paths", s.get("paths"), "cause", r["cause"][:160])' $ADHOC_OUT/$c.json)" | tee -a $ADHOC_OUT/summary.txt
done
exit 0
