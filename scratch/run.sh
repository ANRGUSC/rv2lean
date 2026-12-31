#!/bin/bash
# Reviewer's attacks on pull request 59. Own functions; for D25 only labels, numbers and axioms.
set -u
o=build/att; python3 scratch/att.py $o
CC=$(command -v clang-19 || command -v clang); LD=$(command -v ld.lld-19 || command -v ld.lld)
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge > $o/build.txt 2>&1 || tail -20 $o/build.txt
out=$ADHOC_OUT/results.txt; : > $out
cp tools/contract.py $o/contract.orig
sed -i 's/^set_option linter.all false/set_option linter.all false\nset_option trace.RV2Lean.contract true/' tools/contract.py
only=" ${*:-} "
while read c f flags; do
  [ "$only" = "  " ] || [[ "$only" == *" $c "* ]] || continue
  d=$o/$c
  $CC --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -fdata-sections -ffunction-sections -I $d $flags -c scratch/att.c -o $d/a.o &&
  $LD --no-relax --gc-sections -m elf32lriscv -Ttext=0x20000 -e cc2lean_$f $([ "$c" = no_next ] && echo --undefined=cc2lean_moss2) $d/a.o -o $d/a.elf || { echo "$c no image" >> $out; continue; }
  bin/rv2lean prove-contract $d --elf $d/a.elf --out $d/out --limit 150 > $d/r.json 2> $d/err.txt
  j=-; l=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["label"])' $d/r.json)
  case $l in unconditional|conditional) j=$(python3 benchmarks/contracts/judge.py $d $d/a.elf $d/out 2>&1 | cut -c1-200);; esac
  python3 - $c "$j" $d $f >> $out <<'P'
import json, sys, re, pathlib
c, j, d, f = sys.argv[1:]
r = json.load(open(d + '/r.json')); p, q = r.get('probe') or {}, r.get('run') or {}
print('==', c, r['label'], r['seconds'], 's tables', p.get('tables'), q.get('tables'), 'axioms', r.get('axioms'), 'judge:', j)
print('   cause:', r['cause'][:260])
log = pathlib.Path(d, 'out', f + '.log')
if log.exists():
    t = log.read_text()
    for l in [l for l in t.split('\n') if re.search(r'tt: false for|block rule, node|block rule not used|closed by', l)][:10]: print('   ', l[:200])
P
done < $o/cases
cp $o/contract.orig tools/contract.py
if [ "$only" = "  " ]; then
  # a module with an axiom that an own function's proof uses must be refused
  d=$o/ok_moss; cp -r $d $o/forged
  python3 - $o/forged <<'P'
import sys, re, pathlib
m = pathlib.Path(sys.argv[1], 'out', 'Meetsmoss.lean'); t = m.read_text()
t = t.replace('set_option maxHeartbeats 0 in\ntheorem run', 'axiom cheat (T i : Nat) : V.tab T 2 i = 0\nset_option maxHeartbeats 0 in\ntheorem run', 1)
t = re.sub(r'(theorem meets : .*? := by\n)', r'\1  have := cheat 1 0\n  exact absurd this (by decide)\n  done\n/-\n', t, 1, re.S)
t = t.replace('/-- The premises', '-/\n/-- The premises', 1)
m.write_text(t)
P
  (cd $o/forged/out && LEAN_PATH=$OLDPWD/.lake/build/lib/lean:. lean -o Meetsmoss.olean Meetsmoss.lean > forged.txt 2>&1); echo "forged module compiles: $?" >> $out
  python3 benchmarks/contracts/judge.py $o/forged $o/forged/a.elf $o/forged/out 2>&1 | cut -c1-200 >> $out
  # D25 itself: label, axioms, judge
  img=$(find $ADHOC_IMAGES -path '*D25*' -name '*.elf' | head -1); con=$CC2LEAN_COHORT/contracts/dev/D25
  bin/rv2lean prove-contract $con --elf $img --out $o/D25 > $o/D25.json
  python3 -c 'import json,sys; r=json.load(open(sys.argv[1])); print("D25", r["label"], r["seconds"], "s axioms", r.get("axioms"), "module", r.get("module_sha256"))' $o/D25.json >> $out
  python3 benchmarks/contracts/judge.py $con $img $o/D25 2>&1 | cut -c1-200 >> $out
fi
cat $out
