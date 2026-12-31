#!/bin/bash
# DEBUG: kernel.sh ID : seconds of each kernel check in a run (numbers and fixed words only); the module as the tool wrote it
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge > build.txt 2>&1; r=$?
echo "build $r"; [ $r = 0 ] || exit 1
id=$1; d=$(ls -d "$CC2LEAN_COHORT"/contracts/*/$id); o=$PWD/build/k; mkdir -p $o
bin/rv2lean prove-contract "$d" --elf "$ADHOC_IMAGES/$id/image.elf" --out "$o" --limit 300 --memory 6 > /dev/null 2>&1
L=$(lake env which lean); cd $o; export LEAN_PATH=$OLDPWD/.lake/build/lib/lean:$o
tail -c 300 $id.log | tr -cd "a-zA-Z .:\n" | tail -2; for a in false true; do
  s=$(date +%s.%N); RV2LEAN_NOTES=$([ $a = false ] && echo 4 || echo 1) /usr/bin/env timeout 900 $L -j2 -DElab.async=$a $([ $a = true ] && echo "-o x.olean") Meets$id.lean > log.$a 2>&1; e=$(date +%s.%N)
  python3 - $a $s $e >> "$ADHOC_OUT/kernel.txt" <<'PY'
import re, sys, collections
a, s, e = sys.argv[1], float(sys.argv[2]), float(sys.argv[3])
t = open(f'log.{a}', errors='ignore').read()
print('async', a, 'whole', round(e - s, 1), 'errors', len(re.findall('error:', t)))
ts = [int(x) for x in re.findall(r'^note (\d+)', t, re.M)]
if ts: print('notes over', (ts[-1] - ts[0]) / 1000)
m = re.search(r'"ms":(\d+)', t); print('run ms', m and m[1])
c = collections.defaultdict(list)
for ms, k in re.findall(r'kernel: (\d+) ms, (\w+)', t): c[k].append(int(ms))
for k, v in c.items(): print(k, 'count', len(v), 'sum s', sum(v) / 1000, 'largest', sorted(v)[-8:])
PY
done
echo done
