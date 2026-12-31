#!/bin/bash
# DEBUG: times of the phases of a run (fixed words and numbers only). marks.sh ID...
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge > build.txt 2>&1; r=$?
echo "build $r"; [ $r = 0 ] || exit 1
for id in "$@"; do
d=$(ls -d "$CC2LEAN_COHORT"/contracts/*/$id) || exit 1
o=$PWD/build/marks/$id; rm -rf "$o"; mkdir -p "$o"
python3 - "$d" "$ADHOC_IMAGES/$id/image.elf" "$o" "$CC2LEAN_COHORT/samples/$id.bin" > "$o/row.txt" 2>&1 <<'PY'
import sys
sys.path[:0] = ['tools']
import contract as prover
d, elf, out, samples = sys.argv[1:]
prover.prove(d, elf, out, 60.0, 6, steps=400000, samples=samples)
PY
(cd "$o" && LEAN_PATH=$OLDPWD/.lake/build/lib/lean:. RVL_MARK="$o/marks" LEAN_NUM_THREADS=2 timeout ${LIM:-900} lean -M 12000 Meets$id.lean > "$o/lean.txt" 2>&1; echo "RVEND $? $(python3 -c 'import time;print(int(time.monotonic()*1000))')" >> "$o/marks")
grep -E '^(RVMARK [0-9]+ [A-Za-z0-9 ]+|RVEND [0-9]+ [0-9]+)$' "$o/marks" | awk '{if(!t)t=$2; k=($1=="RVEND")?$3:$2; $1="";print (k-t)/1000 $0}' > "$ADHOC_OUT/$id.txt"
grep -o 'contract-run {[^{}]*}' "$o/lean.txt" >> "$ADHOC_OUT/$id.txt"
echo "$id done"
done
