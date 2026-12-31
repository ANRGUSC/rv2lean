#!/bin/bash
# hosted-run helper of agent rv-d22: the dry run and the proof of ONE cohort function with the trace of the loop rule, reduced to
# general causes by scratch/causes.py (fixed phrases and numbers only: no term, no goal and no input of a cohort function is written out).
# trace.sh ID [STEPS] [SECONDS of the first pass, which only writes the modules] [SECONDS of each traced pass]
id=$1; steps=${2:-400000}; first=${3:-290}; each=${4:-280}
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge > build.txt 2>&1; r=$?
echo "build $r"; [ $r = 0 ] || exit 1
d=$(ls -d "$CC2LEAN_COHORT"/contracts/*/$id) || exit 1
o=build/trace/$id; rm -rf "$o"; mkdir -p "$o"
python3 - "$d" "$ADHOC_IMAGES/$id/image.elf" "$o" "$CC2LEAN_COHORT/samples/$id.bin" "$steps" "$first" > "$o/row.txt" 2>&1 <<'PY'
import json, pathlib, sys
sys.path[:0] = ['tools']
import contract as prover
d, elf, out, samples, steps, first = sys.argv[1:]
peak, resident = [0], prover.resident
def sampled(group):
    r = resident(group); peak[0] = max(peak[0], r); return r
prover.resident = sampled
row = prover.prove(d, elf, out, float(first), 6, steps=int(steps), samples=samples)
print(json.dumps({k: row.get(k) for k in ('id', 'label', 'seconds', 'probe', 'run')}), 'peak_mb', peak[0] // 1024)
PY
{ echo "== row"; grep -o '^{"id".*' "$o/row.txt" | head -1
  for m in Probe Meets; do
    [ -f "$o/$m$id.lean" ] || continue
    sed -E "s/^set_option maxRecDepth.*/&\nset_option trace.RV2Lean.loop true/" "$o/$m$id.lean" > "$o/T$m$id.lean"
    echo "== trace $m"
    rm -f "$PWD/$o/log.txt"
    { (cd "$o" && LEAN_PATH=$OLDPWD/.lake/build/lib/lean:. RV2LEAN_LOG="$OLDPWD/$o/log.txt" LEAN_NUM_THREADS=2 timeout $each lean -M 5500 T$m$id.lean 2>&1); cat "$o/log.txt" 2>/dev/null; } | python3 scratch/causes.py
  done; } > "$ADHOC_OUT/$id.txt" 2>&1
echo "$id done"
