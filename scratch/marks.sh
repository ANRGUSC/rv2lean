#!/bin/bash
# DEBUG: marks.sh ID... : the tool's own command on cohort images; only fixed words, seconds and counts of the notes are kept.
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge > build.txt 2>&1; r=$?
echo "build $r"; [ $r = 0 ] || exit 1
export RV2LEAN_NOTES=1
for id in "$@"; do
  d=$(ls -d "$CC2LEAN_COHORT"/contracts/*/$id) || exit 1
  o=$PWD/build/marks/$id; rm -rf "$o"; mkdir -p "$o"
  bin/rv2lean prove-contract "$d" --elf "$ADHOC_IMAGES/$id/image.elf" --out "$o" --limit ${LIM:-300} --memory 6 > "$o/row.txt" 2>&1
  python3 - "$id" "$o" >> "$ADHOC_OUT/$id.txt" <<'PY'
import json, re, sys
i, o = sys.argv[1:]
row = json.load(open(f'{o}/{i}.json'))
print('label', row['label'], 'seconds', row['seconds'], 'cause', re.match(r'[a-z ]*:? ?(time limit|memory limit|leaf at end of path \d+|)', row['cause'])[0])
for k in ('probe', 'run'):
    if row.get(k): print(k, {a: b for a, b in row[k].items() if a not in ('loaded', 'written')})
keep = re.compile(r'(shared: a goal took \d+ ms|shared: \d+ goals left|not excluded, \d+ conditionals left|leaf: [a-z ]+|rounds: \d+ names|rounds: \d+ replaced, \d+ words named|rounds: not proved|rounds: a match|excluded|not excluded|end of a path|refute)')
t0 = None
for l in open(f'{o}/{i}.rounds.log', errors='ignore'):
    m = re.match(r'note (\d+) (.*)', l)
    if not m: continue
    t = int(m[1]); t0 = t0 or t
    k = keep.search(m[2])
    p = re.search(r'paths (\d+)', m[2])
    if k and k[0] != 'rounds: a match': print(f'{(t - t0) / 1000:.1f}', k[0], f'path {p[1]}' if p else '')
print('open leaf' if 'leaf at end of path' in open(f'{o}/{i}.rounds.log', errors='ignore').read() else '')
PY
  echo "$id done"
done
