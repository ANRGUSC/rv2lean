#!/bin/bash
# long.sh [CASE...]: loop summaries in long runs, and loops over what other loops and single stores have left. See long/README.md for the functions.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge
o=build/long
rm -rf "$o"
mkdir -p "$o"
cases=("$@")
[ $# -gt 0 ] || cases=(lighthouse_sweep loom_weave ski_lift seed_bank kettle_chime_m turnstile_tally_m lantern_parade lighthouse_sweep_wrong seed_bank_wrong kettle_chime_m_wrong mill mill_seen kettle_chime)
python3 -B tests/long/contracts.py "$o" "${cases[@]}"
for case in "${cases[@]}"; do
  f=${case%_wrong} d=$o/$case
  # mill_seen gets more time, so that a slow machine doesn't decide whether a sixth of it is enough for the proof without start values
  limit=300; [ $f != mill_seen ] || limit=600
  src=$f; case $f in mill|mill_seen|jar) src=held ;; esac
  clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -std=gnu99 -Os -ffreestanding -ffunction-sections "-D$f=cc2lean_$f" -c "tests/long/$src.c" -o "$d/a.o"
  ld.lld-19 --no-relax --gc-sections -m elf32lriscv -Ttext=0x20000 -Tdata=0x30000 -e "cc2lean_$f" "$d/a.o" -o "$d/a.elf"
  bin/rv2lean prove-contract "$d" --elf "$d/a.elf" --samples "$d/samples.bin" --out "$d/out" --limit $limit > "$d/row.json" && ok=yes || ok=no
  python3 - "$case" "$ok" "$d/row.json" <<'PY'
import json, sys
case, ok, row = sys.argv[1], sys.argv[2], json.load(open(sys.argv[3]))
route, loops = row.get('route'), (row.get('run') or {}).get('loops', 0)
print(case, row['label'], row['seconds'], 's, route', route, ', summaries', loops)
if case.endswith('_wrong'):
    assert ok == 'no' and row['label'] == 'inconclusive', f'a wrong contract: {row}'
    assert 'limit' not in row['cause'], f'refused by a limit only: {row["cause"][:80]}'
else:
    assert ok == 'yes' and row['label'] == 'unconditional', row['cause'][:400]
# each example must go the way that it is here for
want = {'lighthouse_sweep': route is None and loops >= 2, 'loom_weave': route is None and loops >= 2, 'ski_lift': route is None and loops >= 1, 'seed_bank': route == 'summaries' and loops >= 1,
        **{f: route == 'summaries' and loops >= 1 for f in ('kettle_chime_m', 'turnstile_tally_m', 'lantern_parade')}, 'kettle_chime': route is None and loops == 0,
        'mill_seen': row.get('any_data') == 'proved' and loops == 0,        # a long run must not cost the stronger label
        'mill': (route or '').startswith('unrolled, after summaries') and loops == 0, 'jar': route is None and loops == 0}
assert want.get(case, True), f'another route: {route}, {loops} summaries'
PY
  if [ $ok = yes ]; then python3 benchmarks/contracts/judge.py "$d" "$d/a.elf" "$d/out" > "$d/judge.txt" || { cat "$d/judge.txt" >&2; exit 1; }; fi
done
echo 'loop summaries in long runs, and unrolling where they do not fit'
