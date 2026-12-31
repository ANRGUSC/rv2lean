#!/bin/bash
# which functions meet the sign "rounds could help" in the first dry run (ids and fixed words only)
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge > build.txt 2>&1; r=$?
echo "build $r"; [ $r = 0 ] || exit 1
for i in $(seq -w 1 50); do
  python3 - "$CC2LEAN_COHORT" "$ADHOC_IMAGES" D$i <<'PY'
import pathlib, sys, time, os, json
sys.path[:0] = ['tools']
import contract as p
c, im, i = sys.argv[1:]
d = next(pathlib.Path(c).glob(f'contracts/*/{i}')); o = pathlib.Path('build/asks')/i; o.mkdir(parents=True, exist_ok=True); o = o.resolve()
k = json.loads((d/'contract.json').read_text()); text = (d/'Contract.lean').read_text(); image = p.Image(f'{im}/{i}/image.elf')
p.compile_contract(d, o)
env = dict(os.environ, LEAN_PATH=f'{p.ROOT}/.lake/build/lib/lean:{o}', LEAN_NUM_THREADS='2')
f = o/'P.lean'; f.write_text(p.module(image, k, text, f'Contract{i}', [(g, True, True) for g in image.data], 4096, True, 400000, image.symbols.get(f'cc2lean_{i}'), way='ask'))
t = time.time(); r, log = p.lean([f], o, env, o/'p.log', 45, 6)
print(i, round(time.time()-t, 1), 'asks' if 'error: rounds:' in log else 'ends' if p.stats(log) else 'limit' if isinstance(r, str) else 'error', flush=True)
PY
done > "$ADHOC_OUT/asks.txt" 2>&1
grep -c asks "$ADHOC_OUT/asks.txt"
