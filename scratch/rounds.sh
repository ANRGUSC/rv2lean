#!/bin/bash
# hosted-run: the named cases of tests/rounds.sh (own examples), label and seconds of each, and the end of each log
mkdir -p build/shim; for p in clang ld.lld; do command -v $p-19 > /dev/null || ln -sf "$(command -v $p-18 || command -v $p)" build/shim/$p-19; done; export PATH=$PWD/build/shim:$PATH
export RV2LEAN_NOTES=${NOTES-1}
for c in "$@"; do
  LIMIT=${LIMIT:-200} timeout 700 tests/rounds.sh $c > "$ADHOC_OUT/$c.txt" 2>&1; x=$?
  python3 - $c $x build/rounds/$c.json <<'PY'
import json, sys
c, x, f = sys.argv[1:]
try: r = json.load(open(f))
except Exception: r = {}
q = r.get('run') or {}
print(c, 'exit', x, r.get('label'), r.get('seconds'), 'paths', q.get('paths'), 'named', q.get('named'), 'joined', q.get('joined'), 'loops', q.get('loops'), r.get('cause', '')[:300])
PY
  for f in build/rounds/$c/out/*.probe.log build/rounds/$c/out/*.rounds.log $(ls build/rounds/$c/out/*.log | grep -v "probe\|rounds"); do echo "== $f" >> "$ADHOC_OUT/$c.txt"; tail -c 220000 "$f" >> "$ADHOC_OUT/$c.txt"; done
done
