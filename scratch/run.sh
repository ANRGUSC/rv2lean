#!/bin/bash
# scratch: run.sh CASE... : tests/runs.sh with the pinned compiler under the names that the tests use; then the results in short
b=$(mktemp -d); for t in clang:clang-19 ld.lld:ld.lld-19; do p=$(command -v ${t%:*}-18 || command -v ${t%:*}); ln -s "$p" $b/${t#*:}; done
export PATH=$b:$PATH
bash tests/runs.sh "$@"; r=$?
python3 - <<'P'
import json,glob
for f in sorted(glob.glob('build/runs/*.json')):
    if f.endswith('examples.json'): continue
    try: j=json.load(open(f))
    except Exception: continue
    print(f.split('/')[-1], j['label'], j['seconds'], (j.get('cause') or '')[:40])
P
exit $r
