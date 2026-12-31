#!/bin/bash
# The pull request's own table test, with the runner's compiler under the names that the test uses.
b=$PWD/build/names; mkdir -p $b
for t in clang ld.lld; do command -v $t-19 > /dev/null || ln -sf "$(command -v $t || command -v $t-18)" $b/$t-19; done
PATH=$b:$PATH bash tests/tables.sh > $ADHOC_OUT/tables.txt 2>&1; r=$?
echo "exit $r" >> $ADHOC_OUT/tables.txt
python3 - >> $ADHOC_OUT/tables.txt <<'P'
import json, pathlib
for p in sorted(pathlib.Path('build/tables').glob('*.json')):
    r = json.load(open(p)); print(p.stem, r['label'], r['seconds'], (r.get('run') or {}).get('tables'), r.get('axioms'), r['cause'][:60])
P
exit $r
