#!/bin/bash
# hosted-run: the named cases of tests/rounds.sh (own examples), with the end of each log
mkdir -p build/shim; for p in clang ld.lld; do command -v $p-19 > /dev/null || ln -sf "$(command -v $p-18 || command -v $p)" build/shim/$p-19; done; export PATH=$PWD/build/shim:$PATH
export RV2LEAN_NOTES=${NOTES-1}
for c in "$@"; do
  LIMIT=${LIMIT:-280} tests/rounds.sh $c > "$ADHOC_OUT/$c.txt" 2>&1; echo "$c exit $?"
  head -c 3000 build/rounds/$c.json >> "$ADHOC_OUT/$c.txt"
  for f in build/rounds/$c/out/*.log; do echo "== $f" >> "$ADHOC_OUT/$c.txt"; tail -c 60000 "$f" >> "$ADHOC_OUT/$c.txt"; done
  grep -o 'contract-run {[^}]*}' build/rounds/$c/out/*.log | head -4
done
