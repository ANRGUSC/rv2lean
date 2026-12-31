#!/bin/bash
# hosted-run: Lean files of scratch/ (own statements) against the built prover; the output of each in $ADHOC_OUT
for f in "$@"; do
  ( time timeout 300 lake env lean -M 5500 scratch/$f.lean > "$ADHOC_OUT/$f.txt" 2>&1 ) 2>&1 | grep real
  echo "$f: $(grep -c 'error' "$ADHOC_OUT/$f.txt") errors"
done
