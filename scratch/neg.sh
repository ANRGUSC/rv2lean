#!/bin/bash
# scratch: each wrong contract alone, label, seconds and general cause
b=$(mktemp -d); for t in clang:clang-19 ld.lld:ld.lld-19; do p=$(command -v ${t%:*}-18 || command -v ${t%:*}); ln -s "$p" $b/${t#*:}; done
export PATH=$b:$PATH; bash tests/runs.sh none > /dev/null 2>&1; o=build/runs
for c in "$@"; do bin/rv2lean prove-contract $o/$c --elf $o/${c%-*}.elf --out $o/$c/out --limit 300 > $o/$c.json; python3 -c 'import json,sys; j=json.load(open(sys.argv[1])); print(sys.argv[2],j["label"],j["seconds"],j["cause"][:32])' $o/$c.json $c | tee -a "$ADHOC_OUT/neg.txt"; done
