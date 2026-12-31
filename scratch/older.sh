#!/bin/bash
# scratch: the controls with the prover of this branch and with that of a base commit, on one machine, three times each
b=$(mktemp -d); for t in clang:clang-19 ld.lld:ld.lld-19; do p=$(command -v ${t%:*}-18 || command -v ${t%:*}); ln -s "$p" $b/${t#*:}; done
export PATH=$b:$PATH
run() { bash tests/runs.sh ctl_small ctl_mask label >/dev/null 2>&1 || echo "$1 runs failed"; bash tests/tables.sh chime parcel >/dev/null 2>&1 || echo "$1 tables failed"
  for f in runs/ctl_small runs/ctl_mask runs/label tables/chime tables/parcel; do python3 -c 'import json,sys; j=json.load(open(sys.argv[1])); print(sys.argv[2],j["id"],j["label"],j["seconds"])' build/$f.json $1 | tee -a "$ADHOC_OUT/both.txt"; done; }
run head
git fetch -q --depth 1 https://github.com/ANRGUSC/rv2lean "$1" && git checkout -q FETCH_HEAD -- RV2Lean tools && for f in RV2Lean/Contract{Runs,Truth,TruthTac,Table,Facts}.lean; do git cat-file -e FETCH_HEAD:$f 2>/dev/null || rm -f $f; done && run base
