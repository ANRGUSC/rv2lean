#!/bin/bash
# scratch: each control alone with the prover of an older base
b=$(mktemp -d); for t in clang:clang-19 ld.lld:ld.lld-19; do p=$(command -v ${t%:*}-18 || command -v ${t%:*}); ln -s "$p" $b/${t#*:}; done
export PATH=$b:$PATH
git fetch -q --depth 1 https://github.com/ANRGUSC/rv2lean "$1" && git checkout -q FETCH_HEAD -- RV2Lean tools
for f in RV2Lean/Contract*.lean; do git cat-file -e FETCH_HEAD:$f 2>/dev/null || rm -f $f; done
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge > "$ADHOC_OUT/build.txt" 2>&1; echo build $? | tee "$ADHOC_OUT/old.txt"
for c in ${2:-ctl_small ctl_mask label}; do bash tests/runs.sh $c >/dev/null 2>&1; python3 -c 'import json,sys; j=json.load(open(sys.argv[1])); print(j["id"],j["label"],j["seconds"],j["cause"][:90])' build/runs/$c.json | tee -a "$ADHOC_OUT/old.txt"; done
