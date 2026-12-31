#!/bin/bash
# Own examples only. ctl.sh plain CASES: as built. ctl.sh forced CASES: with the first way of contract_byte made to fail.
mkdir -p shim; command -v clang-19 >/dev/null || ln -sf "$(command -v clang || command -v clang-18)" shim/clang-19
command -v ld.lld-19 >/dev/null || ln -sf "$(command -v ld.lld || command -v ld.lld-18)" shim/ld.lld-19
export PATH=$PWD/shim:$PATH
mode=$1; shift
if [ "$mode" = forced ]; then
  sed -i 's/(contract_byte_outer; done)/(fail)/' RV2Lean/ContractLeaf.lean
  git diff --stat; git diff | grep '^[-+] '
fi
for c in "$@"; do
  bash tests/loops.sh "$c" > "$ADHOC_OUT/$mode-$c.txt" 2>&1; rc=$?
  cp "build/loops/$c.json" "$ADHOC_OUT/$mode-$c.json" 2>/dev/null
  echo "$mode $c exit $rc $(python3 -c 'import json,sys; r=json.load(open(sys.argv[1])); print(r["label"], r["seconds"], "loops", (r.get("run") or r.get("probe") or {}).get("loops"))' build/loops/$c.json)"
done
exit 0
