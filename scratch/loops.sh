#!/bin/bash
# Runs the repository's tests/loops.sh where only unversioned compilers are installed. Not for merging.
b=$(mktemp -d)
command -v clang-19 >/dev/null || ln -s "$(command -v clang)" $b/clang-19
command -v ld.lld-19 >/dev/null || ln -s "$(command -v ld.lld)" $b/ld.lld-19
PATH=$b:$PATH bash tests/loops.sh "$@"; e=$?
for k in "$@"; do python3 -c 'import json,sys; r=json.load(open(sys.argv[1])); print("case", sys.argv[2], r["label"], r["seconds"], "loops", (r.get("run") or {}).get("loops"))' build/loops/$k.json $k; done | tee $ADHOC_OUT/loops.txt
echo "script exit $e" | tee -a $ADHOC_OUT/loops.txt
exit $e
