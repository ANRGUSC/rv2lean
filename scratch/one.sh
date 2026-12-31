#!/bin/bash
# scratch: one.sh CASE : one own example and the trace of its ends of paths (own example, no cohort content)
b=$(mktemp -d); for t in clang:clang-19 ld.lld:ld.lld-19; do p=$(command -v ${t%:*}-18 || command -v ${t%:*}); ln -s "$p" $b/${t#*:}; done
export PATH=$b:$PATH
bash tests/runs.sh "$1" > /dev/null 2>&1
o=build/runs/$1; cut -c1-600 build/runs/$1.json > "$ADHOC_OUT/row.txt"
python3 - $o/out/Meets$1.lean <<'P'
import sys,re
t=open(sys.argv[1]).read()
t=re.sub(r'first \| \(intros; contract_truth\) \| contract_leaf \[.*?\]','(intros; contract_truth)',t)
t=t.replace('set_option linter.all false','set_option linter.all false\nset_option trace.RV2Lean.contract true\nset_option pp.maxSteps 3000')
open('D.lean','w').write(t)
P
LEAN_PATH=$PWD/.lake/build/lib/lean:$PWD/$o/out timeout 400 lean -M 5500 D.lean 2>&1 | cut -c1-700 | head -150 > "$ADHOC_OUT/trace.txt"
