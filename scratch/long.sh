#!/bin/bash
# long.sh BASE|- CASE... : each case alone, so that one failure doesn't end the others
b=$(mktemp -d); for t in clang:clang-19 ld.lld:ld.lld-19; do p=$(command -v ${t%:*}-18 || command -v ${t%:*}); ln -s "$p" $b/${t#*:}; done; export PATH=$b:$PATH
if [ "$1" != - ]; then git fetch -q --depth 1 https://github.com/ANRGUSC/rv2lean "$1"; git checkout -q FETCH_HEAD -- RV2Lean tools benchmarks; fi
shift; mkdir -p build; for c in "$@"; do bash tests/long.sh $c > build/l.txt 2>&1; echo "exit $?" >> build/l.txt; { echo "== $c"; grep -vE "^✔|^Build" build/l.txt | tail -12 | cut -c1-900; } >> "$ADHOC_OUT/long.txt"; done
