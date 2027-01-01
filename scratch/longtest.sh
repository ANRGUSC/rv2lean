#!/bin/bash
b=$(mktemp -d); for t in clang:clang-19 ld.lld:ld.lld-19; do p=$(command -v ${t%:*}-18 || command -v ${t%:*}); ln -s "$p" $b/${t#*:}; done; export PATH=$b:$PATH; mkdir -p build
bash tests/long.sh "$@" > build/t.txt 2>&1; echo "long $?"; grep -vE "^✔|^Build|^ℹ" build/t.txt | tail -40 | cut -c1-500 > "$ADHOC_OUT/long.txt"
