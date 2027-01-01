#!/bin/bash
# l3log.sh CASE...: clean examples with the first errors of both attempts (no cohort function)
python3 scratch/late3.py 300 "$@"; for n in "$@"; do f=${n%_wrong}; for x in "" .summaries; do [ -f build/l3/$n/out/$f$x.log ] && { grep -A4 "^⊢\|^case\|error" build/l3/$n/out/$f$x.log | cut -c1-600 | head -60; grep contract-run build/l3/$n/out/$f$x.log; } > "$ADHOC_OUT/$n$x.log"; done; done; exit 0
