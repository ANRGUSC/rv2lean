#!/bin/bash
# l3log.sh CASE...: the whole first error of a clean example (not a cohort function)
python3 scratch/late3.py 300 "$@"; for n in "$@"; do f=${n%_wrong}; head -c 9000 build/l3/$n/out/$f.log > "$ADHOC_OUT/$n.log"; done
