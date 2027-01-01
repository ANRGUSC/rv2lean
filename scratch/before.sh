#!/bin/bash
# before.sh COMMIT CASE...: tests/long.sh with the driver of an earlier commit
git fetch -q --depth 1 https://github.com/ANRGUSC/rv2lean "$1"; git checkout -q FETCH_HEAD -- tools/contract.py; shift; bash scratch/longtest.sh "$@"
