#!/bin/bash
# scratch: the controls, label and seconds
b=$(mktemp -d); for t in clang:clang-19 ld.lld:ld.lld-19; do p=$(command -v ${t%:*}-18 || command -v ${t%:*}); ln -s "$p" $b/${t#*:}; done
export PATH=$b:$PATH
bash tests/runs.sh ctl_small ctl_mask label >/dev/null 2>&1; echo runs $?; bash tests/tables.sh chime parcel >/dev/null 2>&1; echo tables $?
for f in runs/ctl_small runs/ctl_mask runs/label tables/chime tables/parcel; do python3 -c 'import json,sys; j=json.load(open(sys.argv[1])); print(j["id"],j["label"],j["seconds"])' build/$f.json; done
