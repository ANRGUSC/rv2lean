#!/bin/bash
# Reviewer's planted faults in a finished proof. Prints numbers and the judge's first words only. Not for merging.
id=$1; img=$ADHOC_IMAGES/$id/image.elf; c=$CC2LEAN_COHORT/contracts/dev/$id; o=$(mktemp -d)
S=$CC2LEAN_COHORT/samples/$id.bin
bin/rv2lean prove-contract $c --elf $img --out $o/out --samples $S --limit 300 --memory 6 > $o/r.json 2> $o/r.err
python3 -c 'import json,sys; r=json.load(open(sys.argv[1])); print("proof", r["label"], r["seconds"], "loops", (r.get("run") or {}).get("loops"))' $o/r.json | tee -a $ADHOC_OUT/forge.txt
[ -f $o/out/Meets$id.olean ] || exit 1
for how in same first lemma false sorry; do
  cp -r $o/out $o/$how; rm $o/$how/Meets$id.olean
  n=$(lake env lean --run scratch/Forge.lean $o/out/Meets$id.olean $o/$how/Meets$id.olean Meets$id $how 2>&1 | cut -c1-150); 
  cmp -s $o/out/Meets$id.olean $o/$how/Meets$id.olean && eq=equal || eq=changed
  v=$(python3 benchmarks/contracts/judge.py $c $img $o/$how 2>&1 | tr '\n' ' ' | cut -c1-110); x=${PIPESTATUS[0]}
  echo "fault $how file $eq [$n] judge: $v" | tee -a $ADHOC_OUT/forge.txt
done
exit 0
