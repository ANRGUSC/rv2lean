#!/bin/bash
# Timing of the steps of the table rule on one cohort function: numbers and step names only.
id=$1; o=build/prof; mkdir -p $o
img=$(ls -d $ADHOC_IMAGES/$id* | head -1); [ -d "$img" ] && img=$(ls $img/*.elf | head -1)
con=$(ls -d $CC2LEAN_COHORT/contracts/dev/$id | head -1)
echo "image found: $([ -f "$img" ] && echo yes), contract found: $([ -d "$con" ] && echo yes)"
( while true; do ps -eo rss,comm | awk '/lean/{s+=$1} END{print systime(), int(s/1024)}'; sleep 1; done ) > $o/mem.txt & w=$!
sed -i "s/f'first | (intros; contract_truth) | contract_leaf/f'first | (intros; contract_truth) | contract_leaf/; s/^set_option linter.all false/set_option linter.all false\nset_option trace.RV2Lean.contract true/" tools/contract.py
bin/rv2lean prove-contract $con --elf $img --out $o/out > $o/r.json; kill $w
python3 - $o $id <<'P'
import json,sys,re,os
o,i=sys.argv[1:]
r=json.load(open(f'{o}/r.json')); print('label', r['label'], 'seconds', r['seconds'], 'cause', re.sub(r'[^a-zA-Z ,:_-]','',r['cause'])[:60])
for k in ('probe','run'): print(k, json.dumps(r.get(k)))
log=open(f'{o}/out/{i}.log').read()
keep=[l for l in log.split('\n') if re.search(r'\] \d+ (tt|closed|inputs)|tt: (bits|block rule|too many|new atom|mod|div|number|order|table)|bounds:|block:|contract_truth',l)]
keep=[re.sub(r'#\[.*','',l)[:150] for l in keep]
out=os.environ['ADHOC_OUT']
open(out+'/steps.txt','w').write('\n'.join(keep)+'\n'); print(len(keep),'steps')
open(out+'/mem.txt','w').write(open(f'{o}/mem.txt').read())
P
