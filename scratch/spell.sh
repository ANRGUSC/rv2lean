#!/bin/bash
# scratch: the second spellings of the folds, each alone; prints labels only
b=$(mktemp -d); for t in clang:clang-19 ld.lld:ld.lld-19; do p=$(command -v ${t%:*}-18 || command -v ${t%:*}); ln -s "$p" $b/${t#*:}; done
export PATH=$b:$PATH
bash tests/runs.sh none >/dev/null
o=build/runs
python3 - <<'P'
import pathlib,re
o=pathlib.Path('build/runs')
new={'tier_small':'''def go (x : Nat) : List (Nat × Nat) → Nat
  | [] => D
  | (s, v) :: rest => if x < s then go x rest else v
def fold (x : Nat) : Nat := go x runs.reverse
''','tier_staged':'''def go (x d : Nat) : List (Nat × Nat) → Nat
  | [] => d
  | (s, v) :: rest => if s > x then d else go x v rest
def fold (x : Nat) : Nat := go x D runs
''','tier_bytes':'''def fold (x : Nat) : Nat := ((runs.reverse.find? (fun r => decide (r.1 ≤ x))).map Prod.snd).getD D
'''}
for f,t in new.items():
    p=o/f/'Contract.lean'; s=p.read_text()
    m=re.search(r'def fold .*?\) (\d+)\n',s); p.write_text(s[:m.start()]+t.replace('D',m[1])+s[m.end():])
P
for f in tier_small tier_staged tier_bytes; do bin/rv2lean prove-contract $o/$f --elf $o/$f.elf --out $o/$f/out --limit 300 > $o/$f.json; python3 -c 'import json,sys; j=json.load(open(sys.argv[1])); print(j["id"],j["label"],j["seconds"],j["cause"][:40])' $o/$f.json; done
