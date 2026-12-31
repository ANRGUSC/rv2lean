#!/bin/bash
# prove-contract closes loops that end on a byte they read, such as the search for the end of a field, for every place of that
# byte: the count is the place of its first occurrence, which the precondition must put inside the region.
# It closes none of the cases where that must fail: no such byte promised, a read or a store that can pass its region, a loop
# that may overwrite the byte it looks for, and wrong contracts about the place found or the bytes copied.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge
o=build/scans
rm -rf "$o"
mkdir -p "$o"
clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -fno-builtin -c tests/scans.c -o "$o/scans.o"
python3 - "$o" <<'PY'
import json, pathlib, sys
o = pathlib.Path(sys.argv[1])
R = 'region'
# folder: (function, parameters, result, regions before, regions after, pre, post, one input that pre allows)
cases = {
    'seek': ('seek', [R], 'u32', '[p]', "[p']", 'p.idxOf 0x3B < p.length', "p' == p && o.ret.toNat == p.idxOf 0x3B", [[0x3b]]),
    'line': ('line', [R, R], 'void', '[a, b]', "[a', b']", 'b.idxOf 0x0A < b.length && b.idxOf 0x0A < a.length',
             "b' == b && a' == b.take (b.idxOf 0x0A + 1) ++ a.drop (b.idxOf 0x0A + 1)", [[7], [0x0a]]),
    'blank': ('blank', [R], 'void', '[p]', "[p']", 'p.idxOf 9 < p.length',
              "p' == List.replicate (p.idxOf 9) 0x20 ++ p.drop (p.idxOf 9)", [[9]]),
    'stamp': ('stamp', [R, R, R], 'void', '[a, b, c]', "[a', b', c']",
              'a.length == 40 && c.length == 40 && b.idxOf 0x20 < b.length && b.idxOf 0x20 < 39',
              "b' == b && a' == b.take (b.idxOf 0x20) ++ [0x3A] ++ List.replicate (38 - b.idxOf 0x20) 0x2D ++ [0x23] && c' == a'",
              [[0] * 40, [0x20], [0] * 40]),
    'crest': ('crest', [R, R, R], 'void', '[a, b, c]', "[a', b', c']",
              'a.length == 32 && b.length == 32 && c.idxOf 0x1F + 1 == c.length && c.length ≤ 30',
              "b' == b && c' == c && a' == splice (splice b 0 [0xC3, 0x5A]) 2 (c.dropLast ++ [0x7E])", [[0] * 32, [0] * 32, [0x1f]]),
    # no semicolon promised
    'bare': ('seek', [R], 'u32', '[p]', "[p']", '1 ≤ p.length', "p' == p", [[0x3b]]),
    # a read one byte past the place that the search has reached; a store that can pass the other region
    'peek': ('peek', [R], 'u32', '[p]', "[p']", 'p.idxOf 0x3B < p.length', "p' == p", [[0x3b]]),
    'short': ('line', [R, R], 'void', '[a, b]', "[a', b']", 'b.idxOf 0x0A < b.length && 1 ≤ a.length', "b' == b", [[7], [0x0a]]),
    'wide': ('stamp', [R, R, R], 'void', '[a, b, c]', "[a', b', c']",
             'a.length == 40 && c.length == 40 && b.idxOf 0x20 < b.length && b.idxOf 0x20 < 41', "b' == b", [[0] * 40, [0x20], [0] * 40]),
    # the loop may overwrite the tab
    'blot': ('blot', [R], 'void', '[p]', "[p']", 'p.idxOf 9 < p.length', "p'.length == p.length", [[9]]),
    # wrong contracts: the place found is one off; the line feed is said not to be copied
    'off': ('seek', [R], 'u32', '[p]', "[p']", 'p.idxOf 0x3B < p.length', "p' == p && o.ret.toNat == p.idxOf 0x3B + 1", [[0x3b]]),
    'less': ('line', [R, R], 'void', '[a, b]', "[a', b']", 'b.idxOf 0x0A < b.length && b.idxOf 0x0A < a.length',
             "b' == b && a' == b.take (b.idxOf 0x0A) ++ a.drop (b.idxOf 0x0A)", [[7], [0x0a]]),
}
for case, (f, kinds, ret, rg, rg2, pre, post, sample) in cases.items():
    d = o / case
    d.mkdir()
    (d / 'contract.json').write_text(json.dumps({'id': f, 'params': [{'name': f'a{i}', 'kind': k} for i, k in enumerate(kinds)], 'returns': ret}))
    (d / 'Contract.lean').write_text(f'''import CC2Lean
open CC2Lean
namespace {f}
def pre (i : In) : Bool := match i.regions with
  | {rg} => {pre}
  | _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | {rg}, {rg2} => {post}
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
end {f}
''')
    (d / 'samples.bin').write_bytes(b''.join(len(r).to_bytes(4, 'little') + bytes(r) for r in sample))
(o / 'cases').write_text('\n'.join(f'{c} {v[0]}' for c, v in cases.items()) + '\n')
PY
prove() {
  f=$(awk -v c="$1" '$1 == c {print $2}' "$o/cases")
  [ -f "$o/$f.elf" ] || ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e "cc2lean_$f" "$o/scans.o" -o "$o/$f.elf"
  bin/rv2lean prove-contract "$o/$1" --elf "$o/$f.elf" --samples "$o/$1/samples.bin" --out "$o/$1/out" --limit 200 --steps "${2:-6000}" > "$o/$1.json"
}
# `loops` counts the summaries that a run used.
used() { python3 -c 'import json, sys; r = json.load(open(sys.argv[1])); print((r.get("run") or r.get("probe") or {}).get("loops", 0))' "$o/$1.json"; }
only="$*"
want() { [ -z "$only" ] || [[ " $only " == *" $1 "* ]]; }
for case in seek line blank stamp crest; do
  want "$case" || continue
  prove "$case" || { cat "$o/$case.json" >&2; exit 1; }
  [ "$(used "$case")" -gt 0 ]
  f=$(awk -v c="$case" '$1 == c {print $2}' "$o/cases")
  python3 benchmarks/contracts/judge.py "$o/$case" "$o/$f.elf" "$o/$case/out"
done
for case in bare peek short wide blot off less; do
  want "$case" || continue
  if prove "$case"; then echo "$case was proved" >&2; exit 1; fi
  grep -q '"label": "inconclusive"' "$o/$case.json"
  python3 -c 'import json, sys; r = json.load(open(sys.argv[1])); print(sys.argv[2], "refused:", r["cause"][:200])' "$o/$case.json" "$case"
  if grep -qE 'time limit|memory limit' "$o/$case.json"; then echo "$case ran into a limit" >&2; exit 1; fi
done
# The wrong contracts fail at the end of a path, with a summary in use; the others have no summary at all.
for case in off less; do
  want "$case" || continue
  [ "$(used "$case")" -gt 0 ]
  grep -q '"cause": "proof: ' "$o/$case.json"
done
for case in bare peek blot; do
  want "$case" || continue
  [ "$(used "$case")" -eq 0 ]
done
