#!/bin/bash
# prove-contract closes contracts that give a number by a long list of sorted runs, where the function reads it from constant tables.
# It closes none of the contracts that differ from the tables in one run or outside the range. Two functions with small tables keep
# their old route. tests/runs/gen.py makes the functions and lists, except for sieve, whose contract has a list of lists.
# Usage: runs.sh [CASE...]
set -euo pipefail
cd "$(dirname "$0")/.."
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge
o=build/runs
rm -rf "$o"
mkdir -p "$o"
python3 tests/runs/gen.py --out "$o" > "$o/gen.log"
python3 - "$o" <<'PY'
import json, pathlib, sys
o = pathlib.Path(sys.argv[1])
ex = json.loads((o / 'examples.json').read_text())
pairs = lambda runs: '[' + ', '.join(f'({a}, {v})' for a, v in runs) + ']'

def write(case, f, params, returns, text):
    d = o / case
    d.mkdir()
    (d / 'contract.json').write_text(json.dumps({'id': f, 'params': params, 'returns': returns}))
    (d / 'Contract.lean').write_text(f'import CC2Lean\nopen CC2Lean\nnamespace {f}\n{text}def contract : Contract := ⟨pre, post⟩\nend {f}\n')

def scalar(f, kind, post, returns, defs=''):
    return f, [{'name': 'x', 'kind': kind}], returns, f'''{defs}def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [] => x.toNat < 2^32
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [x], [] => {post}
  | _, _ => false
'''

def tier(f, runs, outside):
    """The contract of one of the examples in examples.json."""
    j = ex[f]
    step = 'if x < r.1 then acc else r.2' if f == 'tier_staged' else 'if r.1 ≤ x then r.2 else acc'
    defs = f"""set_option maxRecDepth 100000 in
def runs : List (Nat × Nat) := {pairs(runs)}
/-- The value of the last run that starts at or before `x`. -/
def fold (x : Nat) : Nat := runs.foldl (fun acc r => {step}) {j['default']}
"""
    inside = f"let v := (x.truncate 32).toInt; if 0 ≤ v ∧ v ≤ {j['hi']} then"
    if 'codes' not in j:
        return scalar(f, 'i32', f'o.ret.toNat == ({inside} fold v.toNat else {outside})', 'i32', defs)
    names = ', '.join(f'"{c}"' for c in j['codes'])
    return f, [{'name': 'x', 'kind': 'i32'}, {'name': 'out', 'kind': 'region', 'mode': 'inout'}], 'void', f'''{defs}def codes : List String := [{names}]
/-- The door code of a room: two letters and a zero byte. -/
def door (room : Nat) : List (BitVec 8) := (codes.getD room "").toUTF8.toList.map (·.toBitVec) ++ [0]
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [out] => x.toNat < 2^32 && out.length == 3
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [x], [out] => o.ret == 0 && out == ({inside} door (fold v.toNat) else door {outside})
  | _, _ => false
'''

for f in ('tier_small', 'tier_staged', 'tier_bytes'):
    j = ex[f]
    write(f, *tier(f, j['runs'], j['outside']))
    for w in j['wrong_contracts']:
        runs, outside = [list(r) for r in j['runs']], j['outside']
        if w['kind'] == 'outside_changed':
            outside = w['new']
        else:
            assert runs[w['run']] == w['old']
            runs[w['run']] = w['new']
        write(f"{f}-{w['kind']}", *tier(f, runs, outside))
write('ctl_small', *scalar('ctl_small', 'i32', 'let v := (x.truncate 32).toInt; o.ret.toNat == (if 0 ≤ v ∧ v ≤ 47 then v.toNat * (v.toNat + 5) else 4294967295)', 'i32'))
write('ctl_mask', *scalar('ctl_mask', 'u32', 'o.ret.toNat == (11 * x.toNat + 4) % 32', 'u32'))

# a list of lists: one for each plate of the drum
end, parts = 9100, []
while not parts or parts[-1][0] + 12 + (len(parts) - 1) * 5 % 29 < end:
    k = len(parts)
    parts.append((parts[-1][0] + 12 + (k - 1) * 5 % 29 if parts else 0, (k ^ k // 4) % 13))
assert len(parts) > 256
part = [v for (a, v), b in zip(parts, [a for a, _ in parts[1:]] + [end]) for _ in range(b - a)]
rows = lambda t, n, v: f'static const {t} {n}[{len(v)}] = {{' + ', '.join(map(str, v)) + '};\n'
(o / 'sieve.h').write_text(f'#define SIEVE_END {end}\n' + rows('uint8_t', 'sieve_part', part) + rows('uint16_t', 'sieve_mesh', [100 + 61 * k for k in range(13)]))
plates = '[' + ',\n  '.join(pairs(parts[k:k + 50]) for k in range(0, len(parts), 50)) + ']'
write('sieve', *scalar('sieve', 'u32', f'o.ret.toNat == (if x.toNat < {end} then 100 + 61 * part x.toNat else 900)', 'u32', f"""def parts : List (List (Nat × Nat)) := {plates}
def part (mm : Nat) : Nat := parts.foldl (fun p plate => plate.foldl (fun p r => if mm < r.1 then p else r.2) p) 0
"""))
PY
cp tests/runs/sieve.c "$o/"
for f in tier_small tier_staged tier_bytes ctl_small ctl_mask sieve; do
  clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding "-D$f=cc2lean_$f" -I "$o" -c "$o/$f.c" -o "$o/$f.o"
  ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e "cc2lean_$f" "$o/$f.o" -o "$o/$f.elf"
done
prove() { bin/rv2lean prove-contract "$o/$1" --elf "$o/$2.elf" --out "$o/$1/out" --limit 300 > "$o/$1.json"; }
only="$*"
want() { [ -z "$only" ] || [[ " $only " == *" $1 "* ]]; }
for case in tier_small tier_staged tier_bytes sieve ctl_small ctl_mask; do
  want "$case" || continue
  prove "$case" "$case" || { cat "$o/$case.json" >&2; exit 1; }
  # the controls read no table at an index with many values
  python3 -c 'import json, sys; r = json.load(open(sys.argv[1])); assert r["label"] == "unconditional" and (r["run"]["tables"] > 0) != r["id"].startswith("ctl"), r; print(r["id"], r["seconds"], "s")' "$o/$case.json"
  python3 benchmarks/contracts/judge.py "$o/$case" "$o/$case.elf" "$o/$case/out"
done
# These fail at the end of a path, not at a limit.
for f in tier_small tier_staged tier_bytes; do
  for w in value_changed start_moved outside_changed; do
    case=$f-$w
    want "$case" || continue
    if prove "$case" "$f"; then echo "$case was proved" >&2; exit 1; fi
    grep -q '"cause": "proof: ' "$o/$case.json"
    if grep -qE 'time limit|memory limit' "$o/$case.json"; then echo "$case ran into a limit" >&2; exit 1; fi
    echo "$case refused"
  done
done
