#!/bin/bash
# prove-contract closes contracts that give a number by a long list of sorted runs, where the function reads it from constant tables.
# It closes none of the contracts that differ from the tables in one run or outside the range. Two functions with small tables keep
# their old route. tests/runs/gen.py makes the functions and lists, except for toll and sieve (own.c).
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
    """The contract of one of the examples in examples.json, each with its own spelling of the list."""
    j = ex[f]
    fold = {'tier_small': f"""/-- Searches from the top. -/
def top (x : Nat) : List (Nat × Nat) → Nat
  | [] => {j['default']}
  | (start, v) :: rest => if x < start then top x rest else v
def fold (x : Nat) : Nat := top x runs.reverse
""", 'tier_staged': f"""def fold (x : Nat) : Nat := runs.foldl (fun acc r => if x < r.1 then acc else r.2) {j['default']}
"""}[f]
    return scalar(f, 'i32', f"o.ret.toNat == (let v := (x.truncate 32).toInt; if 0 ≤ v ∧ v ≤ {j['hi']} then fold v.toNat else {outside})", 'i32',
        f'def runs : List (Nat × Nat) := {pairs(runs)}\n{fold}')

for f in ('tier_small', 'tier_staged'):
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

def zones(end, first, step, value):
    """Runs (first place, zone) from `first` up to `end`: the k-th run is `step(k)` long."""
    out, at = [], first
    while at < end:
        out.append((at, value(len(out))))
        at += step(len(out) - 1)
    assert len(out) > 256
    return out

def spread(runs, first, before, end):
    return [before] * first + [z for (a, z), b in zip(runs, [a for a, _ in runs[1:]] + [end]) for _ in range(b - a)]

rows = lambda t, n, v: f'static const {t} {n}[{len(v)}] = {{' + ', '.join(map(str, v)) + '};\n'
sieve = zones(9100, 0, lambda k: 12 + k * 5 % 29, lambda k: (k ^ k // 4) % 13)
# the first 150 metres belong to zone 6, which the list of gates leaves out
toll = zones(7300, 150, lambda k: 9 + k * k % 31, lambda k: k * 7 % 23)
(o / 'own.h').write_text('#define SIEVE_END 9100\n#define TOLL_END 7300\n' + rows('uint8_t', 'sieve_part', spread(sieve, 0, 0, 9100)) +
    rows('uint16_t', 'sieve_mesh', [100 + 61 * k for k in range(13)]) + rows('uint8_t', 'toll_zone', spread(toll, 150, 6, 7300)))
# a list of lists: one for each plate of the drum
plates = '[' + ',\n  '.join(pairs(sieve[k:k + 50]) for k in range(0, len(sieve), 50)) + ']'
write('sieve', *scalar('sieve', 'u32', 'o.ret.toNat == (if x.toNat < 9100 then 100 + 61 * part x.toNat else 900)', 'u32', f"""def parts : List (List (Nat × Nat)) := {plates}
def part (mm : Nat) : Nat := parts.foldl (fun p plate => plate.foldl (fun p r => if mm < r.1 then p else r.2) p) 0
"""))

def toll_contract(runs, none):
    return 'toll', [{'name': 'metre', 'kind': 'u32'}, {'name': 'ticket', 'kind': 'region', 'mode': 'inout'}], 'void', f"""/-- Each gate as (zone behind it, its metre). -/
def gates : List (Nat × Nat) := {pairs([(z, a) for a, z in runs])}
/-- A car stays in its zone until it has come to the next gate. The road begins in zone 6. -/
def paid (m : Nat) : Nat := gates.foldl (fun here gate => if m < gate.2 then here else gate.1) 6
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [m], [t] => m.toNat < 2^32 && t.length == 2
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [m], [t] => o.ret == 0 && t == (if m.toNat < 7300 then bytes 2 (25 + 40 * paid m.toNat) else {none})
  | _, _ => false
"""
write('toll', *toll_contract(toll, '[0, 0]'))
write('toll-start_moved', *toll_contract([(a + (k == 170), z) for k, (a, z) in enumerate(toll)], '[0, 0]'))
write('toll-outside_changed', *toll_contract(toll, '[0, 1]'))
PY
for f in tier_small tier_staged ctl_small ctl_mask sieve toll; do
  src=$o/$f.c
  [ -f "$src" ] || src=tests/runs/own.c
  clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding "-D$f=cc2lean_$f" -I "$o" -c "$src" -o "$o/$f.o"
  ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e "cc2lean_$f" "$o/$f.o" -o "$o/$f.elf"
done
prove() { bin/rv2lean prove-contract "$o/$1" --elf "$o/$2.elf" --out "$o/$1/out" --limit 300 > "$o/$1.json"; }
only="$*"
want() { [ -z "$only" ] || [[ " $only " == *" $1 "* ]]; }
for case in tier_small tier_staged toll sieve ctl_small ctl_mask; do
  want "$case" || continue
  prove "$case" "$case" || { cat "$o/$case.json" >&2; exit 1; }
  # the controls read no table at an index with many values
  python3 -c 'import json, sys; r = json.load(open(sys.argv[1])); assert r["label"] == "unconditional" and (r["run"]["tables"] > 0) != r["id"].startswith("ctl"), r; print(r["id"], r["seconds"], "s")' "$o/$case.json"
  python3 benchmarks/contracts/judge.py "$o/$case" "$o/$case.elf" "$o/$case/out"
done
# These fail at the end of a path, not at a limit.
for case in tier_{small,staged}-{value_changed,start_moved,outside_changed} toll-{start_moved,outside_changed}; do
  want "$case" || continue
  if prove "$case" "${case%-*}"; then echo "$case was proved" >&2; exit 1; fi
  grep -q '"cause": "proof: ' "$o/$case.json"
  if grep -qE 'time limit|memory limit' "$o/$case.json"; then echo "$case ran into a limit" >&2; exit 1; fi
  echo "$case refused"
done
