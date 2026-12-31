#!/bin/bash
# prove-contract closes contracts that give a number by a long list of runs (first place, zone), where the function reads the zone
# from a constant table: one that makes output bytes from the zone, and one that returns an entry of a second table. It closes none
# of the contracts whose list differs from the table in one run, or whose value beyond the last place differs.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge
o=build/runs
rm -rf "$o"
mkdir -p "$o"
python3 - "$o" <<'PY'
import json, pathlib, sys
o = pathlib.Path(sys.argv[1])
rows = lambda t, n, v: f'static const {t} {n}[{len(v)}] = {{' + ', '.join(map(str, v)) + '};\n'

def zones(end, step, value):
    """Runs (first place, zone) up to `end`: the k-th run is `step(k)` long."""
    out, at, k = [], 0, 0
    while at < end:
        out.append((at, value(k)))
        at, k = at + step(k), k + 1
    return out

def spread(runs, end):
    return [z for (a, z), b in zip(runs, [a for a, _ in runs[1:]] + [end]) for _ in range(b - a)]

toll_end, sieve_end = 7300, 9100
# the first 150 metres belong to zone 6, which the list leaves out
toll = [(a + 150, z) for a, z in zones(toll_end - 150, lambda k: 9 + k * k % 31, lambda k: k * 7 % 23)]
sieve = zones(sieve_end, lambda k: 12 + k * 5 % 29, lambda k: (k ^ k // 4) % 13)
mesh = [100 + 61 * k for k in range(13)]
assert len(toll) > 256 and len(sieve) > 256
(o / 'runs.h').write_text(f'#define TOLL_END {toll_end}\n#define SIEVE_END {sieve_end}\n' + rows('uint8_t', 'toll_zone', [6] * 150 + spread(toll, toll_end)) +
    rows('uint8_t', 'sieve_part', spread(sieve, sieve_end)) + rows('uint16_t', 'sieve_mesh', mesh))
pairs = lambda runs: '[' + ', '.join(f'({a}, {z})' for a, z in runs) + ']'
metre = lambda runs: '[' + ',\n  '.join(pairs(runs[k:k + 50]) for k in range(0, len(runs), 50)) + ']'

def toll_contract(runs, none=0):
    return f'''/-- Each gate as (zone behind it, its metre). -/
def gates : List (Nat × Nat) := {pairs([(z, a) for a, z in runs])}
/-- A car stays in its zone until it has come to the next gate. The road begins in zone 6. -/
def paid (m : Nat) : Nat := gates.foldl (fun here gate => if m < gate.2 then here else gate.1) 6
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [m], [t] => m.toNat < 2^32 && t.length == 2
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [m], [t] => o.ret == 0 && t.length == 2 && le t == (if m.toNat < {toll_end} then 25 + 40 * paid m.toNat else {none})
  | _, _ => false
'''

def sieve_contract(runs, none=900):
    return f'''def parts : List (List (Nat × Nat)) := {metre(runs)}
/-- One list for each plate of the drum. A part that begins later does not count. -/
def part (mm : Nat) : Nat := parts.foldl (fun p plate => plate.foldl (fun p r => if mm < r.1 then p else r.2) p) 0
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [] => x.toNat < 2^32
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [x], [] => o.ret.toNat == (if x.toNat < {sieve_end} then 100 + 61 * part x.toNat else {none})
  | _, _ => false
'''

moved = lambda runs, k: [(a + (j == k), z) for j, (a, z) in enumerate(runs)]
other = lambda runs, k: [(a, z ^ (j == k)) for j, (a, z) in enumerate(runs)]
# folder: (function, contract)
cases = {
    'toll': ('toll', toll_contract(toll)),
    'sieve': ('sieve', sieve_contract(sieve)),
    # one run begins a place too late; one run has another zone; another value beyond the last place
    'late': ('toll', toll_contract(moved(toll, 170))),
    'swapped': ('sieve', sieve_contract(other(sieve, 201))),
    'outlet': ('sieve', sieve_contract(sieve, 901)),
}
for case, (f, text) in cases.items():
    d = o / case
    d.mkdir()
    void = f == 'toll'
    params = [{'name': 'x', 'kind': 'u32'}] + ([{'name': 'ticket', 'kind': 'region', 'mode': 'inout'}] if void else [])
    (d / 'contract.json').write_text(json.dumps({'id': f, 'params': params, 'returns': 'void' if void else 'u32'}))
    (d / 'Contract.lean').write_text(f'import CC2Lean\nopen CC2Lean\nnamespace {f}\n{text}def contract : Contract := ⟨pre, post⟩\nend {f}\n')
PY
clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -I "$o" -c tests/runs.c -o "$o/runs.o"
for f in toll sieve; do ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e "cc2lean_$f" "$o/runs.o" -o "$o/$f.elf"; done
prove() { bin/rv2lean prove-contract "$o/$1" --elf "$o/$2.elf" --out "$o/$1/out" --limit 200 > "$o/$1.json"; }
only="$*"
want() { [ -z "$only" ] || [[ " $only " == *" $1 "* ]]; }
for case in toll sieve; do
  want "$case" || continue
  prove "$case" "$case" || { cat "$o/$case.json" >&2; exit 1; }
  python3 -c 'import json, sys; r = json.load(open(sys.argv[1])); assert r["label"] == "unconditional" and r["run"]["tables"] > 0, r; print(r["id"], r["seconds"], "s")' "$o/$case.json"
  python3 benchmarks/contracts/judge.py "$o/$case" "$o/$case.elf" "$o/$case/out"
done
# These fail at the end of a path, not at a limit.
for case in late:toll swapped:sieve outlet:sieve; do
  want "${case%:*}" || continue
  if prove "${case%:*}" "${case#*:}"; then echo "${case%:*} was proved" >&2; exit 1; fi
  grep -q '"cause": "proof: ' "$o/${case%:*}.json"
  if grep -qE 'time limit|memory limit' "$o/${case%:*}.json"; then echo "${case%:*} ran into a limit" >&2; exit 1; fi
  echo "${case%:*} refused"
done
