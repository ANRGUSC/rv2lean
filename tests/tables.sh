#!/bin/bash
# prove-contract closes reads of constant tables at an index with thousands of values, through one table or through three, for every
# argument. It closes none of the contracts that differ from the tables at one argument.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge
o=build/tables
rm -rf "$o"
mkdir -p "$o"
python3 - "$o" <<'PY'
import json, pathlib, sys
o = pathlib.Path(sys.argv[1])
rows = lambda t, n, v: f'static const {t} {n}[{len(v)}] = {{' + ', '.join(map(str, v)) + '};\n'
(o / 'tables.h').write_text(
    rows('uint8_t', 'tint_row', [r % 32 for r in range(1954)]) +
    rows('uint8_t', 'tint_gain', [low * r // 512 for r in range(32) for low in range(256)]) +
    'static const struct { uint16_t hue; uint8_t step, spare; } tint_step[16] = {' +
    ', '.join(f'{{{700 + g}, {3 * g + 1}, 9}}' for g in range(16)) + '};\n' +
    rows('uint8_t', 'glow_ramp', [v * v // 262144 for v in range(6000)]))
tint = 'o.ret.toNat == (if x.toNat < {} then 3 * (x.toNat % 256 * (x.toNat / 256 % 32) / 512) + 1 else 40)'
glow = 'o.ret.toNat == (let v := (x.truncate 32).toInt; if v < 0 then 0 else if v < 6000 then v.toNat * v.toNat / 262144 else {})'
# folder: (function, kind, post)
cases = {
    'tint': ('tint', 'u32', tint.format(500000)),
    'glow': ('glow', 'i32', glow.format(99)),
    # both kinds of argument beyond the table at once, and a list of spans that the contract goes through
    'gleam': ('gleam', 'i32', 'o.ret.toNat == (let v := (x.truncate 32).toInt; if v < 0 then 99 else if [(0, 2999), (3000, 5999)].any '
              'fun s => s.1 ≤ v.toNat && v.toNat ≤ s.2 then v.toNat * v.toNat / 262144 else 99)'),
    # one argument too many in the formula; one argument inside with another value; another value beyond the table
    'limit': ('tint', 'u32', tint.format(500001)),
    'entry': ('tint', 'u32', f'x != 123456 && {tint.format(500000)}'),
    'beyond': ('glow', 'i32', glow.format(98)),
}
for case, (f, kind, post) in cases.items():
    d = o / case
    d.mkdir()
    (d / 'contract.json').write_text(json.dumps({'id': f, 'params': [{'name': 'x', 'kind': kind}], 'returns': 'u32'}))
    (d / 'Contract.lean').write_text(f'''import CC2Lean
open CC2Lean
namespace {f}
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [] => x.toNat < 2^32
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [x], [] => {post}
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
end {f}
''')
PY
clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -I "$o" -c tests/tables.c -o "$o/tables.o"
for f in tint glow gleam; do ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e "cc2lean_$f" "$o/tables.o" -o "$o/$f.elf"; done
prove() { bin/rv2lean prove-contract "$o/$1" --elf "$o/$2.elf" --out "$o/$1/out" --limit 200 > "$o/$1.json"; }
only="$*"
want() { [ -z "$only" ] || [[ " $only " == *" $1 "* ]]; }
for case in tint glow gleam; do
  want "$case" || continue
  prove "$case" "$case" || { cat "$o/$case.json" >&2; exit 1; }
  python3 -c 'import json, sys; r = json.load(open(sys.argv[1])); assert r["label"] == "unconditional" and r["run"]["tables"] > 0, r; print(r["id"], r["seconds"], "s")' "$o/$case.json"
  python3 benchmarks/contracts/judge.py "$o/$case" "$o/$case.elf" "$o/$case/out"
done
# These fail at the end of a path, not at a limit.
for case in limit:tint entry:tint beyond:glow; do
  want "${case%:*}" || continue
  if prove "${case%:*}" "${case#*:}"; then echo "${case%:*} was proved" >&2; exit 1; fi
  grep -q '"cause": "proof: ' "$o/${case%:*}.json"
  if grep -qE 'time limit|memory limit' "$o/${case%:*}.json"; then echo "${case%:*} ran into a limit" >&2; exit 1; fi
  echo "${case%:*} refused"
done
