#!/bin/bash
# prove-contract closes reads of constant tables at an index with thousands of values, through one table or through two, for every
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
bells, ticks, limits = 16, 64, [20, 50, 100, 500, 1000, 2500, 5000, 7000]
(o / 'tables.h').write_text(
    rows('uint8_t', 'chime_bell', [(bar ^ bar // 32) % bells for bar in range(1875)]) +
    f'static const uint16_t chime_loud[{bells}][{ticks}] = {{' +
    ', '.join('{' + ', '.join(str(3 * b * t + b) for t in range(ticks)) + '}' for b in range(bells)) + '};\n' +
    rows('uint8_t', 'parcel_band', [sum(m <= g for m in limits) for g in range(7000)]) +
    rows('int8_t', 'trim_curve', [k * k // 131072 - 100 for k in range(5200)]))
chime = 'o.ret.toNat == (if x.toNat < {} then let b := (x.toNat / 64 ^^^ x.toNat / 2048) % 16; 3 * (b * (x.toNat % 64)) + b else 0)'
# the band is the number of limits that the weight has reached
parcel = 'o.ret.toNat == {}.foldl (fun n m => n + if m ≤ (x.truncate 32).toNat then 1 else 0) 0'
trim = ('o.ret.toNat == (let r := (x.truncate 32).toInt; let k := if r < 1 then 0 else if r < 5199 then r.toNat else {}; '
        '(k * k / 131072 + 4294967196) % 4294967296)')
# folder: (function, kind, post)
cases = {
    'chime': ('chime', 'u32', chime.format(120000)),
    'parcel': ('parcel', 'u32', parcel.format(limits)),
    'trim': ('trim', 'i32', trim.format(5199)),
    # one tick too many; one limit a gram too high, so one entry differs; another value beyond the table
    'encore': ('chime', 'u32', chime.format(120001)),
    'gram': ('parcel', 'u32', parcel.format([m + (m == 2500) for m in limits])),
    'beyond': ('trim', 'i32', trim.format(5000)),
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
for f in chime parcel trim; do ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e "cc2lean_$f" "$o/tables.o" -o "$o/$f.elf"; done
prove() { bin/rv2lean prove-contract "$o/$1" --elf "$o/$2.elf" --out "$o/$1/out" --limit 200 > "$o/$1.json"; }
only="$*"
want() { [ -z "$only" ] || [[ " $only " == *" $1 "* ]]; }
for case in chime parcel trim; do
  want "$case" || continue
  prove "$case" "$case" || { cat "$o/$case.json" >&2; exit 1; }
  python3 -c 'import json, sys; r = json.load(open(sys.argv[1])); assert r["label"] == "unconditional" and r["run"]["tables"] > 0, r; print(r["id"], r["seconds"], "s")' "$o/$case.json"
  python3 benchmarks/contracts/judge.py "$o/$case" "$o/$case.elf" "$o/$case/out"
done
# These fail at the end of a path, not at a limit.
for case in encore:chime gram:parcel beyond:trim; do
  want "${case%:*}" || continue
  if prove "${case%:*}" "${case#*:}"; then echo "${case%:*} was proved" >&2; exit 1; fi
  grep -q '"cause": "proof: ' "$o/${case%:*}.json"
  if grep -qE 'time limit|memory limit' "$o/${case%:*}.json"; then echo "${case%:*} ran into a limit" >&2; exit 1; fi
  echo "${case%:*} refused"
done
