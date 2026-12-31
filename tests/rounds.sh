#!/bin/bash
# prove-contract closes loops that go on until their own results let them go, when the contract bounds the number of rounds, and none of the
# contracts that differ from the code. Three controls have a loop with a branch over one instruction and prove without the run by rounds.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge
o=build/rounds
rm -rf "$o"
mkdir -p "$o"
clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -c tests/rounds.c -o "$o/rounds.o"
python3 - "$o" <<'PY'
import json, pathlib, sys
o = pathlib.Path(sys.argv[1])
word = 'def w (x : BitVec 64) : Nat := x.toNat % 2 ^ 32\n'
basin = word + """/-- The level after one more hour. -/
def drained (l : Nat) : Nat := l - (l / 8 + LEAK)
/-- The first level of at most 40,000 litres, if the basin gets there within `h` hours. -/
def low : Nat → Nat → Option Nat
  | 0, l => if l ≤ 40000 then some l else none
  | h + 1, l => if l ≤ 40000 then some l else low h (drained l)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [l], [] => (low HOURS (w l)).isSome
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [l], [] => low 5 (w l) == some o.ret.toNat
  | _, _ => false
"""
kiln = word + """def warmed (t : Nat) : Nat := let u := t + t / 32; if u < VALVE then u else u / 2 + 300000000
def ready (t : Nat) : Bool := 1200000000 ≤ t && t < 1300000000
def waits : List Nat → Nat → Option Nat
  | [], _ => none
  | _ :: more, t => if ready t then some t else waits more (warmed t)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [t], [] => w t < 2000000000 && (waits [1, 2, 3, 4, 5, 6] (w t)).isSome
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [t], [] => waits [1, 2, 3, 4, 5, 6] (w t) == some o.ret.toNat
  | _, _ => false
"""
high = """def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [r] => r.length == COUNT
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [r], [r'] => r' == r && o.ret.toNat == r.foldl (fun m b => max m b.toNat) 0
  | _, _ => false
"""
clamp = """def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, t], [p, q] => p.length == n.toNat && q.length == n.toNat && n.toNat < 2 ^ 31 && t.toNat < 256
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [_, t], [p, _], [p', q'] => p' == p && q' == p.map fun b => if b.toNat ≤ t.toNat then b else t.setWidth 8
  | _, _, _ => false
"""
b = lambda hours='5', leak='900': basin.replace('HOURS', hours).replace('LEAK', leak)
# folder: (function, text, parameters, result)
cases = {
    'basin': ('basin', b(), ['u32'], 'u32'),
    'kiln': ('kiln', kiln.replace('VALVE', '2000000000'), ['u32'], 'u32'),
    'crest': ('crest', high.replace('COUNT', '4'), ['region'], 'u32'),
    'ridge': ('ridge', high.replace('COUNT', '7'), ['region'], 'u32'),
    'clamp': ('clamp', clamp, ['region', 'region', 'u32', 'u8'], 'void'),
    # one hour more than `post` looks at; another leak; a valve that opens one step later
    'later': ('basin', b(hours='6'), ['u32'], 'u32'),
    'leak': ('basin', b(leak='901'), ['u32'], 'u32'),
    'valve': ('kiln', kiln.replace('VALVE', '2000000001'), ['u32'], 'u32'),
}
for case, (f, text, kinds, ret) in cases.items():
    d = o / case
    d.mkdir()
    (d / 'contract.json').write_text(json.dumps({'id': f, 'params': [{'name': f'a{i}', 'kind': k} for i, k in enumerate(kinds)], 'returns': ret}))
    (d / 'Contract.lean').write_text(f'import CC2Lean\nopen CC2Lean\nnamespace {f}\n{text}def contract : Contract := ⟨pre, post⟩\nend {f}\n')
(o / 'cases').write_text('\n'.join(f'{c} {v[0]}' for c, v in cases.items()) + '\n')
PY
prove() {
  f=$(awk -v c="$1" '$1 == c {print $2}' "$o/cases")
  [ -f "$o/$f.elf" ] || ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e "cc2lean_$f" "$o/rounds.o" -o "$o/$f.elf"
  bin/rv2lean prove-contract "$o/$1" --elf "$o/$f.elf" --out "$o/$1/out" --limit "${LIMIT:-200}" > "$o/$1.json"
}
# `named` counts the names that a run by rounds gave at the heads of loops.
named() { python3 -c 'import json, sys; print((json.load(open(sys.argv[1])).get("run") or {}).get("named", 0))' "$o/$1.json"; }
only="$*"
want() { [ -z "$only" ] || [[ " $only " == *" $1 "* ]]; }
for case in basin kiln crest ridge clamp; do
  want "$case" || continue
  prove "$case" || { cat "$o/$case.json" >&2; exit 1; }
  case $case in basin|kiln) [ "$(named "$case")" -gt 0 ] ;; esac
  f=$(awk -v c="$case" '$1 == c {print $2}' "$o/cases")
  python3 benchmarks/contracts/judge.py "$o/$case" "$o/$f.elf" "$o/$case/out"
done
for case in later leak valve; do
  want "$case" || continue
  if prove "$case"; then echo "$case was proved" >&2; exit 1; fi
  grep -q '"label": "inconclusive"' "$o/$case.json"
done
echo "rounds: ok"
