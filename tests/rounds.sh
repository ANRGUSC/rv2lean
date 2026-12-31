#!/bin/bash
# prove-contract closes loops that go on until their own results let them go, when the contract bounds the number of rounds, and none of the
# contracts that differ from the code. Two controls have a loop with a branch over one instruction and prove without the run by rounds.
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
decay = """/-- What is left after a week. -/
def week (a : Nat) : Nat := a * KEPT / 2 ^ 32
/-- Three weeks are enough. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a], [] => week (week (week a.toNat)) < 2 ^ 40
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [a], [] => o.ret.toNat == (if a.toNat < 2 ^ LIMIT then a.toNat else
      if week a.toNat < 2 ^ LIMIT then week a.toNat else
      if week (week a.toNat) < 2 ^ LIMIT then week (week a.toNat) else LAST)
  | _, _ => false
"""
high = """def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [r] => r.length == COUNT
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [r], [r'] => r' == r && o.ret.toNat == r.foldl (fun m b => max m b.toNat) 0
  | _, _ => false
"""
three = 'week (week (week a.toNat))'
d = lambda kept=3006477107, limit=40, last=three: decay.replace('KEPT', str(kept)).replace('LIMIT', str(limit)).replace('LAST', last)
# folder: (function, text, parameters, result)
cases = {
    'decay': ('decay', d(), ['u64'], 'u64'),
    'crest': ('crest', high.replace('COUNT', '4'), ['region'], 'u32'),
    'ridge': ('ridge', high.replace('COUNT', '8'), ['region'], 'u32'),
    # another part that stays; another limit; a week too few in the last case
    'part': ('decay', d(kept=3006477108), ['u64'], 'u64'),
    'limit': ('decay', d(limit=39), ['u64'], 'u64'),
    'short': ('decay', d(last='week (week a.toNat)'), ['u64'], 'u64'),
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
for case in decay crest ridge; do
  want "$case" || continue
  prove "$case" || { cat "$o/$case.json" >&2; exit 1; }
  if [ $case = decay ]; then [ "$(named "$case")" -gt 0 ]; fi
  f=$(awk -v c="$case" '$1 == c {print $2}' "$o/cases")
  python3 benchmarks/contracts/judge.py "$o/$case" "$o/$f.elf" "$o/$case/out"
done
for case in part limit short; do
  want "$case" || continue
  if prove "$case"; then echo "$case was proved" >&2; exit 1; fi
  # an end of a path stays open: not a limit, not an error of the tool
  grep -q '"label": "inconclusive"' "$o/$case.json"
  grep -q '"cause": "proof.*\(leaf at end of path\|contract_\)' "$o/$case.json" || { cat "$o/$case.json" >&2; exit 1; }
done
echo "rounds: ok"
