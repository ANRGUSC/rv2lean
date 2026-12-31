#!/bin/bash
# prove-contract closes a loop that repeats a computation on its own result until the data lets it go, when the contract bounds
# the number of rounds. It closes none of the wrong contracts: another result, a bound that is too small, another round count.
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
piece = '''import CC2Lean
open CC2Lean
namespace piece
def step (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
/-- The first of the next `n` states whose top three bits are below six. -/
def roll : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, s => if step s / 2 ^ 61 < 6 then some (step s) else roll n (step s)
def names : List Nat := [75, 81, 82, 66, 78, 80]
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [st] => st.length == 8 && (roll PRE (le (slice st 0 8))).isSome
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [st], [st'] => match roll POST (le (slice st 0 8)) with
      | some s => o.ret.toNat == names.getD (s / 2 ^ 61) 0 + EXTRA && st' == bytes 8 s
      | none => false
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
end piece
'''
# folder: (function, text, parameters, result)
cases = {
    'piece': ('piece', piece.replace('PRE', '5').replace('POST', '5').replace('EXTRA', '0'), ['region'], 'u32'),
    # another letter; a bound in `post` below the bound of `pre`; a round too many in the state
    'letter': ('piece', piece.replace('PRE', '5').replace('POST', '5').replace('EXTRA', '1'), ['region'], 'u32'),
    'bound': ('piece', piece.replace('PRE', '5').replace('POST', '4').replace('EXTRA', '0'), ['region'], 'u32'),
    'count': ('piece', piece.replace('PRE', '5').replace('POST', '5').replace('EXTRA', '0').replace("bytes 8 s", "bytes 8 (step s)"), ['region'], 'u32'),
}
for case, (f, text, kinds, ret) in cases.items():
    d = o / case
    d.mkdir()
    (d / 'contract.json').write_text(json.dumps({'id': f, 'params': [{'name': f'a{i}', 'kind': k} for i, k in enumerate(kinds)], 'returns': ret}))
    (d / 'Contract.lean').write_text(text)
(o / 'cases').write_text('\n'.join(f'{c} {v[0]}' for c, v in cases.items()) + '\n')
PY
prove() {
  f=$(awk -v c="$1" '$1 == c {print $2}' "$o/cases")
  [ -f "$o/$f.elf" ] || ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e "cc2lean_$f" "$o/rounds.o" -o "$o/$f.elf"
  bin/rv2lean prove-contract "$o/$1" --elf "$o/$f.elf" --out "$o/$1/out" --limit "${LIMIT:-280}" > "$o/$1.json"
}
# `named` counts the names that the run gave at the heads of loops.
used() { python3 -c 'import json, sys; r = json.load(open(sys.argv[1])); print((r.get("run") or r.get("probe") or {}).get("named", 0))' "$o/$1.json"; }
only="$*"
want() { [ -z "$only" ] || [[ " $only " == *" $1 "* ]]; }
for case in piece; do
  want "$case" || continue
  prove "$case" || { cat "$o/$case.json" >&2; exit 1; }
  [ "$(used "$case")" -gt 0 ]
  f=$(awk -v c="$case" '$1 == c {print $2}' "$o/cases")
  python3 benchmarks/contracts/judge.py "$o/$case" "$o/$f.elf" "$o/$case/out"
done
for case in letter bound count; do
  want "$case" || continue
  if prove "$case"; then echo "$case was proved" >&2; exit 1; fi
  grep -q '"label": "inconclusive"' "$o/$case.json"
done
echo "rounds: ok"
