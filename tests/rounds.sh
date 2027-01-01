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
def rounds(state, step, done, more_args, start, before, bound, claim, late=None, more='', small=()):
    """`stops` and `final` with a step and an exit test: the exit test holds after at most `bound` steps, and the claim is about the first
    state where it does. `late` is the bound that `pre` has instead, and `small` are the arguments of 32 bits."""
    c = 'c ' if more_args else ''
    more = more + ''.join(f'{v}.toNat < 2 ^ 32 && ' for v in small)
    params = f'({more_args}) ' if more_args else ''
    return f"""def step {params}({state}) := {step}
def done {params}({state}) : Bool := {done}
def stops {params}: Nat → {before} → Bool
  | 0, s => done {c}s
  | n + 1, s => done {c}s || stops {c}n (step {c}s)
def final {params}: Nat → {before} → {before}
  | 0, s => s
  | n + 1, s => if done {c}s then s else final {c}n (step {c}s)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | {start[0]} => {more}stops {start[1]}{late or bound} {start[2]}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions{claim[0]} with
  | {start[0]}{claim[1]} => let f := final {start[1]}{bound} {start[2]}; {claim[2]}
  | _, _{claim[3]} => false
"""
W, L = '2 ^ 32', '2 ^ 64'
two, one = 'Nat × Nat', 'Nat'
ret = lambda x: ('', '', f'o.ret.toNat == {x}', '')
tile = lambda late=None: rounds('s : Nat × Nat', 'if s.1 > s.2 then (s.1 - s.2, s.2) else (s.1, s.2 - s.1)', 's.1 == s.2', '',
    ('[x, y], []', '', '(x.toNat, y.toNat)'), two, 10, ret('f.1'), late, small='xy')
scarf = rounds('s : Nat', f'(2 * s % {L}) ^^^ (s / 2)', 's % 2 == 1 || s / 2 ^ 63 == 1', '', ('[x], []', '', 'x.toNat'), one, 9, ret('f'))
pond = lambda result: rounds('s : Nat × Nat', f'((s.1 - s.1 / 8 + c) % {L}, (s.2 + 1) % {W})', 's.1 < 5000000000', 'c : Nat',
    ('[x, r], [d]', 'r.toNat ', '(x.toNat, le d)'), two, 6, (', o.regions', ", [d']", result, ', _'), more='d.length == 4 && ', small='r')
now = "o.ret.toNat == f.1 && d' == bytes 4 f.2"
next_ = "let g := step r.toNat f; o.ret.toNat == g.1 && d' == bytes 4 g.2"
ball = lambda late=None: rounds('s : Nat × Nat', f'((s.1 + s.2 + ({W} - 10)) % {W}, (s.2 + ({W} - 10)) % {W})', '2 ^ 31 ≤ s.1', '',
    ('[x, y], []', '', '(x.toNat, y.toNat)'), two, 7, ret('f.2'), late, small='xy')
echo = lambda count='f.2': rounds('s : Nat × Nat', f'(s.1 * c.1 % {W} / 256, s.2 + 1)', 's.1 < c.2', 'c : Nat × Nat',
    ('[x, g, l], []', '(g.toNat, l.toNat) ', '(x.toNat, 0)'), two, 5, ret(count), small='xgl')
peel = rounds('s : Nat', 's / 2', 's % 2 == 0', '', ('[x], []', '', '(x.toNat)'), one, 2, ret('f'), small='x')
coins = rounds('s : Nat', f'(s + 5) % {W}', 'c ≤ s', 'c : Nat', ('[x, p], []', 'p.toNat ', '(x.toNat)'), one, 3, ret('f'), small='xp')
high = """def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [r] => r.length == COUNT
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [r], [r'] => r' == r && o.ret.toNat == r.foldl (fun m b => max m b.toNat) 0
  | _, _ => false
"""
# folder: (function, text, parameters, result)
cases = {
    'tile_square': ('tile_square', tile(), ['u32', 'u32'], 'u32'),
    'scarf_rows': ('scarf_rows', scarf, ['u64'], 'u64'),
    'pond_days': ('pond_days', pond(now), ['u64', 'u32', 'region'], 'u64'),
    'ball_drop': ('ball_drop', ball(), ['u32', 'u32'], 'u32'),
    'echo_count': ('echo_count', echo(), ['u32', 'u32', 'u32'], 'u32'),
    'ctl_peel': ('ctl_peel', peel, ['u32'], 'u32'),
    'ctl_coins': ('ctl_coins', coins, ['u32', 'u32'], 'u32'),
    'crest': ('crest', high.replace('COUNT', '4'), ['region'], 'u32'),
    'ridge': ('ridge', high.replace('COUNT', '8'), ['region'], 'u32'),
    # a round more than `post` looks at; a count one too high; again a round more, and the state one round too late
    'wrong_ball_bound': ('ball_drop', ball(late=8), ['u32', 'u32'], 'u32'),
    'wrong_echo': ('echo_count', echo('f.2 + 1'), ['u32', 'u32', 'u32'], 'u32'),
    'wrong_tile_bound': ('tile_square', tile(late=11), ['u32', 'u32'], 'u32'),
    'wrong_pond_late': ('pond_days', pond(next_), ['u64', 'u32', 'region'], 'u64'),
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
for case in scarf_rows ball_drop echo_count ctl_peel crest ridge; do
  want "$case" || continue
  prove "$case" || { cat "$o/$case.json" >&2; exit 1; }
  case $case in ball_drop|echo_count|scarf_rows) [ "$(named "$case")" -gt 0 ] ;; esac
  f=$(awk -v c="$case" '$1 == c {print $2}' "$o/cases")
  python3 benchmarks/contracts/judge.py "$o/$case" "$o/$f.elf" "$o/$case/out"
done
for case in wrong_ball_bound wrong_echo; do
  want "$case" || continue
  if LIMIT=200 prove "$case"; then echo "$case was proved" >&2; exit 1; fi
  # by rounds an end of a path stays open, which is another thing than a limit
  python3 -c 'import json, sys; r = json.load(open(sys.argv[1])); assert r["label"] == "inconclusive" and "leaf at end of path" in r["rounds"], r' "$o/$case.json"
done
# Open: work on both sides of a branch, a counter in memory, a count that no premise bounds for the old way; and two wrong contracts of these.
# If one of the first three proves one day, it moves up.
for case in tile_square pond_days ctl_coins wrong_tile_bound wrong_pond_late; do
  want "$case" || continue
  if LIMIT=40 prove "$case"; then echo "$case was proved" >&2; exit 1; fi
  grep -q '"label": "inconclusive"' "$o/$case.json"
done
# the way back: with no time for the old dry run and none for the run by rounds, the old way still has the rest and proves
if want back; then
  ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e cc2lean_crest "$o/rounds.o" -o "$o/crest.elf"
  python3 - "$o" <<'PY'
import sys
sys.path[:0] = ['tools']
import contract
contract.OLD_WAY = contract.ROUNDS = 0.1
o = sys.argv[1]
row = contract.prove(f'{o}/crest', f'{o}/crest.elf', f'{o}/back')
assert row['label'] == 'unconditional' and row['rounds'] == 'time limit', row
PY
fi
echo "rounds: ok"
