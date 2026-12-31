#!/bin/bash
# prove-contract closes loops whose number of iterations is an argument, for every count, by an induction over the iterations.
# It closes none of the cases where the induction must fail: a store that skips a byte, a count that can pass the buffer,
# an index that can wrap, an exit that isn't linear in the index, a call in the body, and wrong contracts.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness RV2Lean.ContractRefute CC2Lean contract-judge
o=build/loops
rm -rf "$o"
mkdir -p "$o"
clang-19 --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -c tests/loops.c -o "$o/loops.o"
python3 - "$o" <<'PY'
import json, pathlib, sys
o = pathlib.Path(sys.argv[1])
R, W, B = 'region', 'u32', 'u8'
# folder: (function, parameters, patterns for scalars and regions before, regions after, pre, post)
cases = {
    'tail': ('tail', [R, W, W, B], '[n, k, v]', '[p]', "[p']", 'p.length == n.toNat && k.toNat ≤ n.toNat',
             "p' == p.take k.toNat ++ List.replicate (n.toNat - k.toNat) (v.setWidth 8)"),
    'raise': ('raise', [R, W], '[n]', '[p]', "[p']", 'p.length == n.toNat', "p' == p.map (· + 3)"),
    'veil': ('veil', [R, R, W], '[n]', '[a, b]', "[a', b']", 'a.length == n.toNat && b.length == n.toNat', "a' == a && b' == a.map (· ^^^ 0x5a)"),
    'parts': ('parts', [R, W, W], '[n, m]', '[p]', "[p']", 'n.toNat ≤ p.length && m.toNat ≤ n.toNat',
              "p' == List.replicate m.toNat 1 ++ List.replicate (n.toNat - m.toNat) 2 ++ p.drop n.toNat"),
    # counts of at most 60 each: too many paths together, so the run starts again with summaries
    'join': ('join', [R, W, R, W, R], '[n, m]', '[a, b, out]', "[a', b', out']", 'n.toNat ≤ 60 && m.toNat ≤ 60 && a.length == n.toNat && b.length == m.toNat && out.length == 128',
             "a' == a && b' == b && out' == splice out 0 (42 :: (a ++ b))"),
    'clip': ('clip', [R, W, W, R], '[n, k]', '[a, out]', "[a', out']", 'n.toNat ≤ 60 && k.toNat ≤ 60 && a.length == n.toNat && out.length == 62',
             "a' == a && out' == splice out 0 ([1, BitVec.ofNat 8 (min k.toNat n.toNat)] ++ a.take k.toNat)"),
    'trail': ('trail', [R, W, R], '[n]', '[a, out]', "[a', out']", 'n.toNat ≤ 100 && a.length == n.toNat && out.length == 102',
              "a' == a && out' == splice out 0 (a ++ bytes 2 n.toNat)"),
    'either': ('either', [B, R, W, R, W, R], '[s, n, m]', '[a, b, out]', "[a', b', out']", 'n.toNat ≤ 100 && m.toNat ≤ 100 && a.length == n.toNat && b.length == m.toNat && out.length == 128',
               "a' == a && b' == b && out' == splice out 0 (if s == 0 then 0 :: a else 1 :: b)"),
    'relay': ('relay', [R, W, R], '[n]', '[a, out]', "[a', out']", 'n.toNat ≤ 64 && a.length == n.toNat && out.length == 64',
              "a' == a && out' == splice out 0 (a.map (· ^^^ 1))"),
    'slots': ('slots', [R, W, R, W, R], '[n, m]', '[a, b, out]', "[a', b', out']", 'n.toNat ≤ 64 && m.toNat ≤ 64 && a.length == n.toNat && b.length == m.toNat && out.length == 128',
              "a' == a && b' == b && out' == splice out 0 (b ++ a)"),
    'knit': ('knit', [R, R, W, W, B], '[w, h, r]', '[row, chart]', "[row', chart']", 'w.toNat ≤ 56 && h.toNat ≤ 40 && chart.length == w.toNat && row.length == 100',
             "chart' == List.replicate w.toNat 0 && row' == splice row 0 (0x7e :: ((if r == 0 then List.replicate w.toNat 0x11 else chart.map (· ||| 0x80)) ++ List.replicate h.toNat 0x33))"),
    'gate': ('gate', [B, R, W, R], '[on, n]', '[a, out]', "[a', out']", 'a.length == n.toNat && n.toNat ≤ out.length',
             "a' == a && o.ret == (if on == 0 then 0 else 1) && out' == if on == 0 then out else splice out 0 a"),
    'even': ('even', [R, R], '[]', '[s, out]', "[s', out']", 's.idxOf 0 + 1 == s.length && s.length ≤ out.length && s.length ≤ 1000',
             "s' == s && o.ret.toNat + 1 == s.length && out' == splice out 0 (s.dropLast.map (· &&& 0xfe))"),
    'tape': ('tape', [R, R], '[]', '[s, strip]', "[s', strip']", 's.idxOf 0 + 1 == s.length && s.length ≤ 40 && strip.length == 90',
             "s' == s && strip' == s.dropLast.map (· ^^^ 0x40) ++ List.replicate (91 - s.length) 0x2e"),
    'badge': ('badge', [R, R], '[]', '[s, out]', "[s', out']", 's.idxOf 0 + 1 == s.length && s.length ≤ 200 && out.length == 210',
              "s' == s && o.ret == (if 8 ≤ s.length then 1 else 0) && out' == splice out 0 (if 8 ≤ s.length then s.dropLast.map (· ^^^ 0x15) ++ [0x21] else List.replicate 10 0x3f)"),
    # controls with nested conditionals at the end of a path
    'pennant': ('pennant', [R, W, W, W, B], '[t, m, l, d]', '[p]', "[p']", 't.toNat ≤ m.toNat && m.toNat ≤ l.toNat && l.toNat ≤ p.length',
                "p' == List.replicate t.toNat 0x52 ++ List.replicate (m.toNat - t.toNat) (if d == 0 then 0x24 else 0x61) ++ List.replicate (l.toNat - m.toNat) 0x47 ++ p.drop l.toNat"),
    'blind': ('blind', [R, R, W, W], '[n, d]', '[v, p]', "[v', p']", 'v.length == n.toNat && n.toNat ≤ p.length && d.toNat ≤ n.toNat',
              "v' == v && p' == List.replicate d.toNat 0x77 ++ (v.map (· ^^^ 0x0c)).drop d.toNat ++ p.drop n.toNat"),
    'cross': ('join', [R, W, R, W, R], '[n, m]', '[a, b, out]', "[a', b', out']", 'n.toNat ≤ 60 && m.toNat ≤ 60 && a.length == n.toNat && b.length == m.toNat && out.length == 128',
             "a' == a && b' == b && out' == splice out 0 (42 :: (b ++ a))"),
    # another value; a byte before the first one that the loop sets; a buffer that may be one byte too short
    'value': ('tail', [R, W, W, B], '[n, k, v]', '[p]', "[p']", 'p.length == n.toNat && k.toNat ≤ n.toNat',
              "p' == p.take k.toNat ++ List.replicate (n.toNat - k.toNat) (v.setWidth 8 + 1)"),
    'early': ('tail', [R, W, W, B], '[n, k, v]', '[p]', "[p']", 'p.length == n.toNat && k.toNat ≤ n.toNat',
              "p' == p.take (k.toNat - 1) ++ List.replicate (n.toNat - (k.toNat - 1)) (v.setWidth 8)"),
    'over': ('raise', [R, W], '[n]', '[p]', "[p']", 'n.toNat ≤ p.length + 1', "p' == p.map (· + 3)"),
    # no 0 is promised in the text; the text starts one byte earlier than the contract says
    'endless': ('even', [R, R], '[]', '[s, out]', "[s', out']", 's.length ≤ out.length && s.length ≤ 1000', "s' == s"),
    'shift': ('tape', [R, R], '[]', '[s, strip]', "[s', strip']", 's.idxOf 0 + 1 == s.length && s.length ≤ 40 && strip.length == 90',
              "s' == s && strip' == 0x2e :: (s.dropLast.map (· ^^^ 0x40) ++ List.replicate (90 - s.length) 0x2e)"),
    # the store skips every second byte; the index passes an odd count
    'comb': ('comb', [R, W], '[n]', '[p]', "[p']", 'p.length == n.toNat && n.toNat < 2^20', "p' == List.replicate n.toNat 9"),
    'leap': ('leap', [R, W], '[n]', '[p]', "[p']", 'n.toNat ≤ p.length', "p'.length == p.length"),
    # true contracts that no summary covers, and far too many iterations to unroll
    'root': ('root', [R, W], '[n]', '[p]', "[p']", 'p.length == 65536', "p'.length == p.length"),
    'each': ('each', [R, W], '[n]', '[p]', "[p']", 'p.length == n.toNat', "p' == p.map (2 * ·)"),
}
for case, (f, kinds, sc, rg, rg2, pre, post) in cases.items():
    d = o / case
    d.mkdir()
    (d / 'contract.json').write_text(json.dumps({'id': f, 'params': [{'name': f'a{i}', 'kind': k} for i, k in enumerate(kinds)], 'returns': 'u32' if f in ('gate', 'even', 'badge') else 'void'}))
    (d / 'Contract.lean').write_text(f'''import CC2Lean
open CC2Lean
namespace {f}
def pre (i : In) : Bool := match i.scalars, i.regions with
  | {sc}, {rg} => {pre}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | {sc}, {rg}, {rg2} => {post}
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
end {f}
''')
# an input for the witness, where the plain guesses of the tool don't have `pre`
for case, scalars, regions in (('join', [2, 1], [b'ab', b'c', bytes(128)]), ('cross', [2, 1], [b'ab', b'c', bytes(128)]), ('clip', [3, 2], [b'abc', bytes(62)]),
                              ('trail', [3], [b'abc', bytes(102)]), ('either', [1, 2, 1], [b'ab', b'c', bytes(128)]), ('relay', [2], [b'ab', bytes(64)]),
                              ('slots', [2, 1], [b'ab', b'c', bytes(128)]), ('knit', [2, 1, 1], [bytes(100), b'ab']), ('gate', [1, 2], [b'ab', bytes(100)]), ('even', [], [b'ab\0', bytes(5)]), ('tape', [], [b'ab\0', bytes(90)]), ('shift', [], [b'ab\0', bytes(90)]), ('badge', [], [b'ab\0', bytes(210)])):
    (o / f'{case}.bin').write_bytes(b''.join(v.to_bytes(8, 'little') for v in scalars) + b''.join(len(r).to_bytes(4, 'little') + r for r in regions))
(o / 'cases').write_text('\n'.join(f'{c} {v[0]}' for c, v in cases.items()) + '\n')
PY
prove() {
  f=$(awk -v c="$1" '$1 == c {print $2}' "$o/cases")
  [ -f "$o/$f.elf" ] || ld.lld-19 --no-relax -m elf32lriscv -Ttext=0x20000 -e "cc2lean_$f" "$o/loops.o" -o "$o/$f.elf"
  bin/rv2lean prove-contract "$o/$1" --elf "$o/$f.elf" --out "$o/$1/out" --limit 200 --steps "${2:-3000}" $([ ! -f "$o/$1.bin" ] || echo "--samples $o/$1.bin") > "$o/$1.json"
}
# `loops` counts the summaries that a run used.
used() { python3 -c 'import json, sys; r = json.load(open(sys.argv[1])); print((r.get("run") or r.get("probe") or {}).get("loops", 0))' "$o/$1.json"; }
only="$*"
want() { [ -z "$only" ] || [[ " $only " == *" $1 "* ]]; }
for case in tail raise veil parts join clip trail either relay slots knit gate even tape badge pennant blind; do
  want "$case" || continue
  prove "$case" || { cat "$o/$case.json" >&2; exit 1; }
  [ "$(used "$case")" -gt 0 ]
  f=$(awk -v c="$case" '$1 == c {print $2}' "$o/cases")
  python3 benchmarks/contracts/judge.py "$o/$case" "$o/$f.elf" "$o/$case/out"
done
for case in value early over comb leap root each cross endless shift; do
  want "$case" || continue
  if prove "$case"; then echo "$case was proved" >&2; exit 1; fi
  grep -q '"label": "inconclusive"' "$o/$case.json"
  python3 -c 'import json, sys; r = json.load(open(sys.argv[1])); print(sys.argv[2], "refused:", r["cause"][:200])' "$o/$case.json" "$case"
done
# These fail because no proof was found, not at a limit of time or memory. The wrong contracts fail with a summary in use.
for case in value early over leap cross endless shift; do
  want "$case" || continue
  if grep -qE 'time limit|memory limit' "$o/$case.json"; then echo "$case ran into a limit" >&2; exit 1; fi
done
for case in value early cross shift; do
  want "$case" || continue
  [ "$(used "$case")" -gt 0 ]
  grep -q '"cause": "proof: ' "$o/$case.json"
done
for case in over leap endless; do
  want "$case" || continue
  grep -q 'region 0 may be shorter than' "$o/$case.json"
done
for case in root each comb; do
  want "$case" || continue
  [ "$(used "$case")" -eq 0 ]
done
