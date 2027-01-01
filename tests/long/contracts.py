#!/usr/bin/env python3
"""Contracts for the functions in this folder: contracts.py OUT CASE... writes OUT/CASE/{contract.json, Contract.lean, samples.bin}.

The C files and the contracts in words were written by an agent that saw only a description of the shapes. Each contract here is a translation of its words.
One clause has no place in a contract of this tool, which speaks about the caller's regions: what the static buffers of lighthouse_sweep and loom_weave hold at the end."""
import json, pathlib, struct, sys

B = 'BitVec.ofNat 8'
FILL = '(List.range {0}.toNat).map (fun i => BitVec.ofNat 8 ({1})) ++ {2}.drop {0}.toNat'
CHART = '''def chart (next : Nat → Nat → Nat → Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | p, x :: xs => let ys := x :: xs
      let first := next p x (ys.getD 1 x)
      (List.range ys.length).map fun j => if j + 1 < ys.length then next p (ys.getD j 0) (ys.getD (j + 1) 0) else next p (ys.getD j 0) first
def passes (next : Nat → Nat → Nat → Nat) (n : Nat) (start : List Nat) : List Nat := (List.range n).foldl (fun xs p => chart next p xs) start
'''
# name: result, parameters (s word, r region), pre, definitions, conditions, sample (scalars, region sizes)
CASES = {
    'lighthouse_sweep': ('void', 'r out|s n|s phase|s beacon', 'n.toNat ≤ 300 && out.length == n.toNat + 1', '',
        [f"out' == (List.range n.toNat).map (fun i => {B} ((phase.toNat + 3 * i) % 256 ^^^ 90)) ++ [{B} (beacon.toNat % 256 ^^^ 90)]"], ([2, 7, 1], [3])),
    'loom_weave': ('u32', 'r pattern|r cloth|s n|s selvedge', '1 ≤ n.toNat && n.toNat ≤ 280 && pattern.length == n.toNat && cloth.length == n.toNat + 1', '',
        ['o.ret.toNat == n.toNat + 1', "pattern' == pattern",
         f"cloth' == (List.range n.toNat).map (fun i => {B} (((pattern.getD i 0).toNat + i) % 256 / 2 + 9)) ++ [{B} (selvedge.toNat % 256 / 2 + 9)]"], ([2, 5], [2, 3])),
    'ski_lift': ('u32', 'r ticket|r chairs|s count|s kind', 'count.toNat ≤ 300 && kind.toNat ≤ 3 && ticket.length == 2 && chairs.length == count.toNat + 1', '',
        ['o.ret.toNat == count.toNat', f"ticket' == [{B} (4 * count.toNat + kind.toNat), {B} ((4 * count.toNat + kind.toNat) / 256)]",
         f"chairs' == [238] ++ (List.range count.toNat).map (fun i => if kind.toNat = KIND then {B} (2 * i + 1) else {B} (200 + 256 - i % 256))"], ([2, 1], [2, 3])),
    'bell_tower': ('u32', 'r card|r peal|s strokes|s kind|s tone', 'strokes.toNat ≤ 290 && kind.toNat ≤ 7 && card.length == 4 && peal.length == strokes.toNat', '',
        ['o.ret.toNat == kind.toNat', f"card' == (List.range 4).map (fun k => {B} ((8 * strokes.toNat + kind.toNat) / 256 ^ k))",
         f"peal' == (List.range strokes.toNat).map (fun i => if kind.toNat = 5 then {B} (tone.toNat ^^^ i) else {B} (tone.toNat + 4 * i))"], ([2, 5, 9], [4, 2])),
    'bakery_oven': ('u32', 'r rack|r oven|s n|s m|s dough', 'n.toNat ≤ m.toNat && m.toNat ≤ 40 && rack.length == m.toNat && oven.length == 64',
        'def bake (x j : Nat) : Nat := (List.range 8).foldl (fun t p => (5 * t + p + j) % 256) x\n',
        ['o.ret.toNat == m.toNat - n.toNat', "rack' == " + FILL.format('n', 'dough.toNat', 'rack'), f"oven' == (List.range 64).map (fun j => {B} (bake (oven.getD j 0).toNat j))"], ([1, 2, 3], [2, 64])),
    'seed_bank': ('u32', 'r drawers|r chart|s n|s m', 'n.toNat ≤ m.toNat && m.toNat ≤ 32 && drawers.length == m.toNat && chart.length == 64',
        CHART + 'def climate : List Nat := passes (fun p x y => x ^^^ (y / 2 + p) % 256) 7 ((List.range 64).map fun j => (7 * j + 3) % 256)\n',
        ['o.ret.toNat == (if n.toNat = m.toNat then 1 else 0)', "drawers' == " + FILL.format('n', 'SEED', 'drawers'), f"chart' == climate.map (fun v => {B} v)"], ([1, 2], [2, 64])),
    'tram_battery': ('u32', 'r table|s n|s charge', 'n.toNat ≤ 40 && table.length == 64',
        'def drive (c : Nat) : Nat → Nat\n  | 0 => c\n  | n + 1 => let d := drive c n; (d - d / 16 + 37) % 2 ^ 32\ndef plan (x j : Nat) : Nat := (List.range 8).foldl (fun t p => (3 * t + 2 * p + j) % 256) x\n',
        ['o.ret.toNat == drive charge.toNat n.toNat', f"table' == (List.range 64).map (fun j => {B} (plan (table.getD j 0).toNat j))"], ([1, 3], [64])),
    'beehive_honey': ('u32', 'r comb|s n|s honey|s nectar', 'comb.length == 64',
        CHART + 'def cells : List Nat := passes (fun p x y => (x + (y ^^^ p)) % 256) 7 ((List.range 64).map fun j => (11 * j + 6) % 256)\n'
        'def days (h k : Nat) : Nat → Nat\n  | 0 => h\n  | n + 1 => let g := days h k n; (g / 2 + (g ^^^ k)) % 2 ^ 32\n',
        ['o.ret.toNat == days honey.toNat nectar.toNat (min n.toNat 32)', f"comb' == cells.map (fun v => {B} v)"], ([1, 3, 4], [64])),
}
VALUES = {'KIND': ('1', '2'), 'SEED': ('165', '164')}       # the right value and that of the wrong contract


def write(out, case):
    name = case.removesuffix('_wrong')
    ret, params, pre, defs, conds, (scalars, sizes) = CASES[name]
    conds = list(conds)
    for k, v in VALUES.items():
        conds = [c.replace(k, v[case != name]) for c in conds]
    if case == 'lighthouse_sweep_wrong':    # one round too many
        conds = [f"out' == (List.range (n.toNat + 1)).map (fun i => {B} ((phase.toNat + 3 * i) % 256 ^^^ 90))"]
    P = [p.split() for p in params.split('|')]
    S, R = ([x for t, x in P if t == k] for k in 'sr')
    words = [f'{x}.toNat < 2 ^ 32' for x in S if f'{x}.toNat ≤' not in pre]
    d = pathlib.Path(out) / case
    d.mkdir(parents=True, exist_ok=True)
    (d / 'contract.json').write_text(json.dumps({'id': name, 'params': [{'name': x, 'kind': 'u32' if t == 's' else 'region'} for t, x in P], 'returns': ret}))
    (d / 'Contract.lean').write_text(f'''import CC2Lean
open CC2Lean
namespace {name}
{defs}def pre (i : In) : Bool := match i.scalars, i.regions with
  | [{', '.join(S)}], [{', '.join(R)}] => {' && '.join([*words, pre])}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [{', '.join(S)}], [{', '.join(R)}], [{', '.join(x + "'" for x in R)}] => {' && '.join(conds)}
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
end {name}
''')
    (d / 'samples.bin').write_bytes(b''.join(struct.pack('<Q', v) for v in scalars) + b''.join(struct.pack('<I', n) + bytes(n) for n in sizes))


if __name__ == '__main__':
    for c in sys.argv[2:]:
        write(sys.argv[1], c)
