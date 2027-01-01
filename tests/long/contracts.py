#!/usr/bin/env python3
"""Contracts for the functions in this folder: contracts.py OUT CASE... writes OUT/CASE/{contract.json, Contract.lean, samples.bin}.

Except for held.c, the C files and the contracts in words were written by an agent that saw only a description of the shapes. Each contract here is a translation of its words.
One clause has no place in a contract of this tool, which speaks about the caller's regions: what the static buffers of lighthouse_sweep and loom_weave hold at the end."""
import json, pathlib, struct, sys

B = 'BitVec.ofNat 8'
FILL = '(List.range {0}.toNat).map (fun i => BitVec.ofNat 8 ({1})) ++ {2}.drop {0}.toNat'


def grown(n, x=7):
    for _ in range(n):
        x = (5 * x + 1) % 2 ** 32
    return x


# name: result, parameters (s word, b byte, r region), pre, definitions, conditions, sample (scalars, region sizes)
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
        'def climate : List Nat := [3, 19, 20, 53, 57, 39, 60, 42, 1, 35, 3, 124, 25, 99, 23, 97, 45, 105, 4, 244, 250, 199, 232, 254, 247, 197, 15, 153, 180, 171, 151, 134, 187, 131, 74, 143, 243, 18, 11, 6, 52, 50, 47, 46, 54, 13, 114, 25, 114, 116, 39, 50, 83, 127, 58, 239, 250, 202, 237, 254, 245, 236, 215, 176]\n',
        ['o.ret.toNat == (if n.toNat = m.toNat then 1 else 0)', "drawers' == " + FILL.format('n', 'SEED', 'drawers'), f"chart' == climate.map (fun v => {B} v)"], ([1, 2], [2, 64])),
    'tram_battery': ('u32', 'r table|s n|s charge', 'n.toNat ≤ 40 && table.length == 64',
        'def drive (c : Nat) : Nat → Nat\n  | 0 => c\n  | n + 1 => let d := drive c n; (d - d / 16 + 37) % 2 ^ 32\ndef plan (x j : Nat) : Nat := (List.range 8).foldl (fun t p => (3 * t + 2 * p + j) % 256) x\n',
        ['o.ret.toNat == drive charge.toNat n.toNat', f"table' == (List.range 64).map (fun j => {B} (plan (table.getD j 0).toNat j))"], ([1, 3], [64])),
    'beehive_honey': ('u32', 'r comb|s n|s honey|s nectar', 'comb.length == 64',
        'def cells : List Nat := [56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 184, 56, 243, 176, 64, 11, 63, 170, 166]\n'
        'def days (h k : Nat) : Nat → Nat\n  | 0 => h\n  | n + 1 => let g := days h k n; (g / 2 + (g ^^^ k)) % 2 ^ 32\n',
        ['o.ret.toNat == days honey.toNat nectar.toNat (min n.toNat 32)', f"comb' == cells.map (fun v => {B} v)"], ([1, 3, 4], [64])),
    'kettle_chime': ('u32', 'r cups|s n', 'n.toNat ≤ 37 && cups.length == n.toNat', '',
        ['o.ret.toNat == CHIME', f"cups' == List.replicate n.toNat ({B} 60)"], ([2], [2])),
    'turnstile_tally': ('u32', 'r gates|r tally|s n', 'n.toNat ≤ 40 && gates.length == n.toNat && tally.length == 4', '',
        ['o.ret.toNat == n.toNat', f"gates' == (List.range n.toNat).map (fun i => {B} (GATE))", "tally' == [72, 101, 170, 184]"], ([2], [2, 4])),
    'kiln_glaze': ('u32', 'r tiles|r stamp|s n|s tint', 'n.toNat ≤ 33 && tiles.length == n.toNat && stamp.length == 1', '',
        ['o.ret.toNat == n.toNat', f"tiles' == (List.range n.toNat).map (fun i => {B} (tint.toNat + i))", "stamp' == [251]"], ([2, 5], [2, 1])),
    'kettle_chime_m': ('u32', 'r cups|s n|s m', 'n.toNat ≤ m.toNat && m.toNat ≤ 38 && cups.length == m.toNat', '',
        ['o.ret.toNat == 1106010542', f"cups' == List.replicate CUPS.toNat ({B} 60) ++ cups.drop CUPS.toNat"], ([1, 2], [2])),
    'turnstile_tally_m': ('u32', 'r gates|r tally|s n|s m', 'n.toNat ≤ m.toNat && m.toNat ≤ 40 && gates.length == m.toNat && tally.length == 4', '',
        ['o.ret.toNat == m.toNat - n.toNat', "gates' == " + FILL.format('n', 'i', 'gates'), "tally' == [72, 101, 170, 184]"], ([1, 2], [2, 4])),
    'lantern_parade': ('u32', 'r lanterns|s n|s m', 'n.toNat ≤ m.toNat && m.toNat ≤ 35 && lanterns.length == m.toNat', '',
        ['o.ret.toNat == 3841865488', "lanterns' == " + FILL.format('n', 'm.toNat - i', 'lanterns')], ([1, 2], [2])),
    'carousel_spin': ('u32', 'r horses|s n|s crank', 'n.toNat ≤ 36 && horses.length == n.toNat',
        'def spin : Nat → Nat → Nat → Nat\n  | 0, x, y => x ^^^ y\n  | r + 1, x, y => let u := (x + 4 * y) % 2 ^ 32; spin r ((3 * u + 1) % 2 ^ 32) (y ^^^ (u / 32))\n',
        ['o.ret.toNat == spin 350 crank.toNat 31281', f"horses' == (List.range n.toNat).map (fun i => {B} (i + 17))"], ([2, 5], [2])),
    'snowball_roll': ('u32', 's n|s snow', 'n.toNat ≤ 39', 'def ball (s : Nat) : Nat → Nat\n  | 0 => s\n  | i + 1 => (9 * ball s i + 4) % 2 ^ 32\n',
        ['o.ret.toNat == (ball snow.toNat n.toNat + 3872583436) % 2 ^ 32'], ([2, 5], [])),
    # controls of held.c, by the author of the rules. `mill` is spelled so that only known counts settle it
    'mill': ('u32', 's days|b mark|s limit|r book', 'days.toNat ≤ limit.toNat && limit.toNat ≤ 16 && book.length == 16', '',
        [f'o.ret.toNat == {grown(1600)}', "book' == book.mapIdx (fun i b => if i < days.toNat then BitVec.ofNat 8 mark.toNat else b)"], ([2, 3, 4], [16])),
    'mill_seen': ('u32', 's days|b mark|s limit|r book', 'days.toNat ≤ limit.toNat && limit.toNat ≤ 16 && book.length == 16', '',
        [f'o.ret.toNat == {grown(1250)}', "book' == book.mapIdx (fun i b => if i < days.toNat then BitVec.ofNat 8 mark.toNat else b)"], ([2, 3, 4], [16])),
    'jar': ('u32', 's hours', 'hours.toNat ≤ 64', 'def feed : Nat → Nat → Nat\n  | 0, x => x\n  | n + 1, x => feed n ((5 * x + 1) % 2 ^ 32)\n',
        ['o.ret.toNat == feed (16 * hours.toNat) 7'], ([2], [])),
}
VALUES = {'CUPS': ('n', 'm'), 'CHIME': ('1106010542', '1106010543'), 'GATE': ('i', 'if i + 1 = n.toNat then n.toNat else i'), 'KIND': ('1', '2'), 'SEED': ('165', '164')}       # the right value and that of the wrong contract


def write(out, case):
    name = case.removesuffix('_wrong')
    ret, params, pre, defs, conds, (scalars, sizes) = CASES[name]
    conds = list(conds)
    for k, v in VALUES.items():
        conds = [c.replace(k, v[case != name]) for c in conds]
    if case == 'lighthouse_sweep_wrong':    # one round too many
        conds = [f"out' == (List.range (n.toNat + 1)).map (fun i => {B} ((phase.toNat + 3 * i) % 256 ^^^ 90))"]
    P = [p.split() for p in params.split('|')]
    S, R = [x for t, x in P if t != 'r'], [x for t, x in P if t == 'r']
    words = [f'{x}.toNat < 2 ^ {8 if t == "b" else 32}' for t, x in P if t != 'r' and f'{x}.toNat ≤' not in pre]
    d = pathlib.Path(out) / case
    d.mkdir(parents=True, exist_ok=True)
    (d / 'contract.json').write_text(json.dumps({'id': name, 'params': [{'name': x, 'kind': {'s': 'u32', 'b': 'u8', 'r': 'region'}[t]} for t, x in P], 'returns': ret}))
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
