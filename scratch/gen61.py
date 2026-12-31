"""Reviewer's own controls and attacks for sorted runs (scratch, never merged). All data invented."""
import json, pathlib, sys
o = pathlib.Path(sys.argv[1]); o.mkdir(parents=True, exist_ok=True)
pairs = lambda r: '[' + ', '.join(f'({a}, {v})' for a, v in r) + ']'
rows = lambda t, n, v: f'static const {t} {n}[{len(v)}] = {{' + ', '.join(map(str, v)) + '};\n'
def levels(end, n, mul, mod, first=0):
    """n runs from `first` to below `end`, neighbours differ"""
    s, out, prev = first, [], -1
    for k in range(n):
        v = (k * mul + k // 5 + k * k // 11) % mod
        if v == prev: v = (v + 1) % mod
        out.append((s, v)); prev = v
        s += max(1, (end - first) // n - 6 + k * 7 % 13)
    assert out[-1][0] < end, out[-1]
    return out
def look(runs, x, d=0):
    for a, v in runs:
        if a <= x: d = v
    return d
def write(case, f, params, returns, body, defs=''):
    d = o / case; d.mkdir(exist_ok=True)
    (d / 'contract.json').write_text(json.dumps({'id': f, 'params': params, 'returns': returns}))
    (d / 'Contract.lean').write_text(f'import CC2Lean\nopen CC2Lean\nset_option maxRecDepth 100000\nnamespace {f}\n{defs}{body}def contract : Contract := ⟨pre, post⟩\nend {f}\n')
def scalar(case, f, expr, defs):
    write(case, f, [{'name': 'x', 'kind': 'u32'}], 'u32', f'''def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [] => x.toNat < 2^32
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [x], [] => o.ret.toNat == ({expr})
  | _, _ => false
''', defs)
turn = lambda r, d: f'def tideList : List (Nat × Nat) := {pairs(r)}\ndef tide (h : Nat) : Nat := tideList.foldl (fun was r => if h < r.1 then was else r.2) {d}\n'
C = lambda f, t: (o / f'{f}.c').write_text('#include <stdint.h>\n' + t)
# 1. starts beyond the range, no guard: the last value goes on
for f, n in (('plateau', 290), ('plateaux', 700)):
    r = levels(7000, n, 5, 13) + [(7000, 15), (9000, 15), (12000, 15), (40000, 15)]
    C(f, rows('uint8_t', 't', [look(r, x) for x in range(7000)]) + f'uint32_t cc2lean_{f}(uint32_t h) {{ return h < 7000 ? t[h] : 15; }}\n')
    scalar(f, f, 'tide x.toNat', turn(r, 0))
# 2. the list counts from the other end
r = levels(6000, 280, 3, 11)
C('mirror', rows('uint8_t', 't', [look(r, 5999 - x) for x in range(6000)]) + 'uint32_t cc2lean_mirror(uint32_t h) { return h < 6000 ? t[h] : 40; }\n')
scalar('mirror', 'mirror', 'if x.toNat < 6000 then tide (5999 - x.toNat) else 40', turn(r, 0))
# 3. not sorted: two entries that later ones hide
r = [(5000, 9), (3000, 7)] + levels(6500, 280, 7, 12)
C('jumble', rows('uint8_t', 't', [look(r, x) for x in range(6500)]) + 'uint32_t cc2lean_jumble(uint32_t h) { return h < 6500 ? t[h] : 40; }\n')
scalar('jumble', 'jumble', 'if x.toNat < 6500 then tide x.toNat else 40', turn(r, 2))
# 4. a long table, a second word and a region: the older rules have to close the end of the path
C('drawer', rows('uint8_t', 't', [(k * 37 + k // 9) % 251 for k in range(5000)]) + '''uint32_t cc2lean_drawer(uint32_t slot, uint32_t tag, uint8_t *card) {
  uint32_t n = slot < 5000 ? t[slot] : 0;
  card[1] = (uint8_t)tag; card[2] = (uint8_t)(tag >> 8); card[5] = (uint8_t)(card[5] + 1); card[6] = card[0];
  return tag << 8 | n;
}
''')
write('drawer', 'drawer', [{'name': 'slot', 'kind': 'u32'}, {'name': 'tag', 'kind': 'u32'}, {'name': 'card', 'kind': 'region', 'mode': 'inout'}], 'u32', '''def put (c : List (BitVec 8)) (k : Nat) (v : BitVec 8) : List (BitVec 8) := splice c k [v]
def stamped (c : List (BitVec 8)) (tag : Nat) : List (BitVec 8) := splice c 1 (bytes 2 tag)
def worn (c : List (BitVec 8)) : List (BitVec 8) := put c 5 (c.getD 5 0 + 1)
def copied (c : List (BitVec 8)) : List (BitVec 8) := put c 6 (c.getD 0 0)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a, b], [c] => a.toNat < 2^32 && b.toNat < 2^32 && c.length == 8
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [_, tag], [c], [c'] => o.ret.toNat / 256 == tag.toNat % 2^24 && c' == copied (worn (stamped c tag.toNat))
  | _, _, _ => false
''')
# 5. attacks: two bytes made from a level (needs the cut)
r = levels(7000, 290, 5, 13)
C('beacon', rows('uint8_t', 't', [look(r, x) for x in range(7000)]) + '''void cc2lean_beacon(uint32_t h, uint8_t *lamp) {
  uint32_t p = h < 7000 ? 300u + 77u * t[h] : 9;
  lamp[0] = (uint8_t)(p >> 8); lamp[1] = (uint8_t)p;
}
''')
def beacon(case, runs, expr):
    write(case, 'beacon', [{'name': 'h', 'kind': 'u32'}, {'name': 'lamp', 'kind': 'region', 'mode': 'inout'}], 'void', f'''def shine (p : Nat) : List (BitVec 8) := [BitVec.ofNat 8 (p / 256), BitVec.ofNat 8 p]
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [h], [l] => h.toNat < 2^32 && l.length == 2
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [h], [l] => o.ret == 0 && l == shine ({expr})
  | _, _ => false
''', turn(runs, 0))
beacon('beacon', r, 'if h.toNat < 7000 then 300 + 77 * tide h.toNat else 9')
beacon('beacon-within', r, 'if h.toNat < 7001 then 300 + 77 * tide h.toNat else 9')
beacon('beacon-below', r, 'if h.toNat < 6999 then 300 + 77 * tide h.toNat else 9')
beacon('beacon-undecided', r, 'if h.toNat < 6400 then 300 + 77 * tide h.toNat else 301 + 77 * tide h.toNat')
beacon('beacon-high', r, 'if h.toNat < 7000 then 300 + 77 * tide h.toNat else if h.toNat < 4294967295 then 9 else 10')
beacon('beacon-last', r[:-1] + [(r[-1][0] + 1, r[-1][1])], 'if h.toNat < 7000 then 300 + 77 * tide h.toNat else 9')
# 6. records of two halves in the first table: the other half is far larger than any place in the second table
at = [(k ^ k >> 4) % 64 for k in range(5000)]
def bins(case, at):
    C(case, 'typedef struct { uint16_t junk, at; } rec;\n' + f'static const rec t[{len(at)}] = {{' + ', '.join(f'{{{60000 + k % 97}, {v}}}' for k, v in enumerate(at)) + '};\n' +
      rows('uint16_t', 'm', [3 * k + 1 for k in range(512)]) + 'uint32_t cc2lean_bins(uint32_t h) { return h < 40000 ? m[t[h >> 3].at * 8u + (h & 7)] : 9999; }\n')
place = '(let k := x.toNat / 8; 3 * (8 * ((k ^^^ k / 16) % 64) + x.toNat % 8) + 1)'
bins('bins', at)
scalar('bins', 'bins', f'if x.toNat < 40000 then {place} else 9999', '')
scalar('bins-within', 'bins', f'if x.toNat < 40001 then {place} else 9999', '')
# one entry leads beyond the second table
wild = list(at); wild[3333] = 65
bins('wild', wild)
scalar('wild', 'bins', f'if x.toNat < 40000 then {place} else 9999', '')
