import json, pathlib, sys
o = pathlib.Path(sys.argv[1]); o.mkdir(parents=True, exist_ok=True)
moss = lambda a: (a * 5 ^ a >> 3) & 1023
piece = lambda h: (h ^ h >> 5) & 31
row = lambda q, t, n, v: f'{q} {t} {n}[{len(v)}] = {{' + ','.join(map(str, v)) + '};\n'
def header(bad=None):
    m = [moss(a) + (bad == 'entry' and a == 4321) for a in range(5000)]
    r = [piece(h) for h in range(2048)]
    if bad == 'stage': r[300] = (r[300] + 1) & 31
    if bad == 'out': r[300] = 255
    leaf = [(p * l + 7 * p if l < 32 else 0) for p in range(32) for l in range(48)]
    return (row('const', 'uint16_t', 'moss_tab', m) + ('const uint16_t sand[64] = {%s};\n' % ','.join(str(3 * k + 700) for k in range(64)) if bad == 'next' else '') +
            row('', 'uint16_t', 'ram_tab', m) + row('const', 'uint8_t', 'lobe_root', r) + row('const', 'uint16_t', 'lobe_leaf', leaf) +
            row('const', 'int8_t', 'frost_tab', [(a & 63) - 32 for a in range(3000)]))
M = 'o.ret.toNat == (if x.toNat < {} then (x.toNat * 5 ^^^ x.toNat / 8) &&& 1023 else 3)'
L = 'o.ret.toNat == (if x.toNat < 65536 then (let h := x.toNat / 32; let p := (h ^^^ h / 32) &&& 31; p * (x.toNat % 32) + 7 * p) else 11)'
F = 'o.ret.toNat == (if x.toNat < 3000 then (if x.toNat % 64 < 32 then {} + x.toNat % 64 else x.toNat % 64 - 32) else 0)'
G = {   # case: (function, header variant, more flags, post)
 'ok_moss': ('moss', None, '', M.format(5000)),
 'ok_lobe': ('lobe', None, '', L),
 'ok_frost': ('frost', None, '', F.format(4294967264)),
 'no_entry': ('moss', 'entry', '', M.format(5000)),
 'no_low': ('moss', None, '', M.format(4999)),
 'no_high': ('moss', None, '', M.format(5001)),
 'no_last': ('moss', None, '', 'o.ret.toNat == (if x.toNat == 4294967295 then 4 else if x.toNat < 5000 then (x.toNat * 5 ^^^ x.toNat / 8) &&& 1023 else 3)'),
 'no_past': ('moss', 'alone', '-DTOP=5001', 'x.toNat == 5000 || ' + M.format(5000)),
 'no_next': ('moss', 'next', '-DTOP=5001 -DNEXT', M.format(5000)),
 'no_ram': ('ram', None, '', M.format(5000)),
 'no_put': ('put', None, '', M.format(5000)),
 'no_roam': ('roam', None, '', M.format(5000)),
 'no_lobe1': ('lobe', None, '', 'x.toNat != 9999 && ' + L),
 'no_stage': ('lobe', 'stage', '', L),
 'no_out': ('lobe', 'out', '', 'x.toNat / 32 == 300 || ' + L),
 'no_frost': ('frost', None, '', F.format(224)),
}
lines = []
for c, (f, bad, flags, post) in G.items():
    d = o / c; d.mkdir(exist_ok=True)
    (d / 'att.h').write_text(header(bad))
    (d / 'contract.json').write_text(json.dumps({'id': f, 'params': [{'name': 'x', 'kind': 'u32'}], 'returns': 'u32'}))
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
    lines.append(f'{c} {f} {flags}')
(o / 'cases').write_text('\n'.join(lines) + '\n')
