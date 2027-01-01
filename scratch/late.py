#!/usr/bin/env python3
"""The clean examples of agent ex-late2 (/home/claude/notes/examples/late2, C unchanged), contracts written from its README. usage: late.py SRC LIMIT CASE...  (agent rv-d34, scratch)"""
import json, os, pathlib, shutil, struct, subprocess as sp, sys
sys.path.insert(0, 'tools'); import contract as c
CL = shutil.which('clang-18'); LD = shutil.which('ld.lld-18'); O = pathlib.Path('build/late'); res = open(pathlib.Path(os.environ['ADHOC_OUT']) / 'late.txt', 'a')
src = pathlib.Path(sys.argv[1])
def sets(r, *kv):   # r with single bytes replaced
    for k, v in kv: r = f'({r}).set {k} ({v})'
    return r
B = lambda e: f'BitVec.ofNat 8 ({e})'
L = {  # name: (file, scalars and regions in order, sizes, pre, defs, ret, {region: value}, sample)
 'hive_round': ('hive_round', 's label|r slip|r comb|r tray', (7, 30, 30), 'label.toNat ≤ 123',
   "let frames := label.toNat / 4; let colour := label.toNat % 4; let honey := ((comb.take frames).map (·.toNat)).foldl (· + ·) 0",
   'if colour = 0 then honey else if colour = ONE then honey + 2 * frames else if colour = TWO then 3 * honey else 500',
   {'slip': '(if colour = 0 then ' + sets('slip', (0, B('label.toNat')), (1, B('honey')), (4, B('honey + frames')), (6, B('5 * honey'))) + ' else if colour = ONE then ' + sets('slip', (0, B('label.toNat')), (2, B('frames')))
            + ' else if colour = TWO then ' + sets('slip', (0, B('label.toNat')), (3, '7')) + ' else ' + sets('slip', (0, B('label.toNat'))) + ')',
    'comb': 'comb', 'tray': '(comb.take frames).map (· ^^^ 85) ++ tray.drop frames'}, [5]),
 'lift_trip': ('lift_trip', 's order|s start|r log', (29,), 'order.toNat ≤ 207 && start.toNat < 2 ^ 32', 'let stops := order.toNat / 8; let mode := order.toNat % 8; let l := (List.range stops).map (fun i => BitVec.ofNat 8 (start.toNat + i)) ++ log.drop stops',
   'if mode = 0 then stops else if mode = 1 then 2 * stops + 3 else if mode = 2 then 0 else 4294967295',
   {'log': '(if mode = 0 then ' + sets('l', (26, B('start.toNat + stops'))) + ' else if mode = 1 then ' + sets('l', (27, '1')) + ' else if mode = 2 then ' + sets('l', (28, B('stops'))) + ' else l)'}, [9, 3]),
 'water_plan': ('water_plan', 's source|s n|r opens|r shuts', (31, 31), 'source.toNat < 2 ^ 32 && n.toNat ≤ 30',
   'let p : Nat × Nat := if source.toNat < 10 then (3 * source.toNat, 2) else if source.toNat < 100 then (source.toNat, 5) else (240, 7); let first := p.1; let step := p.2; '
   'let a := (List.range n.toNat).map (fun i => BitVec.ofNat 8 (first + step * (i + MORE))) ++ opens.drop n.toNat; let b := (List.range n.toNat).map (fun i => BitVec.ofNat 8 (first + step * i + 6)) ++ shuts.drop n.toNat',
   'step * n.toNat', {'opens': '(if source.toNat < 10 then ' + sets('a', (30, B('source.toNat'))) + ' else a)', 'shuts': '(if 10 ≤ source.toNat ∧ source.toNat < 100 then ' + sets('b', (30, B('source.toNat - 10'))) + ' else b)'}, [12, 3]),
 'knit_row': ('knit_row', 's edge|s yarn|s n|r row', (83,), 'edge.toNat < 2 ^ 32 && yarn.toNat < 2 ^ 32 && n.toNat ≤ 40',
   'let q : Nat × Nat := if edge.toNat = 0 then (yarn.toNat, 0) else if edge.toNat = 1 then ((yarn.toNat + 15) % 2 ^ 32, 1) else (yarn.toNat / 2, 4); let st := fun (i : Nat) => BitVec.ofNat 8 ((q.1 ^^^ i) + q.2); '
   'let m := n.toNat; let r := (List.range m).map st ++ (List.range m).map (fun i => st (m - 1 - i)) ++ row.drop (2 * m)',
   '2 * n.toNat + q.2', {'row': '(if edge.toNat = 0 then r else if edge.toNat = 1 then ' + sets('r', (80, B('yarn.toNat'))) + ' else ' + sets('r', (82, B('edge.toNat'))) + ')'}, [1, 5, 3]),
 'ctl_chess': ('ctl_chess', 'r used|s n|s black|r dial', (32, 6), 'n.toNat ≤ 32 && black.toNat < 2 ^ 32', 'let spent := ((used.take n.toNat).map (·.toNat)).foldl (· + ·) 0',
   'if black.toNat = 0 then spent else spent + 5', {'used': 'used', 'dial': '(if black.toNat = 0 then ' + sets('dial', (0, B('n.toNat')), (2, B('3 * spent')), (4, '1')) + ' else ' + sets('dial', (1, B('spent')), (3, B('n.toNat + 9')), (5, B('black.toNat'))) + ')'}, [3, 1]),
 'ctl_bus': ('ctl_bus', 's day|s shift|s n|r dep', (20,), 'day.toNat < 2 ^ 32 && shift.toNat < 2 ^ 32 && n.toNat ≤ 13', 'let d := (dep.take n.toNat).map (fun b => BitVec.ofNat 8 (b.toNat + shift.toNat)) ++ dep.drop n.toNat',
   'if day.toNat < 5 then n.toNat else if day.toNat = 5 then 2 * n.toNat else if day.toNat = 6 then shift.toNat else if day.toNat = 7 then 0 else 4294967295',
   {'dep': '(if day.toNat < 5 then ' + sets('d', (13, B('day.toNat'))) + ' else if day.toNat = 5 then ' + sets('d', (14, B('shift.toNat')), (17, B('n.toNat + 3')), (19, B('5 * shift.toNat'))) + ' else if day.toNat = 6 then ' + sets('d', (15, B('n.toNat')))
           + ' else if day.toNat = 7 then ' + sets('d', (16, '1')) + ' else d)'}, [5, 1, 3]),
 'ctl_parcel': ('ctl_parcel', 'r weight|s n|s limit', (30,), 'n.toNat ≤ 30 && limit.toNat < 2 ^ 32', 'let over := fun (i : Nat) => decide (limit.toNat < ((weight.take (i + 1)).map (·.toNat)).foldl (· + ·) 0)',
   '((List.range n.toNat).find? over).getD n.toNat', {'weight': 'weight'}, [3, 9]),
}
def case(n):
    k = n.removesuffix('_wrong'); f, ps, sizes, pre, defs, ret, regs, sample = L[k]; wrong = n != k
    at = {'ONE': '2' if wrong else '1', 'TWO': '1' if wrong else '2', 'MORE': '1' if wrong else '0'}
    for a, b in at.items():
        ret, defs = ret.replace(a, b), defs.replace(a, b); regs = {x: y.replace(a, b) for x, y in regs.items()}
    P = [x.split() for x in ps.split('|')]; S = [x for t, x in P if t == 's']; R = [x for t, x in P if t == 'r']
    size = ' && '.join(f'{x}.length == {z}' for x, z in zip(R, sizes)); q = lambda xs, t='': '[' + ', '.join(x + t for x in xs) + ']'
    d = O / n; shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True)
    (d / 'contract.json').write_text(json.dumps({'id': k, 'params': [{'name': x, 'kind': 'u32' if t == 's' else 'region'} for t, x in P], 'returns': 'u32'}))
    (d / 'Contract.lean').write_text(f'''import CC2Lean
open CC2Lean
namespace {k}
def pre (i : In) : Bool := match i.scalars, i.regions with
  | {q(S)}, {q(R)} => {pre} && {size}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | {q(S)}, {q(R)}, {q(R, "'")} =>
      {defs}
      o.ret.toNat == ({ret}) % 2 ^ 32 && {" && ".join(f"{x}' == {regs[x]}" for x in R)}
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
end {k}
''')
    (d / 's.bin').write_bytes(b''.join(struct.pack('<Q', v) for v in sample) + b''.join(struct.pack('<I', z) + bytes(z) for z in sizes))
    sp.run([CL, '--target=riscv32-unknown-elf', '-march=rv32imc', '-mabi=ilp32', '-Os', '-ffreestanding', '-fno-builtin', f'-D{f}=cc2lean_{f}', '-c', src / f'{f}.c', '-o', d / 'a.o'], check=True)
    sp.run([LD, '--no-relax', '-m', 'elf32lriscv', '-Ttext=0x20000', '-e', f'cc2lean_{f}', d / 'a.o', '-o', d / 'a.elf'], check=True)
    return d
for n in sys.argv[3:]:
    d = case(n); r = c.prove(d, d / 'a.elf', d / 'out', float(sys.argv[2]), 6, samples=d / 's.bin'); p = r.get('probe') or {}
    print(n, r['label'], r['cause'][:110], r['seconds'], 'dry', p.get('steps'), p.get('paths'), p.get('ms'), 'spared', p.get('spared'), 'loops', p.get('loops'), 'route', r.get('route'), file=res, flush=True)
