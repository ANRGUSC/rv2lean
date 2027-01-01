#!/usr/bin/env python3
"""Own ladder (agent rv-d34, NOT FOR MERGING). usage: ladder.py LIMIT CASE... with CASE = aJ or bJ.
aJ, yeast in a jar: each of n hours has J feedings, a feeding turns x grams into 5x+1. The state has no fixed growth, so no summary fits, and every n is a path.
bJ: the same, and then a mark for each hour in a book: that loop has a summary, the one before has none. cJ: the marks first."""
import json, os, pathlib, shutil, subprocess as sp, sys
sys.path.insert(0, 'tools'); import contract as c
CL = shutil.which('clang-18'); LD = shutil.which('ld.lld-18'); O = pathlib.Path('build/ladder'); res = open(pathlib.Path(os.environ['ADHOC_OUT']) / 'ladder.txt', 'a')
FEED = '''def feed : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => feed n ((5 * x + 1) % 2 ^ 32)'''
def grown(n):
    x = 7
    for _ in range(n): x = (5 * x + 1) % 2 ** 32
    return x
for case in sys.argv[2:]:
    J, book = int(case[1:]), case[0] in 'bcdegm'
    d = O / case; shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True)
    shift = ', uint32_t limit' if case[0] in 'degm' else ''     # dJ: as cJ, and the hours are bounded by a second number only
    args = f'uint32_t hours, uint8_t mark{shift}, uint8_t *book' if book else 'uint32_t hours'
    tail = 'for (uint32_t h = 0; h < hours; h++) { book[h] = WHAT; __asm__("" : : : "memory"); } ' if book else ''
    tail = tail.replace('WHAT', '(uint8_t)((h * h * 7 + mark) >> 3)' if case[0] == 'e' else 'mark')     # eJ: as dJ, with a product in the marks
    if case[0] == 'g': tail = tail.replace('book[h] =', '((uint16_t *)book)[h] = 77 *')     # gJ: as dJ, with marks of two bytes
    (d / 'y.c').write_text(f'#include <stdint.h>\nuint32_t cc2lean_yeast({args}) {{ uint32_t x = 7; {tail if case[0] in "cdegm" else ""}{"" if shift else "for (uint32_t h = 0; h < hours; h++) "}for (uint32_t j = 0; j < {J}; j++) {{ x = 5 * x + 1; __asm__("" : "+r"(x)); }} {tail if case[0] == "b" else ""}return x; }}\n')
    params = [{'name': 'hours', 'kind': 'u32'}] + ([{'name': 'mark', 'kind': 'u8'}, *([{'name': 'limit', 'kind': 'u32'}] if shift else []), {'name': 'book', 'kind': 'region'}] if book else [])
    (d / 'contract.json').write_text(json.dumps({'id': 'yeast', 'params': params, 'returns': 'u32'}))
    if book:
        marks = f'''{"(List.range hours.toNat).map (fun h => BitVec.ofNat 8 ((h * h * 7 + mark.toNat) / 8))" if case[0] == "e" else "(List.range (2 * hours.toNat)).map (fun k => BitVec.ofNat 8 (77 * mark.toNat / 256 ^ (k % 2)))" if case[0] == "g" else "List.replicate hours.toNat (BitVec.ofNat 8 mark.toNat)"} ++ book.drop ({"2 * " if case[0] == "g" else ""}hours.toNat)'''
        if case[0] == 'm': marks = 'book.mapIdx (fun i b => if i < hours.toNat then BitVec.ofNat 8 mark.toNat else b)'     # mJ: as dJ, in a spelling that only known counts settle
        body = f'''def pre (i : In) : Bool := match i.scalars, i.regions with
  | [hours, mark{", limit" if shift else ""}], [book] => {"hours.toNat ≤ limit.toNat && limit" if shift else "hours"}.toNat ≤ {8 if case[0] == "g" else 16} && mark.toNat < 256 && book.length == 16
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [hours, mark{", _" if shift else ""}], [book], [book'] => o.ret.toNat == {grown(J) if shift else f"feed ({J} * hours.toNat) 7"} &&
      book' == {marks}
  | _, _, _ => false'''
    else:
        body = f'''def pre (i : In) : Bool := match i.scalars with
  | [hours] => i.regions.isEmpty && hours.toNat ≤ 64
  | _ => false
def post (i : In) (o : Out) : Bool := match i.scalars with
  | [hours] => o.regions.isEmpty && o.ret.toNat == feed ({J} * hours.toNat) 7
  | _ => false'''
    (d / 'Contract.lean').write_text(f'import CC2Lean\nopen CC2Lean\nnamespace yeast\n{FEED}\n{body}\ndef contract : Contract := ⟨pre, post⟩\nend yeast\n')
    sp.run([CL, '--target=riscv32-unknown-elf', '-march=rv32imc', '-mabi=ilp32', '-Os', '-ffreestanding', '-c', d / 'y.c', '-o', d / 'y.o'], check=True)
    sp.run([LD, '--no-relax', '-m', 'elf32lriscv', '-Ttext=0x20000', '-e', 'cc2lean_yeast', d / 'y.o', '-o', d / 'y.elf'], check=True)
    r = c.prove(d, d / 'y.elf', d / 'out', float(sys.argv[1]), 6)
    p = r.get('probe') or {}
    print(case, r['label'], r['cause'][:60], r['seconds'], 'dry', p.get('steps'), p.get('paths'), p.get('ms'), 'spared', p.get('spared'), 'run', (r.get('run') or {}).get('ms'), (r.get('route') or '-')[:30], 'attempt', r.get('summaries_seconds'), file=res, flush=True)
