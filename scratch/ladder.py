#!/usr/bin/env python3
"""Own ladder (agent rv-d34, NOT FOR MERGING): yeast in a jar. Each of n hours has J feedings, a feeding turns x grams into 5x+1. The state of the loop has no
fixed growth, so no summary fits, and every n is a path. usage: ladder.py LIMIT J..."""
import json, os, pathlib, shutil, subprocess as sp, sys, time
sys.path.insert(0, 'tools'); import contract as c
CL = shutil.which('clang-18'); LD = shutil.which('ld.lld-18'); O = pathlib.Path('build/ladder'); res = open(pathlib.Path(os.environ['ADHOC_OUT']) / 'ladder.txt', 'a')
for J in map(int, sys.argv[2:]):
    d = O / f'j{J}'; shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True)
    (d / 'y.c').write_text(f'#include <stdint.h>\nuint32_t cc2lean_yeast(uint32_t hours) {{ uint32_t x = 7; for (uint32_t h = 0; h < hours; h++) for (uint32_t j = 0; j < {J}; j++) {{ x = 5 * x + 1; __asm__("" : "+r"(x)); }} return x; }}\n')
    (d / 'contract.json').write_text('{"id": "yeast", "params": [{"name": "hours", "kind": "u32"}], "returns": "u32"}')
    (d / 'Contract.lean').write_text(f'''import CC2Lean
open CC2Lean
namespace yeast
def feed : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => feed n ((5 * x + 1) % 2 ^ 32)
def pre (i : In) : Bool := match i.scalars with
  | [hours] => i.regions.isEmpty && hours.toNat ≤ 64
  | _ => false
def post (i : In) (o : Out) : Bool := match i.scalars with
  | [hours] => o.regions.isEmpty && o.ret.toNat == feed ({J} * hours.toNat) 7
  | _ => false
def contract : Contract := ⟨pre, post⟩
end yeast
''')
    sp.run([CL, '--target=riscv32-unknown-elf', '-march=rv32imc', '-mabi=ilp32', '-Os', '-ffreestanding', '-c', d / 'y.c', '-o', d / 'y.o'], check=True)
    sp.run([LD, '--no-relax', '-m', 'elf32lriscv', '-Ttext=0x20000', '-e', 'cc2lean_yeast', d / 'y.o', '-o', d / 'y.elf'], check=True)
    r = c.prove(d, d / 'y.elf', d / 'out', float(sys.argv[1]), 6)
    p = r.get('probe') or {}
    print(J, r['label'], r['cause'][:60], r['seconds'], 'dry', p.get('steps'), p.get('paths'), p.get('ms'), 'run', (r.get('run') or {}).get('ms'), r.get('route'), file=res, flush=True)
