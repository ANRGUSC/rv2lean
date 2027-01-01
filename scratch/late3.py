#!/usr/bin/env python3
"""late3.py LIMIT CASE...: each case of tests/long, one line of result (scratch)"""
import json, os, pathlib, shutil, subprocess as sp, sys
sys.path[:0] = ['tools', 'tests/long', 'benchmarks/contracts']; import contract as c, contracts
CL = shutil.which('clang-18'); LD = shutil.which('ld.lld-18'); O = pathlib.Path('build/l3'); res = open(pathlib.Path(os.environ['ADHOC_OUT']) / 'late3.txt', 'a')
for n in sys.argv[2:]:
    f = n.removesuffix('_wrong'); d = O / n; shutil.rmtree(d, ignore_errors=True); contracts.write(O, n)
    sp.run([CL, '--target=riscv32-unknown-elf', '-march=rv32imc', '-mabi=ilp32', '-std=c99', '-Os', '-ffreestanding', f'-D{f}=cc2lean_{f}', '-c', f'tests/long/{f}.c', '-o', d / 'a.o'], check=True)
    sp.run([LD, '--no-relax', '-m', 'elf32lriscv', '-Ttext=0x20000', '-Tdata=0x30000', '-e', f'cc2lean_{f}', d / 'a.o', '-o', d / 'a.elf'], check=True)
    r = c.prove(d, d / 'a.elf', d / 'out', float(sys.argv[1]), 6, samples=d / 'samples.bin'); p = r.get('probe') or {}
    print(n, r['label'], r['cause'][:150], r['seconds'], 'dry', p.get('steps'), p.get('paths'), p.get('ms'), 'spared', p.get('spared'), 'loops', p.get('loops'), 'route', r.get('route'), file=res, flush=True)
