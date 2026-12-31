#!/usr/bin/env python3
"""Diagnosis of a cohort function (agent rv-d34): numbers and general causes only. NOT FOR MERGING. usage: diag.py ID LIMIT [NAME=1 ...]"""
import json, os, pathlib, re, sys, time
sys.path.insert(0, 'tools')
import contract as c
i, limit = sys.argv[1], float(sys.argv[2])
for x in sys.argv[3:]: os.environ[x.split('=')[0]] = x.split('=')[1]
root = pathlib.Path(os.environ['CC2LEAN_COHORT']); d, = root.glob(f'contracts/*/{i}')
im = pathlib.Path(os.environ['ADHOC_IMAGES']); elf = next(p for p in sorted(im.rglob('*')) if p.is_file() and i in str(p) and p.read_bytes()[:4] == b'\x7fELF')
out = pathlib.Path(f'build/diag/{i}'); real, stages = c.lean, []
def lean(args, cwd, env, log, limit, memory, cpus=None):
    t = time.time(); r = real(args, cwd, env, log, limit, memory, cpus)
    stages.append((pathlib.Path(log).name, round(time.time() - t, 1), r[0])); return r
c.lean = lean
row = c.prove(d, elf, out, limit, 6, samples=root / 'samples' / f'{i}.bin')
res = pathlib.Path(os.environ['ADHOC_OUT']) / f'{i}.txt'
image = c.Image(elf)
with open(res, 'w') as f:
    say = lambda *x: print(*x, file=f)
    say(i, sys.argv[3:], row['label'], row['seconds']); say('stages', stages); say('probe', row.get('probe')); say('run', row.get('run'))
    say('writable segments', len(image.writable), 'data segments', len(image.data))
    for g in (f'{i}.probe.log', f'{i}.log'):
        t = (out / g).read_text() if (out / g).exists() else ''
        ls = [(int(a), int(b), int(s)) for a, b, s in re.findall(r'LEAF (\d+) ms (\d+) steps (\d+)', t)]
        say(g, 'bytes', len(t), 'open leaves', len(re.findall('OPEN LEAF', t)), 'leaves', len(ls), 'leaf ms', sum(x[1] for x in ls), 'longest', sorted(ls, key=lambda x: -x[1])[:12])
        # causes: only the fixed words of the tool's own messages
        for w in ('is not in a region', 'may be shorter', 'no small range', 'more than', 'may change a value', 'not as expected', 'known place', 'cannot be shown', 'maximum recursion', 'timeout', 'omega could not', 'contract_arith', 'summary run', 'no plan', 'is not restored', 'jump to', 'unsolved goals', 'unknown identifier', 'type mismatch', 'kernel', 'no way', 'no fixed growth'):
            if n := t.count(w): say('  cause', w, n)
print("done")
