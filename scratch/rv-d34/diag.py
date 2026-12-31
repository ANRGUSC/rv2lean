#!/usr/bin/env python3
"""Diagnosis of a cohort function (agent rv-d34): numbers and general causes only. NOT FOR MERGING. usage: diag.py ID LIMIT [NAME=1 ...]"""
import json, os, pathlib, re, sys, time
sys.path.insert(0, 'tools')
import contract as c
i, limit = sys.argv[1], float(sys.argv[2])
for x in sys.argv[3:]: os.environ[x.split('=')[0]] = x.split('=')[1]
root = pathlib.Path(os.environ['CC2LEAN_COHORT']); d, = root.glob(f'contracts/*/{i}')
im = pathlib.Path(os.environ['ADHOC_IMAGES']); elf = next(p for p in sorted(im.rglob('*')) if p.is_file() and i in str(p) and p.read_bytes()[:4] == b'\x7fELF')
os.environ['RVTRACE'] = str(pathlib.Path('build/rvtrace.txt').resolve()); pathlib.Path('build').mkdir(exist_ok=True); pathlib.Path('build/rvtrace.txt').write_text('')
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
# the trace: places as ordinals, causes as fixed words of the prover's messages, no terms
import collections
T = os.environ['RVTRACE']; t = open(T).read(); o = {}
CAUSES = ('a read at an unknown place', 'a condition that is not linear', 'a condition that is not about the index alone', 'a condition that gives no bound', 'a condition on data', 'several stores', 'the stores differ',
  'not next to each other', 'no fixed growth', 'nothing holds', 'the index may wrap', 'depends on its value before', 'depends on earlier', 'the stored values differ', 'may see a value at a known place', 'may change a value',
  'a long iteration', 'no way back', 'not in a region', 'may be shorter', 'nothing', 'plan short true small true', 'plan short true small false', 'plan short false small false', 'registers', 'cannot', 'recursion')
def cause(b): return next((c for c in CAUSES if c in b[:400]), 'other: ' + ' '.join(w for w in re.findall('[a-z]{2,}', b[:60])[:6] if w in open('RV2Lean/ContractTactic.lean').read()))
def place(a): return 'L%d' % o.setdefault(a, len(o))
with open(res, 'a') as f:
    ev, last, n = [], None, 0
    for m in re.finditer(r'^(\d+)  ?(?:plan at (\d+) took (\d+) ms: (.*)|START LOOP at (\d+)| ?pick pc (\d+) .*|PATH (\d+) steps (\d+) index (\d+) facts (\d+)|PATH.*)$', t, re.M):
        s0 = int(m[1]) // 1000
        x = f'plan {place(m[2])} {m[3]} ms: {cause(m[4])}' if m[2] else f'START {place(m[5])}' if m[5] else f'pick {place(m[6])}' if m[6] else f'PATH steps {m[8]} index {m[9]} facts {m[10]}'
        ev.append((s0, x))
    z = ev[0][0] if ev else 0
    print('events', len(ev), 'paths', t.count('PATH '), 'loops', t.count('START LOOP'), 'picks', t.count(' pick pc'), file=f)
    for a, x in ev[:170]: print(a - z, x, file=f)
    print('...', file=f)
    for a, x in ev[-40:]: print(a - z, x, file=f)
    c, ms = collections.Counter(), collections.Counter()
    for m in re.finditer(r'prove\? pc (\d+) (\d+) ms (\w+): facts (\d+) goal (.*)', t):
        k = (place(m[1]), m[3], ' '.join(re.findall(r'(?:V\.|\b)(LE|LT|Eq|Ne|Not|Or|And|add|shl|shr|byte|cat|sel|sltu|ltu|and|or|HMod|HDiv|byteAt)\b', m[5])[:10])); c[k] += 1; ms[k] += int(m[2])
    print('slow questions', sum(ms.values()), 'ms', file=f)
    for k, v in ms.most_common(25): print(v, 'ms', c[k], *k, file=f)
print("done")
