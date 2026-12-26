"""Measure 1: 200 vectors for each form of the frozen RV32IMC list, model (decoder and effect) against Unicorn 2.1.4.

    python3 forms.py contract-step WORK_DIR forms.json"""
import collections, json, os, pathlib, random, subprocess as sp, sys
from unicorn import *; from unicorn.riscv_const import *
STEP, WORK, OUT = map(pathlib.Path, sys.argv[1:4]); CLANG = os.environ.get('CLANG', 'clang-18')
F = json.loads((pathlib.Path(__file__).parent / 'rv32imc.json').read_text())['forms']; R = random.Random('rv2lean-forms'); N, MEM = 200, 256
def enc(f): return [(int(x['mask'], 16), int(x['match'], 16)) for x in f['encoding']], [(int(x['mask'], 16), int(x['match'], 16)) for x in f.get('except', [])]
E = {f['id']: (f['width'], *enc(f)) for f in F}
def owner(w, z):
    h = [(bin(m).count('1'), i) for i, (y, e, x) in E.items() if y == z for m, v in e if w & m == v and not any(w & a == c for a, c in x)]
    return max(h)[1] if h else None
EDGE = [0, 1, 2, 31, 32, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff, 0x7ffffffe, 0x7fffffff, 0x80000000, 0x80000001, 0xfffffffe, 0xffffffff]
uc = Uc(UC_ARCH_RISCV, UC_MODE_RISCV32); uc.mem_map(0x10000000, 0x400000, UC_PROT_ALL); uc.mem_map(0, 0x1000, UC_PROT_ALL); intr = []
uc.hook_add(UC_HOOK_INTR, lambda u, n, d: (intr.append(n), u.emu_stop()))
bounds = []; uc.hook_add(UC_HOOK_MEM_READ | UC_HOOK_MEM_WRITE, lambda u, t, a, n, v, d: bounds.append(a + n) if a + n > MEM or a >= MEM else None)
def ref(w, z, pc, regs, mem):
    intr.clear(); bounds.clear(); uc.mem_write(pc, w.to_bytes(z // 8, 'little')); uc.mem_write(0, bytes(mem) + bytes(0x1000 - MEM))
    for i in range(1, 32): uc.reg_write(UC_RISCV_REG_X0 + i, regs[i])
    try: uc.emu_start(pc, 0xffffffff, count=1); err = None
    except UcError as e: err = e.errno
    p = uc.reg_read(UC_RISCV_REG_PC); uc.ctl_remove_cache(pc, pc + 4)
    now = [uc.reg_read(UC_RISCV_REG_X0 + i) for i in range(32)], bytes(uc.mem_read(0, MEM))
    if intr == [2]: return 'illegal'
    if intr: return f'intr {intr[0]}', *now
    if w in (0x100073, 0x9002) and err == UC_ERR_INSN_INVALID: return 'intr 3', *now   # Unicorn's report of EBREAK; an illegal word gives interrupt 2. qemu() below confirms the trap
    if err in (UC_ERR_READ_UNMAPPED, UC_ERR_WRITE_UNMAPPED) or bounds: return 'access'   # outside the model's RAM of 256 bytes
    if err == UC_ERR_INSN_INVALID or err == UC_ERR_EXCEPTION: return 'illegal'
    if err not in (None, UC_ERR_FETCH_UNMAPPED, UC_ERR_FETCH_PROT): return f'error {err}'
    return p, [uc.reg_read(UC_RISCV_REG_X0 + i) for i in range(32)], bytes(uc.mem_read(0, MEM))
def hint(i, w):
    rd, imm6 = w >> 7 & 31, (w >> 12 & 1) << 5 | w >> 2 & 31
    return (i == 'c.nop' and imm6) or (i == 'c.addi' and not imm6) or (i in ('c.li', 'c.lui', 'c.mv', 'c.add', 'c.slli') and rd == 0) or \
           (i in ('c.slli', 'c.srli', 'c.srai') and not imm6)
rows, V = {}, []
for i, (z, e, x) in E.items():
    n = t = 0
    while n < N and t < 200000:
        t += 1; m, v = R.choice(e); w = R.getrandbits(z) & ~m & ((1 << z) - 1) | v
        if owner(w, z) != i: continue
        pc = 0x10200000 + 8 * len(V) + 2 * R.randrange(3)  # a fresh address each time: Unicorn keeps translated blocks 
        near = i.replace('c.', '')[:2] in ('lb', 'lh', 'lw', 'sb', 'sh', 'sw') and n % 4
        regs = [0] + [R.randrange(MEM) if near else R.choice(EDGE) if R.random() < .4 else R.getrandbits(32) for _ in range(31)]
        if near and z == 32 and n % 4 > 1:  # aim the access at RAM: base register = address - offset
            imm = (w >> 20) if w & 127 == 3 else (w >> 25) << 5 | w >> 7 & 31; imm -= (imm >> 11) << 12
            if w >> 15 & 31: regs[w >> 15 & 31] = (R.randrange(MEM + 2) - imm) & 0xffffffff
        mem = [R.randrange(256) for _ in range(MEM)]; u = ref(w, z, pc, regs, mem)
        if u == 'illegal' or (i == 'c.nop' and hint(i, w) and n % 2): continue  # reserved values are not forms
        V.append((i, w, pc, regs, mem, u)); n += 1
        if e[0][0] == (1 << z) - 1 and n >= N: break
(WORK / 'forms.txt').write_text('\n'.join(' '.join(map(str, [w, pc, *regs, *mem])) for i, w, pc, regs, mem, u in V) + '\n')
out = sp.run([STEP, WORK / 'forms.txt'], capture_output=True, text=True, check=True).stdout.split('\n')[:-1]; assert len(out) == len(V)
C = {i: collections.Counter() for i in E}; ex = {}
for (i, w, pc, regs, mem, u), l in zip(V, out):
    if l == 'refused': r = 'refused hint' if hint(i, w) else 'refused'
    else:
        tr, p, rs, d = l.split('|'); m = bytearray(mem)
        for q in filter(None, d.split(',')): a, y = map(int, q.split(':')); m[a] = y
        if u == 'access': r = 'agree' if tr == '1' else 'differ'
        elif isinstance(u[0], str): r = 'agree' if (tr, u[0]) in (('3', 'intr 3'), ('2', 'intr 8'), ('2', 'intr 9'), ('2', 'intr 11')) and list(map(int, rs.split())) == u[1] and bytes(m) == u[2] and int(p) == pc else 'differ'
        else: r = 'agree' if tr == '-' and int(p) == u[0] and list(map(int, rs.split())) == u[1] and bytes(m) == u[2] else 'differ'
        if r == 'agree' and u == 'access': C[i]['agree on access fault'] += 1
    C[i][r] += 1
    if r in ('differ', 'refused'): ex.setdefault(i, f'{w:#x} ref {u if isinstance(u, str) else u[0]} model {l[:60]}')
def qemu(w, n):
    '''EBREAK under qemu-riscv32: the process must die by SIGTRAP. n runs with other register values.'''
    k = 0
    for j in range(n):
        s = WORK / 'eb.s'; s.write_text('.globl _start\n_start:\n' + ''.join(f'li x{r}, {R.getrandbits(32)}\n' for r in (5, 10, 17, 31)) + ('.half 0x9002\n' if w == 0x9002 else '.word 0x100073\n') + 'li a0, 0\nli a7, 93\necall\n')
        sp.run([CLANG, '--target=riscv32-unknown-elf', '-march=rv32imc', '-nostdlib', '-fuse-ld=lld', '-static', s, '-o', WORK / 'eb'], check=True)
        k += sp.run(['qemu-riscv32', WORK / 'eb'], capture_output=True).returncode == -5
    return k
C['ebreak']['SIGTRAP in qemu-riscv32'] = qemu(0x100073, 64)
mod = [i for i in E if C[i]['agree'] + C[i]['differ']]; val = [i for i in E if C[i]['agree'] - C[i]['agree on access fault'] >= 64 and not C[i]['differ'] and not C[i]['refused']]
OUT.write_text(json.dumps({'total': len(E), 'modelled': len(mod), 'validated': len(val), 'vectors': len(V), 'reference': 'Unicorn 2.1.4', 'forms': C}, indent=1))
print(len(E), len(mod), len(val), {i: (dict(C[i]), ex.get(i)) for i in E if i not in val}); print({i: C[i]['refused hint'] for i in E if C[i]['refused hint']})
print({i: (C[i]['agree'], C[i]['agree on access fault']) for i in E if C[i]['agree on access fault']})
