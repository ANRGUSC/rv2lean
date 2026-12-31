"""Controls for the order of the table rule and the split into cases. Scratch, not for merging. r_*, q_*, own_*: the C logic of the A64 check
(branch a64-loadcheck-scratch of arm2lean); dial, ghost, relay, ledger: written here. gen.py rv|wasm writes C, images, contracts, and compares
the intended value with the compiled code."""
import json, pathlib, random, subprocess as sp, sys
tool = sys.argv[1]
O = pathlib.Path(__file__).resolve().parent; EX = O / 'cases'; EX.mkdir(exist_ok=True)
def tab(n, v, t='b'): return f'static const {t} {n}[{len(v)}] = {{{",".join(map(str, v))}}};\n'
C = '#include <stdint.h>\ntypedef uint32_t u; typedef uint8_t b; typedef uint16_t h;\n'
C += tab('turns', [k % 6 for k in range(100)]) + tab('cnt', [5*k%16 for k in range(100)]) + tab('odd', [(7*k+3)%251 for k in range(1200)])
C += tab('duty', [(9*k+4)%128 for k in range(64)]) + tab('gain', [(13*k+1)%200 for k in range(90)])
C += tab('mark', [(301*k+17)%1000 for k in range(80)], 'h') + tab('fog', [(11*k+2)%97 for k in range(50)])
C += tab('hop', [(5*k+3)%40 for k in range(60)]) + tab('goal', [(23*k+9)%150 for k in range(40)]) + tab('rows', [(29*k+5)%241 for k in range(900)]) + tab('book', [(31*k+5)%239 for k in range(1900)])
M = 2**32
def loop(r, n):
    for i in range(n): r = (r*3 ^ i) % M
    return r
def mix(x):
    s = 1
    for i in range(4): s = (s*5) ^ ((13*(x*x//32+i)+1) % 200)
    return s
F = {}
def f(n, ps, body, post, model, pre=None): F[n] = (ps, body, post, model, pre)
LOOP = 'if(x>=%d) return 0; u r=1; for(u i=0,n=%s;i<n;i++){ r=(r*3)^i; __asm__ volatile(""); } return r;'
f('r_shift', 2, 'return x<60?y<<cnt[(x*x)>>6]:0;', 'if x < 60 then (y*2^(x*x/64*5%16))%4294967296 else 0', lambda x, y: (y << (x*x//64*5%16)) % M if x < 60 else 0)
f('own_scale', 2, 'return x<45?y-duty[(x*x)>>5]*3u:y;', 'if x < 45 then (y + 4294967296 - (9*(x*x/32)+4)%128*3)%4294967296 else y', lambda x, y: (y - (9*(x*x//32)+4)%128*3) % M if x < 45 else y)
f('r_count', 1, LOOP % (72, 'cnt[(x*x)>>6]'), 'if x < 72 then ((List.range (x*x/64*5%16)).foldl (fun r i => (r*3) ^^^ i) 1) % 4294967296 else 0', lambda x: loop(1, x*x//64*5%16) if x < 72 else 0)
f('own_loop', 1, 'if(x>=50) return 0; u s=1; for(u i=0;i<4;i++){ s=(s*5)^gain[((x*x)>>5)+i]; __asm__ volatile(""); } return s;', 'if x < 50 then (List.range 4).foldl (fun s i => (s*5) ^^^ ((13*(x*x/32+i)+1)%200)) 1 else 0', lambda x: mix(x) if x < 50 else 0)
f('q_turns', 1, LOOP % (50, 'turns[(x*x)>>5]'), 'if x < 50 then (List.range ((x*x/32)%6)).foldl (fun r i => (r*3) ^^^ i) 1 else 0', lambda x: loop(1, x*x//32%6) if x < 50 else 0)
f('r_scale', 2, 'return x<60?odd[(x*x)>>2]*y:0;', 'if x < 60 then ((7*(x*x/4)+3)%251*y)%4294967296 else 0', lambda x, y: ((7*(x*x//4)+3)%251*y)%M if x < 60 else 0)
# the range comes from the contract and not from a branch; halfwords
f('dial', 2, 'return mark[(x*7+3)>>2]+y;', '(y + (301*((x*7+3)/4)+17)%1000)%4294967296', lambda x, y: (y+(301*((x*7+3)//4)+17)%1000) % M, 40)
# a branch on the value, and both ways give the same: true for any contents of the table
f('ghost', 2, 'if(x<48&&*(const volatile b*)&fog[(x*x)>>6]==24) return y-x; __asm__ volatile(""); return y-x;', '(y + 4294967296 - x)%4294967296', lambda x, y: (y-x) % M)
# the index of the second table is a value of the first
f('relay', 2, 'return x<60?goal[hop[(x*x)>>6]]+y:y;', 'if x < 60 then (y + (23*((5*(x*x/64)+3)%40)+9)%150)%4294967296 else y', lambda x, y: (y+(23*((5*(x*x//64)+3)%40)+9)%150) % M if x < 60 else y)
# many cases, and still below the limits of the split (1100 on RV2Lean, 2000 on Wasm2Lean)
f('ledger', 1, 'return x<900?rows[x]:7;', 'if x < 900 then (29*x+5)%241 else 7', lambda x: (29*x+5)%241 if x < 900 else 7)
# the value is read and dropped
f('drop', 2, 'if(x<48) (void)*(const volatile b*)&fog[(x*x)>>6]; return x^y;', 'x ^^^ y', lambda x, y: x ^ y)
f('ledger2', 1, 'return x<1900?book[x]:7;', 'if x < 1900 then (31*x+5)%239 else 7', lambda x: (31*x+5)%239 if x < 1900 else 7)
# p_*: the same code; the contract gives the range of x as well. Without that neither tool ever split the guarded ones into cases.
for n, l in dict(r_shift=60, own_scale=45, r_scale=60, own_loop=50, r_count=64, q_turns=50, ghost=48, drop=48, relay=60, ledger=900, ledger2=1900).items():
    f('p_' + n, *F[n][:4], l)
# s_*: the same code again; the contract names the value for each index, which RV2Lean can check after its split on the index
def chain(k, n, v): return ' '.join(f'if {k} = {i} then {v(i)} else' for i in range(n)) + ' 0'
def s(n, sh, l, v): f('s_' + n, *F[n][:2], chain(f'x*x/{2**sh}', (l-1)**2//2**sh + 1, v), F[n][3], l)
s('r_shift', 6, 60, lambda k: f'(y*{2**(5*k%16)})%4294967296')
s('r_count', 6, 64, lambda k: loop(1, 5*k%16)); s('q_turns', 5, 50, lambda k: loop(1, k%6))
s('r_scale', 2, 16, lambda k: f'(y*{(7*k+3)%251})%4294967296')
def turn4(k):
    t = 1
    for i in range(4): t = (t*5) ^ ((13*(k+i)+1) % 200)
    return t
s('own_loop', 5, 50, turn4)
# labels: the value does not reach the result; veil_g and veil_bg have the range in a branch only, veil_p and veil_b in the contract
VEIL = 'if(x<%d&&*(const volatile b*)&fog[(x*x)>>%d]==24) return x+1; __asm__ volatile(""); return x+1;'
f('veil_g', 1, 'if(x<12) (void)*(const volatile b*)&fog[(x*x)>>2]; return x>>2;', 'x/4', lambda x: x//4)
f('veil_p', 1, '(void)*(const volatile b*)&fog[(x*x)>>6]; return x>>2;', 'x/4', lambda x: x//4, 40)
f('veil_bg', 1, VEIL % (12, 2), '(x+1)%4294967296', lambda x: (x+1)%M)
f('veil_b', 1, VEIL % (40, 6), 'x+1', lambda x: x+1, 40)
f('guard12', 1, 'return x<12?gain[(x*x)>>2]+x:0;', 'if x < 12 then (13*(x*x/4)+1)%200+x else 0', lambda x: (13*(x*x//4)+1)%200+x if x < 12 else 0)
f('ledger200', 1, 'return rows[x];', '(29*x+5)%241', lambda x: (29*x+5)%241, 200)
for n, (ps, body, *_) in F.items(): C += f'u cc2lean_{n}({"u x" if ps == 1 else "u x,u y"}){{{body}}}\n'
(O / 'own.c').write_text(C)
flags = ['-Os', '-ffreestanding', '-fno-builtin', '-ffunction-sections', '-fdata-sections']
target = ['--target=riscv32-unknown-elf', '-march=rv32imc', '-mabi=ilp32'] if tool == 'rv' else ['--target=wasm32']
sp.run(['clang', *flags, *target, '-c', O / 'own.c', '-o', '/tmp/lc2.o'], check=True)
random.seed(1); tests = {}
for n, (ps, body, post, model, lim) in F.items():
    d = EX / n; d.mkdir(exist_ok=True); v = ['x', 'y'][:ps]
    (d / 'contract.json').write_text(json.dumps({'id': n, 'params': [{'name': a, 'kind': 'u32'} for a in v], 'returns': 'u32'}) + '\n')
    pre = ' && '.join([f'decide (s{a}.toNat < 2^32)' for a in v] + ([f'decide (sx.toNat < {lim})'] if lim else []))
    let = '; '.join(f'let {a} := s{a}.toNat' for a in v)
    (d / 'Contract.lean').write_text(f'''import CC2Lean
open CC2Lean
namespace {n}
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [{", ".join("s" + a for a in v)}], [] => {pre}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [{", ".join("s" + a for a in v)}], [] => {let}; o.ret.toNat == ({post})
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[{", ".join("1" * ps)}], []⟩, by decide⟩
end {n}
''')
    if tool == 'rv': sp.run(['ld.lld', '--no-relax', '--gc-sections', '-m', 'elf32lriscv', '-Ttext=0x20000', '-e', f'cc2lean_{n}', '/tmp/lc2.o', '-o', d / 'x.elf'], check=True)
    else: sp.run(['wasm-ld', '--no-entry', '--gc-sections', '--strip-debug', f'--export=cc2lean_{n}', '--export=__heap_base', '/tmp/lc2.o', '-o', d / 'x.wasm'], check=True)
    xs = list(range(lim or 1000)) + ([] if lim else [random.randrange(M) for _ in range(200)] + [M-1, M//2])
    tests[n] = [(a, model(*a)) for x in xs for a in [[x] + [random.choice([0, 1, M-1, random.randrange(M)]) for _ in range(ps-1)]]]
if tool == 'rv':
    from unicorn import Uc, UC_ARCH_RISCV, UC_MODE_RISCV32
    from unicorn.riscv_const import *
    from elftools.elf.elffile import ELFFile
    for n, t in tests.items():
        uc = Uc(UC_ARCH_RISCV, UC_MODE_RISCV32); ef = ELFFile(open(EX / n / 'x.elf', 'rb')); uc.mem_map(0x10000, 0x40000)
        for s in ef.iter_segments():
            if s['p_type'] == 'PT_LOAD': uc.mem_write(s['p_vaddr'], s.data())
        for a, want in t:
            uc.reg_write(UC_RISCV_REG_SP, 0x4f000); uc.reg_write(UC_RISCV_REG_RA, 0x4ff00)
            uc.reg_write(UC_RISCV_REG_A0, a[0]); uc.reg_write(UC_RISCV_REG_A1, a[-1])
            uc.emu_start(ef['e_entry'], 0x4ff00, count=5000)
            got = uc.reg_read(UC_RISCV_REG_A0) % M
            assert got == want, (n, a, got, want)
else:
    js = '''const fs=require('fs');const [d,p]=process.argv.slice(1);for(const [n,t] of Object.entries(JSON.parse(fs.readFileSync(p)))){
const e=new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(d+'/'+n+'/x.wasm'))).exports;
for(const [a,w] of t){const g=e['cc2lean_'+n](...a.map(x=>x|0))>>>0;if(g!==w){console.log('DIFFERS',n,a,g,w);process.exit(1)}}}'''
    pathlib.Path('/tmp/lc2.json').write_text(json.dumps(tests)); sp.run(['node', '-e', js, str(EX), '/tmp/lc2.json'], check=True)
print(tool, len(F), 'functions, models agree with the code on', sum(map(len, tests.values())), 'inputs')
