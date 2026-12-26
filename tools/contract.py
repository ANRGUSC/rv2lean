"""Prove that the exact RV32IMC bytes of a compiled shim meet a frozen CC2Lean contract.

    bin/rv2lean prove-contract CONTRACT_DIR --elf image.elf --out DIR

The search is untrusted. Lean checks the module that comes out, and the answer is only as
good as `lean` on that module. See docs/prove-contract.md."""
import argparse, hashlib, io, json, os, pathlib, re, shutil, signal, subprocess as sp, sys, time
from elftools.elf.elffile import ELFFile

ROOT = pathlib.Path(__file__).resolve().parent.parent
KINDS = ('u8', 'u16', 'u32', 'u64', 'i8', 'i16', 'i32', 'i64', 'region')


class Image:
    def __init__(self, path):
        self.raw = pathlib.Path(path).read_bytes()
        e = ELFFile(io.BytesIO(self.raw))
        if e['e_machine'] != 'EM_RISCV' or e.elfclass != 32:
            raise SystemExit('prove-contract: not an RV32 executable')
        self.sha = hashlib.sha256(self.raw).hexdigest()
        self.entry = e['e_entry']
        self.code, self.data = None, []
        for s in e.iter_segments():
            if s['p_type'] != 'PT_LOAD' or not s['p_memsz']:
                continue
            g = (s['p_vaddr'], s['p_memsz'], s.data())
            if s['p_flags'] & 1:
                if self.code:
                    raise SystemExit('prove-contract: more than one code segment')
                self.code = g
            else:
                self.data.append(g)
        self.symbols = {}
        t = e.get_section_by_name('.symtab')
        for s in t.iter_symbols() if t else ():
            if s['st_info']['type'] == 'STT_FUNC':
                self.symbols[s.name] = s['st_value']


def number(data):
    """A little-endian number. Lean reads one long literal slowly, so long ones are cut in parts."""
    part = 4096
    if len(data) <= part:
        return f'{int.from_bytes(data, "little"):#x}'
    half = (len(data) // part + 1) // 2 * part
    return f'({number(data[:half])} ||| {number(data[half:])} <<< {8 * half})'


def seg(g):
    base, size, data = g
    return f'⟨{base:#x}, {size}, {number(data)}⟩'


def definitions(text, name):
    """Names of the contract's own definitions, for unfolding. The text itself is not changed."""
    return [f'{name}.{d}' for d in re.findall(r'^\s*(?:@\[[^\]]*\]\s*)?(?:def|abbrev)\s+(\w+)', text, re.M)]


def module(image, contract, text, module_name, data, frame, probe, steps, entry):
    name = contract['id']
    kinds = [p['kind'] for p in contract['params']]
    ret = contract['returns']
    vs = [f'v{k}' for k in range(sum(k != 'region' for k in kinds))]
    n = len(kinds) - len(vs)
    rs, ps = [f'r{k}' for k in range(n)], [f'p{k}' for k in range(n)]
    L = lambda xs: '[' + ', '.join(xs) + ']'
    i = f'⟨{L(vs)}, {L(rs)}⟩'
    B = lambda b: 'true' if b else 'false'
    unfold = ', '.join(definitions(text, name))
    args = ''.join(f' ({x} : BitVec 64)' for x in vs) + ''.join(f' ({x} : List (BitVec 8))' for x in rs) + ''.join(f' ({x} : Nat)' for x in ps)
    body = f'contract_probe {steps}' if probe else f'contract_run {steps} => contract_leaf [{unfold}]'
    cases = ''
    for l, h, xs in (('sc', 'h1', vs), ('rg', 'h2', rs), ('ps', 'h3', ps)):
        for k, x in enumerate(xs):
            cases += f'  obtain ⟨{x}, {l}{k + 1}, rfl, {h}{k + 1}⟩ := cons_of_length {h}{k or ""}\n'
        cases += f'  obtain rfl := nil_of_length {h}{len(xs) or ""}\n'
    out = f'''import RV2Lean.ContractLeaf
import {module_name}

/-! ELF SHA-256 {image.sha}
Contract SHA-256 {hashlib.sha256(text.encode()).hexdigest()} -/
open RV2Lean.Contract
set_option maxRecDepth 100000
set_option linter.all false
namespace RV2Lean.Meets{name}

/-- The bytes of the executable segment. -/
def code : Seg := {seg(image.code)}

def target : Target where
  code := code
  entry := {entry:#x}
  data := [{', '.join(f'⟨{seg(g)}, {B(l)}, {B(w)}⟩' for g, l, w in data)}]
  face := ⟨[{', '.join('.' + k for k in kinds)}], {'none' if ret == 'void' else 'some .' + ret}⟩
  frame := {frame}

set_option maxHeartbeats 0 in
theorem run{args} (s : Machine.RiscV.State)
    (hpre : {name}.contract.pre {i} = true) (e : Entry target {i} {L(ps)} s) :
    Goal (env target {name}.contract {i} {L(ps)} s) True (start target {i} {L(ps)} s) := by
  have f := hpre
  contract_facts [{unfold}] at f
  {body}

/-- The bytes meet the frozen contract. -/
theorem meets : Meets target {name}.contract := by
  apply Meets.of_run
  intro i ps s hpre e
  obtain ⟨sc, rg⟩ := i
  have h1 : sc.length = {len(vs)} := e.fit.count
  have h2 : rg.length = {len(rs)} := e.count
  have h3 : ps.length = {len(rs)} := (regions_length e.regions).trans e.count
{cases}  exact run {' '.join(vs + rs + ps)} s hpre e
'''
    if not probe:
        out += '\n#print axioms meets\n'
    return out + f'\nend RV2Lean.Meets{name}\n'


def lean(args, cwd, env, log, limit, memory):
    """Run Lean in its own process group under a time and memory limit."""
    t = time.time()
    with open(log, 'w') as f:
        p = sp.Popen(['lean', *map(str, args)], cwd=cwd, env=env, stdout=f, stderr=f, start_new_session=True)
        why = None
        while p.poll() is None:
            rows = sp.run(['ps', '-o', 'pgid=,rss=', '-A'], capture_output=True, text=True).stdout.splitlines()
            rss = sum(int(r.split()[1]) for r in rows if int(r.split()[0]) == p.pid)
            if rss > memory * 2 ** 20:
                why = f'memory limit of {memory} GB'
            elif time.time() - t > limit:
                why = 'time limit'
            if why:
                os.killpg(p.pid, signal.SIGKILL)
                p.wait()
                break
            time.sleep(.2)
    return why or p.returncode, pathlib.Path(log).read_text()


def stats(log):
    m = re.search(r'contract-run (\{.*\})', log)
    return json.loads(m[1]) if m else None


def first_error(log):
    m = re.search(r'error[^:]*: (.*?)(?=\n\S+\.lean:\d|\Z)', log, re.S)
    return ' '.join(m[1].split())[:400] if m else ' '.join(log.split())[:400]


AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def prove(contract_dir, elf, out, limit=300, memory=6, steps=40000, keep=True):
    t0 = time.time()
    left = lambda: max(1, limit - (time.time() - t0))
    d, out = pathlib.Path(contract_dir), pathlib.Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    contract = json.loads((d / 'contract.json').read_text())
    name = contract['id']
    text = (d / 'Contract.lean').read_text()
    image = Image(elf)
    entry = image.symbols.get(f'cc2lean_{name}', image.entry)
    row = {'id': name, 'elf_sha256': image.sha, 'label': 'inconclusive', 'cause': ''}

    def done(label, cause=''):
        row.update(label=label, cause=cause, seconds=round(time.time() - t0, 1))
        (out / f'{name}.json').write_text(json.dumps(row, indent=1) + '\n')
        return row

    env = dict(os.environ, LEAN_PATH=f'{ROOT}/.lake/build/lib/lean:{out}', LEAN_NUM_THREADS='2')
    shutil.copyfile(d / 'Contract.lean', out / f'Contract{name}.lean')     # the frozen text, unchanged
    r, log = lean(['-o', out / f'Contract{name}.olean', out / f'Contract{name}.lean'], out, env, out / f'{name}.contract.log', left(), memory)
    if r != 0:
        return done('unsupported', f'the contract does not elaborate: {r if isinstance(r, str) else first_error(log)}')
    probe = out / f'Probe{name}.lean'
    probe.write_text(module(image, contract, text, f'Contract{name}', [(g, True, True) for g in image.data], 4096, True, steps, entry))
    r, log = lean([probe], out, env, out / f'{name}.probe.log', left(), memory)
    s = stats(log)
    if not s:
        return done('inconclusive', f'symbolic run: {r if isinstance(r, str) else first_error(log)}')
    row['probe'] = s
    data = [(g, k in s['loaded'], k in s['written']) for k, g in enumerate(image.data) if k in s['loaded'] or k in s['written']]
    frame = (s['frame'] + 15) // 16 * 16
    m = out / f'Meets{name}.lean'
    m.write_text(module(image, contract, text, f'Contract{name}', data, frame, False, steps, entry))
    r, log = lean(['-o', out / f'Meets{name}.olean', m], out, env, out / f'{name}.log', left(), memory)
    row['run'] = stats(log)
    if r != 0:
        return done('inconclusive', f'proof: {r if isinstance(r, str) else first_error(log)}')
    ax = re.search(r"'\S*meets' (?:depends on axioms: \[(.*?)\]|does not depend)", log, re.S)
    used = {a.strip() for a in (ax[1] or '').split(',')} - {''} if ax else {'unknown'}
    row['axioms'] = sorted(used)
    if not used <= AXIOMS:
        return done('inconclusive', f'axioms beyond the standard three: {sorted(used - AXIOMS)}')
    row['module_sha256'] = hashlib.sha256(m.read_bytes()).hexdigest()
    return done('unconditional')


def main(argv=None):
    p = argparse.ArgumentParser(prog='rv2lean prove-contract', description=__doc__.split('\n')[0])
    p.add_argument('contract', help='directory with contract.json and Contract.lean')
    p.add_argument('--elf', required=True, help='linked RV32IMC executable of the compiled shim')
    p.add_argument('--out', default='build/contract', help='directory for the Lean module and the logs')
    p.add_argument('--limit', type=float, default=300, help='seconds for everything')
    p.add_argument('--memory', type=float, default=6, help='GB for one Lean process')
    p.add_argument('--steps', type=int, default=40000, help='symbolic instructions over all paths')
    a = p.parse_args(argv)
    row = prove(a.contract, a.elf, a.out, a.limit, a.memory, a.steps)
    print(json.dumps(row, indent=1))
    return 0 if row['label'] in ('unconditional', 'restricted') else 1


if __name__ == '__main__':
    sys.exit(main())
