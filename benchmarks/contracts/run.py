#!/usr/bin/env python3
"""Measure RV2Lean on a frozen CC2Lean cohort and write its scorecard row.

    python3 benchmarks/contracts/run.py COHORT --out DIR --row ROW.json

COHORT is a folder like dev-v1/: contracts/<side>/<id>/, samples/<id>.bin, kit/support/ and one JSON
file that lists the functions with their projects. The README next to this file says what is measured."""
import argparse, collections, concurrent.futures as cf, hashlib, json, os, pathlib, queue, random, re, shutil, struct, subprocess as sp, sys, time, traceback

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT / 'tools'))
import contract as prover
from judge import judge
from machine import Call, Elf, Reference, WIDTH

RUST = 'riscv32imc-unknown-none-elf'
ABSENT = 0x10F00000     # address of a symbol that neither the target nor the kit defines
CLANG, LLD = os.environ.get('CLANG', 'clang-18'), os.environ.get('LLD', 'ld.lld-18')
LIMIT, MEMORY = 300, 6  # seconds for one stage, GB
# labels of a proof, each with the field for the number of samples in its `pre`. They are counted apart and never added up
PROVED = {'unconditional': 'admitted', 'start-data': 'admitted_start_data', 'conditional': 'admitted_conditional'}
CONTRADICTED = 'the original code breaks its documentation on an intended input'
SEARCH = 90             # seconds for the search for a contradiction


def sha(x):
    return hashlib.sha256(x.read_bytes() if isinstance(x, pathlib.Path) else x).hexdigest()


def output(*c, cwd=None):
    r = sp.run([str(x) for x in c], capture_output=True, text=True, cwd=cwd)
    if r.returncode:
        raise RuntimeError((r.stderr or r.stdout).strip()[-1500:])
    return r.stdout


class Cohort:
    def __init__(self, folder):
        self.root = folder
        lists = [j for j in (json.loads(p.read_text()) for p in sorted(folder.glob('*.json'))) if isinstance(j, dict) and 'functions' in j]
        if len(lists) != 1:
            raise SystemExit(f'{folder}: expected one JSON file with "functions", found {len(lists)}')
        self.index = lists[0]
        self.about = {f['id']: f for f in self.index['functions']}
        self.dirs = {p.parent.name: p.parent for p in folder.glob('contracts/*/*/contract.json')}
        self.names = sorted(self.about)

    def fetch(self, src):
        """The pinned project sources."""
        for name, p in self.index['projects'].items():
            d = src / name
            if (d / '.git/fetched').exists() or (d.exists() and not (d / '.git').exists()):
                continue
            if d.exists():      # never delete a clone that this command didn't make, or didn't finish
                raise SystemExit(f'{d} is a clone without the mark .git/fetched. Move it away, or create the mark if it is at {p["commit"]}')
            d.mkdir(parents=True)
            for c in (['init', '-q'], ['remote', 'add', 'origin', p['url']], ['fetch', '-q', '--depth', '1', 'origin', p['commit']], ['checkout', '-q', 'FETCH_HEAD']):
                output('git', '-C', d, *c)
            (d / '.git/fetched').touch()


class Toolchain:
    """clang and rustc with the flags of the cohort's kit/check.py."""

    def __init__(self, cohort, src):
        self.cohort, self.src = cohort, src
        lib = pathlib.Path(output('rustc', '--print', 'sysroot').strip()) / 'lib/rustlib' / RUST / 'lib'
        self.runtime, = lib.glob('libcompiler_builtins-*.rlib')
        self.headers = output(CLANG, '-print-resource-dir').strip() + '/include'

    def build(self, name, out):
        d, support = self.cohort.dirs[name], self.cohort.root / 'kit/support'
        contract, entry, elf = json.loads((d / 'contract.json').read_text()), f'cc2lean_{name}', out / 'image.elf'
        if (d / 'shim.rs').exists():
            output('rustc', '--edition=2021', '--crate-type=staticlib', '-Cpanic=abort', '-Copt-level=s', '--target', RUST, '-Awarnings',
                   f'--remap-path-prefix={d}=/contract', d / 'shim.rs', '-o', out / 'shim.a')
            inputs = [out / 'shim.a']
        else:
            project = self.src / self.cohort.about[name]['project']
            inc = ['-I' + str(d / x[2:] if x.startswith('@/') else (project / x).resolve()) for x in contract.get('include', [])]
            for s, o in ((d / 'shim.c', 'shim.o'), (support / 'support.c', 'support.o')):
                output(CLANG, '-Os', '-fno-builtin', '--target=riscv32-unknown-elf', '-march=rv32imc', '-mabi=ilp32', '-std=gnu11', '-ffreestanding',
                       '-nostdinc', '-isystem', support / 'include', '-isystem', self.headers, '-DNDEBUG',
                       *['-D' + x for x in contract.get('defines', [])], *inc, '-w', '-c', s, '-o', out / o)
            inputs = [out / 'shim.o', out / 'support.o', self.runtime]
        link = [LLD, '-m', 'elf32lriscv', '-static', '--gc-sections', '--build-id=none', '--error-limit=0', '-T', HERE / 'image.ld',
                '-e', entry, '-u', entry, *inputs, '-o', elf]
        r = sp.run([str(x) for x in link], capture_output=True, text=True)
        absent = sorted(set(re.findall(r'undefined symbol: (\S+)', r.stderr)))
        if r.returncode and not absent:
            raise RuntimeError(r.stderr[-1500:])
        if absent:
            output(*link, *[f'--defsym={x}={ABSENT:#x}' for x in absent])
        return elf, absent


def load(name, out, module):
    """Compile one Lean module of this function's folder."""
    env = dict(os.environ, LEAN_PATH=f'{ROOT}/.lake/build/lib/lean:{out}', LEAN_NUM_THREADS='2')
    r, log = prover.lean(['-o', out / f'{module}.olean', out / f'{module}.lean'], out, env, out / f'{module}.log', LIMIT, MEMORY)
    if r != 0:
        raise RuntimeError(f'{module}: {r if isinstance(r, str) else prover.first_error(log)}')


def bring_in(name, elf, out, cpus):
    """Measure 2: the tool's own import of everything the entry can reach, checked by Lean."""
    f = out / f'S{name}.lean'
    f.unlink(missing_ok=True)
    r, log = prover.limited(['python3', ROOT / 'tools/lift.py', elf.path, f, '--name', f'S{name}', '--symbol', f'cc2lean_{name}', '--reached',
                             '--state-only', '--report', f.with_suffix('.json')], ROOT, dict(os.environ), out / 'import.log', LIMIT, MEMORY, cpus)
    if r != 0:
        raise RuntimeError(r if isinstance(r, str) else log.strip().split('rv2lean: ')[-1][-500:])
    text = f.read_text()
    rows = [(int(a, 16), int(w, 16), int(n)) for a, w, n in re.findall(r'^    ⟨(0x[0-9a-f]+), (0x[0-9a-f]+), ([24]), ', text, re.M)]
    if f'ELF SHA-256 {sha(elf.raw)}' not in text or not rows or any(w.to_bytes(n, 'little') != elf.code(a, n) for a, w, n in rows):
        raise RuntimeError('the imported bytes are not the bytes of the file')


class Runs:
    """Runs of the imported model, judged by the contract in Lean and compared with the reference."""

    def __init__(self, name, contract, elf, out, cpus):
        self.name, self.params, self.out, self.cpus = name, contract['params'], out, cpus
        self.width, self.reference = WIDTH[contract['returns']], Reference(elf)
        (out / 'base.bin').write_bytes(self.reference.base)
        load(name, out, f'S{name}')

    def model(self, calls, which, limit):
        cases = self.out / f'{which}.txt'
        cases.write_text(''.join(c.line(self.width) + '\n' for c in calls))
        env = dict(os.environ, LEAN_PATH=f'{ROOT}/.lake/build/lib/lean:{self.out}')
        r, log = prover.limited([ROOT / '.lake/build/bin/contract-replay', f'S{self.name}', f'S{self.name}', f'Contract{self.name}', f'{self.name}.contract',
                                 self.out / 'base.bin', cases, which], self.out, env, self.out / f'{which}.log', limit, MEMORY, self.cpus)
        lines = log.split('\n')[:-1]
        return r, [x for x in lines if x == 'outside pre' or x.count('|') == 7]

    def compare(self, samples):
        """Measure 3. Also the first look for a contradiction: a sample in `pre` that ends outside `post`."""
        calls = [Call(self.name, k, self.params, s) for k, s in enumerate(samples)]
        r, lines = self.model(calls, 'all', LIMIT)
        why, broken = collections.Counter(), None
        for c, line in zip(calls, lines):
            d = self.reference.differs(c, line)
            why[d] += 1
            broken = broken or (None if d else breaks(c, line))
        if len(lines) < len(calls):
            why[f'no result from the model: {r}'] += len(calls) - len(lines)
        return why.pop('', 0), dict(why), broken

    def given(self, sample):
        """An input given by hand, held to the same test as one that the search finds."""
        c = Call(self.name, 200, self.params, sample)
        r, lines = self.model([c], 'given', LIMIT)
        b = breaks(c, lines[0]) if lines and lines[0] != 'outside pre' else None
        return b if b and not self.reference.differs(c, lines[0]) else None

    def search(self, samples, kinds, limit=SEARCH):
        """An input in `pre` whose run ends outside `post`. The inputs are changed samples, chosen without looking at the function."""
        rng, end, tried = random.Random(f'cc2lean-search:{self.name}'), time.time() + limit, 0
        while time.time() < end - 5:
            calls = []
            while len(calls) < 2000:
                try:
                    calls.append(Call(self.name, 200 + len(calls), self.params, vary(rng, samples, kinds)))
                except ValueError:
                    pass
            r, lines = self.model(calls, 'intended', end - time.time())
            for c, line in zip(calls, lines):
                if line == 'outside pre':
                    continue
                tried += 1
                b = breaks(c, line)
                if b and not self.reference.differs(c, line):
                    return b, tried
        return None, tried


def breaks(call, line):
    """The evidence, if the model's run of an input in `pre` traps or returns outside `post`."""
    x, n, pc, regs, size, diff, pre, post = line.split('|')
    if pre != 'true' or x == 'exhausted' or (x == 'return' and post == 'true'):
        return None
    regs = regs.split(',')
    return {'scalars': call.scalars, 'regions': [r.hex() for r in call.regions], 'exit': x, 'a0': int(regs[10]), 'a1': int(regs[11])}


def vary(rng, samples, kinds):
    """A frozen sample with one to three changes: edge values of a scalar, or cut, grown or overwritten regions."""
    scalars, regions = rng.choice(samples)
    scalars, regions = list(scalars), [bytes(r) for r in regions]
    widths = [8 * WIDTH[k] for k in kinds if k != 'region']

    def edge(w):
        v = rng.choice([rng.randrange(17), (1 << rng.randrange(w + 1)) + rng.randrange(-2, 3), -1 - rng.randrange(4), rng.getrandbits(w),
                        rng.choice([10, 100, 1000]) + rng.randrange(-1, 2)] + [len(r) + rng.randrange(-1, 2) for r in regions])
        return v % (1 << w)
    for _ in range(rng.randrange(1, 4)):
        if scalars and (not regions or rng.random() < .5):
            k = rng.randrange(len(scalars))
            scalars[k] = edge(widths[k])
        elif regions:
            k = rng.randrange(len(regions))
            r = bytearray(regions[k])
            old, at = len(r), rng.randrange(len(r) + 1)
            n = rng.choice([1, 1, 2, 4, 8, rng.randrange(1, 17)])
            new = bytes(rng.choice([0, 1, 0x20, 0x30, 0x39, 0x7f, 0x80, 0xff, rng.randrange(256)]) for _ in range(n))
            if rng.random() < .3:
                new = new[:1] * n
            how = rng.randrange(4)
            if how == 0:
                del r[at:at + n]
            elif how == 1:
                r[at:at] = new
            elif how == 2:
                r[at:at + n] = new[:max(0, old - at)]
            else:
                r = bytearray(rng.choice(samples)[1][k])
            regions[k] = bytes(r)
            for j, v in enumerate(scalars):     # a scalar that held the old length follows
                if v == old and len(r) != old and rng.random() < .8:
                    scalars[j] = len(r)
    return scalars, regions


ADMITTED = '''import {module}
open CC2Lean
/-- The frozen inputs: every scalar as 8 little-endian bytes, then every region as a 4-byte length and its bytes. -/
def read (b : ByteArray) : Array In := Id.run do
  let word (p n : Nat) : Nat := (List.range n).foldr (fun j v => b[p + j]!.toNat + 256 * v) 0
  let mut p := 0
  let mut out := #[]
  while p < b.size do
    let mut sc := #[]
    for _ in [0:{scalars}] do
      sc := sc.push (BitVec.ofNat 64 (word p 8)); p := p + 8
    let mut rg := #[]
    for _ in [0:{regions}] do
      let n := word p 4
      rg := rg.push ((List.range n).map fun j => BitVec.ofNat 8 b[p + 4 + j]!.toNat); p := p + 4 + n
    out := out.push ⟨sc.toList, rg.toList⟩
  return out
#eval show IO Unit from do
  let xs := read (← IO.FS.readBinFile "{samples}")
  IO.println s!"admitted {{(xs.filter {name}.contract.pre).size}} of {{xs.size}}"
'''


def admitted(name, out, kinds, samples):
    """Measure 6: how many frozen inputs satisfy `pre`, evaluated by Lean."""
    n = kinds.count('region')
    f = out / f'Admitted{name}.lean'
    f.write_text(ADMITTED.format(module=f'Contract{name}', name=name, scalars=len(kinds) - n, regions=n, samples=samples))
    r = sp.run(['lean', f], cwd=out, env=dict(os.environ, LEAN_PATH=f'{ROOT}/.lake/build/lib/lean:{out}'), capture_output=True, text=True)
    text = r.stdout.split()
    if r.returncode or text[2:] != ['of', '200']:
        raise RuntimeError(f'cannot evaluate the samples: {r.stdout}{r.stderr}')
    return int(text[1])


def keep(out, evidence):
    """The breaking input stays in the work folder. It may show a fault of another project, so the row never holds it."""
    (out / 'evidence.json').write_text(json.dumps(evidence, indent=1) + '\n')


def refutation(d, path, out, evidence, limit, cpus):
    """A Lean proof of `¬ Meets target contract` from the breaking input."""
    r = prover.refute(d, path, out, (evidence['scalars'], [bytes.fromhex(x) for x in evidence['regions']]), limit, MEMORY, cpus=cpus)
    if not r['refuted']:
        raise RuntimeError(r['cause'].removeprefix('refutation: '))
    return {'theorem': r['theorem'], 'module_sha256': r['module_sha256']}


def refutation_judged(d, path, out, sha256, cpus):
    """The separate judge on that proof. It gives the frame of the claim."""
    why, chosen = judge(d, path, out, LIMIT, MEMORY, cpus, refuted=True)
    if why or chosen['elf_sha256'] != sha256:
        raise RuntimeError('the separate judge refuses the refutation')
    return chosen['frame']


PLAIN = {'contract_arith': 'proof: an arithmetic goal at the end of a path stays open',
         'no small range': 'symbolic run: no small range for a value that is used as an address or a bound',
         'may be shorter than': 'symbolic run: the length of a region is not derived',
         "outside the file's data": 'symbolic run: an address is not in a region, the frame or the data of the file',
         'trap instruction': 'symbolic run: a path is not followed to its end'}


def plain(cause):
    """The first obstacle without terms of the contract or addresses. The full text stays in the work folder."""
    for part, text in PLAIN.items():
        if part in cause:
            return text
    stage, _, rest = cause.partition(': ')
    if stage in ('build', 'import', 'contract', 'load', 'compare', 'admit', 'search', 'judge', 'given', 'refute'):
        return f"{stage}: {rest if re.match(r'time limit$|memory limit of \d+ GB$', rest) else 'this stage failed'}"
    if stage in ('symbolic run', 'proof', 'the contract does not elaborate') and not re.match(r'time limit$|memory limit of \d+ GB$', rest):
        steps = re.match(r'more than \d+ symbolic steps', rest)
        return f"{stage}: {steps[0] if steps else 'Lean stops with an error'}"
    if stage in ('symbolic run', 'proof', 'the contract does not elaborate'):
        return cause
    if cause.startswith('assumes start values'):
        return 'assumes start values of writable data, and not exactly those of the writable sections'
    if cause.startswith('assumes that the writable data'):
        return 'assumes that writable data still holds its start value'
    if not cause or cause in PLAIN.values():
        return cause
    return 'the ELF has no symbol for this contract' if 'no function symbol' in cause else 'a stage failed'


def one(cohort, tools, name, out, cpus):
    """The row of one function. A stage that fails leaves its cause, and the later ones still run where they can."""
    row = {'import': False, 'agree': 0, 'admitted': 0, 'label': 'unsupported', 'cause': '', 'seconds': {}}
    shutil.rmtree(out, ignore_errors=True)
    out.mkdir(parents=True)

    def stage(what, f):
        t = time.time()
        try:
            return f(), ''
        except (Exception, SystemExit) as e:
            (out / f'{what}.error').write_text(traceback.format_exc())
            return None, f'{what}: {type(e).__name__ + ": " if not isinstance(e, RuntimeError) else ""}{" ".join(str(e).split())[:400]}'
        finally:
            row['seconds'][what] = round(time.time() - t, 1)
    if name not in cohort.dirs:
        return {**row, 'cause': 'no contract in the cohort'}
    d, samples_file = cohort.dirs[name], cohort.root / 'samples' / f'{name}.bin'
    contract = json.loads((d / 'contract.json').read_text())
    kinds = [p['kind'] for p in contract['params']]
    samples = prover.read_samples(samples_file, kinds)
    built, cause = stage('build', lambda: tools.build(name, out))
    if cause:
        return {**row, 'cause': plain(cause)}
    path, absent = built
    elf = Elf(path)
    elf.path = path
    row['elf_sha256'] = sha(elf.raw)
    if absent:
        row['absent_symbols'] = len(absent)
        (out / 'absent.txt').write_text('\n'.join(absent) + '\n')
    _, no_import = stage('import', lambda: bring_in(name, elf, out, cpus))
    row['import'] = not no_import
    # The proof, its witness, the search for a breaking input and the refutation share LIMIT seconds. The other stages
    # (build, import, comparison with the reference, the judge, counting samples) are measurements and have their own limit.
    spent = 0

    def left():
        return LIMIT - spent

    def shared(what, f):
        nonlocal spent
        try:
            return stage(what, f)
        finally:
            spent += row['seconds'][what]
            row['seconds']['together'] = round(spent, 1)
    evidence = runs = source = None

    def compiled():
        bad = prover.compile_contract(d, out, LIMIT, MEMORY, cpus)
        if bad:
            raise RuntimeError(bad)
    if row['import']:
        _, bad = stage('contract', compiled)
        runs, bad = (None, bad) if bad else stage('load', lambda: Runs(name, contract, elf, out, cpus))
        compared, bad = stage('compare', lambda: runs.compare(samples)) if runs else (None, bad)
        row['agree'], why, evidence = compared or (0, bad, None)
        if why:
            row['disagree'] = sum(why.values()) if isinstance(why, dict) else plain(why)
            (out / 'disagree.json').write_text(json.dumps(why, indent=1) + '\n')
        source = 'sample' if evidence else None
    given = prover.given_input(os.environ.get('CC2LEAN_COUNTEREXAMPLES'), name)
    if runs and not evidence and given:
        evidence, _ = shared('given', lambda: runs.given(given))
        source = 'given' if evidence else None

    def refute():
        """With a breaking input, the label is `contradicted`. `lean_refuted` says whether Lean proved the negation in the time left."""
        keep(out, evidence)
        proof, bad = shared('refute', lambda: refutation(d, path, out, evidence, left(), cpus)) if left() >= 1 else (None, 'refute: time limit')
        frame, refused = stage('judge', lambda: refutation_judged(d, path, out, row['elf_sha256'], cpus)) if proof else (None, bad)
        row.update(label='contradicted', cause=CONTRADICTED, input=source, lean_refuted=bool(frame), **({**proof, 'frame': frame} if frame else {'refute_cause': plain(refused)}))
        return bool(frame)
    # A sample or a given input already breaks the contract: no proof exists, so the time goes to the refutation first.
    if evidence and refute():
        return row
    r, _ = shared('prove', lambda: prover.prove(d, path, out, left(), MEMORY, samples=samples_file, cpus=cpus)) if left() >= 1 else ({'label': 'inconclusive', 'cause': 'proof: time limit'}, '')
    r = r or {'label': 'inconclusive', 'cause': (out / 'prove.error').read_text()[-300:]}
    if 'any_data' in r:     # why the claim without start values has no proof
        row['any_data'] = 'proved' if r['any_data'] == 'proved' else plain('proof: ' + r['any_data'])
    if r['label'] in PROVED:
        row.update(label=r['label'], cause=plain(r['cause']), theorem=f'RV2Lean.Meets{name}.meets', module_sha256=r['module_sha256'])
        for k in ('lean_refuted', 'refute_cause', 'input'):
            row.pop(k, None)
        if evidence:
            return {**row, 'label': 'inconclusive', 'cause': 'FAULT IN THE TOOL: proved, and a sample breaks the contract'}
        judged, bad = stage('judge', lambda: judge(d, path, out, LIMIT, MEMORY, cpus))
        if bad or judged[0] or judged[1]['class'] != r['label'] or judged[1]['elf_sha256'] != row['elf_sha256']:
            return {**row, 'label': 'inconclusive', 'cause': 'the separate judge refuses the theorem'}
        row['frame'] = judged[1]['frame']
        n, bad = stage('admit', lambda: admitted(name, out, kinds, samples_file))
        row[PROVED[r['label']]] = n or 0
        if bad:
            row['cause'] = '; '.join(x for x in (row['cause'], plain(bad)) if x)
        return row
    if evidence:        # contradicted, and neither a refutation nor a proof was found
        return row
    row.update(label=r['label'], cause=plain(r['cause']))
    if runs:            # the search has what the proof attempt left, and the refutation what the search left
        if left() > 10:
            found, bad = shared('search', lambda: runs.search(samples, kinds, min(SEARCH, left())))
            evidence, row['searched'] = found or (None, plain(bad))
            source = 'searched' if evidence else None
        else:
            row['searched'] = 'search: time limit'
    if evidence:
        refute()
    elif no_import:
        row.update(label='unsupported', cause=f"{plain(no_import)}; {plain(r['cause'])}")
    return row


def main():
    p = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    p.add_argument('cohort', type=pathlib.Path, help='folder like dev-v1/')
    p.add_argument('--out', type=pathlib.Path, required=True, help='work folder for images, Lean modules and logs')
    p.add_argument('--row', type=pathlib.Path, required=True, help='the result file')
    p.add_argument('--sources', type=pathlib.Path, help='project sources, fetched into OUT/src by default')
    p.add_argument('--only', nargs='*', help='some functions, for a trial. The row then holds only these')
    a = p.parse_args()
    cohort, out = Cohort(a.cohort.resolve()), a.out.resolve()
    src = (a.sources or out / 'src').resolve()
    out.mkdir(parents=True, exist_ok=True)
    git = lambda *x: output('git', '-C', ROOT, *x).strip()
    commit = git('rev-parse', 'HEAD')
    if git('status', '--porcelain', '--untracked-files=no') and not a.only:
        raise SystemExit('commit first: the row names one commit')
    cohort.fetch(src)
    print('building RV2Lean', flush=True)
    sp.run(['lake', 'build', 'RV2Lean.ContractLeaf', 'RV2Lean.ContractWitness', 'RV2Lean.ContractRefute', 'RV2Lean.ContractStart', 'RV2Lean.Reached', 'RV2Lean.Rules', 'CC2Lean', 'contract-replay', 'contract-step', 'contract-judge'], cwd=ROOT, check=True)
    tools = Toolchain(cohort, src)
    forms = out / 'forms.json'
    if not a.only:
        with open(out / 'forms.log', 'w') as log:
            sp.run([sys.executable, HERE / 'forms.py', ROOT / '.lake/build/bin/contract-step', out, forms], check=True, stdout=log)
    cores, slots = sorted(os.sched_getaffinity(0)), queue.Queue()
    for k in range(2):      # two functions at a time, two cores each
        slots.put(','.join(map(str, cores[2 * k:2 * k + 2])) if len(cores) >= 4 else None)

    def job(name):
        cpus = slots.get()
        try:
            r = one(cohort, tools, name, out / name, cpus)
        except (Exception, SystemExit):
            r = {'import': False, 'agree': 0, 'admitted': 0, 'label': 'unsupported', 'cause': 'the runner failed on this function'}
            (out / f'{name}.crash').write_text(traceback.format_exc())
        finally:
            slots.put(cpus)
        (out / 'rows').mkdir(exist_ok=True)
        (out / 'rows' / f'{name}.json').write_text(json.dumps(r, indent=1) + '\n')
        print(name, r['label'], 'import' if r['import'] else 'no import', r['agree'], r['admitted'], r.get('seconds'), r['cause'][:160], flush=True)
        return r
    names = a.only or cohort.names
    with cf.ThreadPoolExecutor(2) as ex:
        functions = dict(zip(names, ex.map(job, names)))
    side = {'dev': 'development', 'heldout': 'held-out'}.get(cohort.index.get('side'), cohort.index.get('side', ''))
    row = {'scorecard': 1.1, 'scorecard_date': '2026-12-31', 'tool': 'RV2Lean', 'profile': 'RV32IMC', 'side': side, 'commit': commit,
           'command': 'python3 benchmarks/contracts/run.py COHORT --out DIR --row ROW.json',
           'evidence': f'https://github.com/ANRGUSC/rv2lean/tree/{commit}',
           'toolchain': [output(CLANG, '--version').split('\n')[0], output(LLD, '--version').strip(), output('rustc', '-V').strip(), output('lean', '--version').strip()],
           **({'forms': {k: json.loads(forms.read_text())[k] for k in ('total', 'modelled', 'validated')}} if not a.only else {}),
           'functions': functions,
           'classes': {'unconditional': sum(r['label'] == 'unconditional' for r in functions.values()), 'start_data': sum(r['label'] == 'start-data' for r in functions.values()),
                       'refuted_in_lean': sum(bool(r.get('lean_refuted')) for r in functions.values())},
           'notes': ['contradicted: an input that satisfies pre was run on the imported model and in Unicorn, both agree, and Lean evaluates post to false. '
                     f'The inputs are the frozen samples and random changes of them, for at most {SEARCH} seconds and only in the time that the proof attempt left of its {LIMIT} seconds. The search looks at neither the function nor the contract text, so it can miss a contradiction. An input from the file named by CC2LEAN_COUNTEREXAMPLES passes the same test first. '
                     'input says where the input came from: a frozen sample, the given file, or the search. lean_refuted: Lean checked a proof of ¬ Meets target contract from that input, and the separate judge accepted the statement and its axioms. Where it is false, there is no Lean proof of the failure. The input is not published']}
    a.row.parent.mkdir(parents=True, exist_ok=True)
    a.row.write_text(json.dumps(row, indent=1) + '\n')
    print(dict(collections.Counter(x['label'] for x in functions.values())), 'import', sum(x['import'] for x in functions.values()),
          'agree', sum(x['agree'] == 200 for x in functions.values()))


if __name__ == '__main__':
    main()
