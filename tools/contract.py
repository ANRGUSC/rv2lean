"""Prove that the exact RV32IMC bytes of a compiled shim meet a frozen CC2Lean contract.

    bin/rv2lean prove-contract CONTRACT_DIR --elf image.elf --out DIR

The search is untrusted. Lean checks the module that comes out, and the answer is only as
good as `lean` on that module. See docs/prove-contract.md."""
import argparse, hashlib, io, json, os, pathlib, re, shutil, signal, subprocess as sp, sys, time
from elftools.elf.elffile import ELFFile

ROOT = pathlib.Path(__file__).resolve().parent.parent


class Image:
    def __init__(self, path):
        self.raw = pathlib.Path(path).read_bytes()
        e = ELFFile(io.BytesIO(self.raw))
        if e['e_machine'] != 'EM_RISCV' or e.elfclass != 32:
            raise SystemExit('prove-contract: not an RV32 executable')
        self.sha = hashlib.sha256(self.raw).hexdigest()
        self.entry = e['e_entry']
        self.code, self.data, self.writable = None, [], set()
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
                if s['p_flags'] & 2:
                    self.writable.add(s['p_vaddr'])
        self.start, self.no_start = self.sections(e)
        self.symbols = {}
        t = e.get_section_by_name('.symtab')
        for s in t.iter_symbols() if t else ():
            if s['st_info']['type'] == 'STT_FUNC':
                self.symbols[s.name] = s['st_value']


    def sections(self, e):
        """The start data of the class `start-data`: every writable section, whole, as segments with the bytes of the load segment, in address order.
        Or none and the reason, for a file whose sections don't say this well."""
        out = []
        for s in sorted((s for s in e.iter_sections() if s['sh_flags'] & 3 == 3 and s['sh_size']), key=lambda s: s['sh_addr']):
            a, n = s['sh_addr'], s['sh_size']
            home = [g for g in [self.code, *self.data] if g and g[0] <= a and a + n <= g[0] + g[1]]
            if s['sh_flags'] & 0x400:
                return [], 'a writable section is thread-local'
            if len(home) != 1 or home[0][0] not in self.writable:
                return [], 'a writable section is not in one writable data segment'
            if out and a < out[-1][0] + out[-1][1]:
                return [], 'writable sections overlap'
            base, _, data = home[0]
            out.append((a, n, data[a - base:a - base + n]))
        return out, ''


def start_class(image, data):
    """The class of a theorem over `data`, a list of (segment, loaded, written), and what it assumes. The premise of `start-data` is the same for
    every function: all writable sections of the file hold their start values, each in full, and nothing else of the writable memory is assumed.
    The separate judge decides the class again, by `classOf` in RV2Lean/ContractStart.lean and with its own list of the sections."""
    places = [(g[0], g[1]) for g in [*image.data, *image.start] if g[0] in image.writable or g in image.start]
    held = {(g[0], g[1]) for g, loaded, _ in data if loaded and any(g[0] < b + n and b < g[0] + g[1] for b, n in places)}
    if not held:
        return 'unconditional', ''
    where = ', '.join(f'{b:#x}' for b, _ in sorted(held))
    if held == {(b, n) for b, n, _ in image.start}:
        return 'start-data', f'assumes that the writable data at {where} still holds its start value'
    return 'conditional', f'assumes start values at {where}: {image.no_start or "not exactly the writable sections of the file"}'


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


def read_samples(path, kinds):
    """Frozen inputs: every scalar as 8 little-endian bytes, then every region as a 4-byte length and its bytes."""
    raw, at, out = pathlib.Path(path).read_bytes(), 0, []
    while at < len(raw):
        scalars, regions = [], []
        for k in kinds:
            if k != 'region':
                scalars.append(int.from_bytes(raw[at:at + 8], 'little'))
                at += 8
        for k in kinds:
            if k == 'region':
                n = int.from_bytes(raw[at:at + 4], 'little')
                regions.append(raw[at + 4:at + 4 + n])
                at += 4 + n
        out.append((scalars, regions))
    return out


def candidates(samples, kinds):
    """Inputs to try as a witness: the shortest samples, or a few plain guesses if there are none."""
    if samples:
        size = lambda s: (sum(map(len, s[1])), sum(s[0]))
        return sorted(samples, key=size)[:3]
    regions = kinds.count('region')
    return [([k] * (len(kinds) - regions), [bytes(k)] * regions) for k in (0, 1, 2, 4, 8, 16)]


def placed(image, scalars, regions, frame):
    """One input as a Lean term, with addresses for its regions above the file, a stack pointer and a return address."""
    top = max(g[0] + g[1] for g in [image.code, *image.data])
    at, ps = (top + 4095) // 4096 * 4096, []
    for r in regions:
        ps.append(at)
        at += (len(r) + 31) // 16 * 16
    sp = at + frame
    ra = next(a for a in (0x1000, image.code[0] + image.code[1] + 4096 & ~1) if not image.code[0] <= a < image.code[0] + image.code[1])
    i = '⟨[' + ', '.join(f'{v:#x}#64' for v in scalars) + '], [' + ', '.join(
        '[' + ', '.join(f'{b}#8' for b in r) + ']' for r in regions) + ']⟩'
    return i, ps, sp, ra


def witness(image, name, inputs, frame):
    """A theorem that the premises of `meets` can hold: an input with `pre` and a state with `Entry`."""
    tries = []
    for scalars, regions in inputs:
        i, ps, sp, ra = placed(image, scalars, regions, frame)
        # 96 bytes hold the stack arguments of any interface with at most 16 words
        tries.append(f'exact ⟨{i}, {ps}, _, by decide +kernel, (show Room target {i} {ps} {sp} {ra} {sp + 96} by decide +kernel).entry⟩')
    return f'''
/-- The premises of `meets` can hold. -/
theorem inhabited : ∃ i ps s, {name}.contract.pre i = true ∧ Entry target i ps s := by
  first
''' + '\n'.join('  | ' + t for t in tries) + '\n'


def head(image, contract, text, module_name, data, frame, entry, space='Meets', more=''):
    """Imports, the bytes and the target. The judge writes the same text again from the ELF file."""
    name, kinds, ret = contract['id'], [p['kind'] for p in contract['params']], contract['returns']
    B = lambda b: 'true' if b else 'false'
    return f'''import RV2Lean.ContractLeaf
import RV2Lean.ContractWitness
{more}import {module_name}

/-! ELF SHA-256 {image.sha}
Contract SHA-256 {hashlib.sha256(text.encode()).hexdigest()} -/
open RV2Lean.Contract
set_option maxRecDepth 100000
set_option linter.all false
namespace RV2Lean.{space}{name}

/-- The bytes of the executable segment. -/
def code : Seg := {seg(image.code)}

def target : Target where
  code := code
  entry := {entry:#x}
  data := [{', '.join(f'⟨{seg(g)}, {B(l)}, {B(w)}⟩' for g, l, w in data)}]
  face := ⟨[{', '.join('.' + k for k in kinds)}], {'none' if ret == 'void' else 'some .' + ret}⟩
  frame := {frame}

'''


def module(image, contract, text, module_name, data, frame, probe, steps, entry, inputs=(), tables=False, way='', summaries=False):
    """`tables`: the first run has read a constant table at an index with many values, so the ends of paths try truth tables first.
    `way`: '' for the old way of running, 'rounds' for the run by rounds, 'ask' for a probe that stops where rounds could help.
    `summaries`: the run with loop summaries alone."""
    way = ' summaries' if summaries else (way and f' {way}')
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
    leaf = f'first | (intros; contract_truth) | contract_leaf [{unfold}]' if tables and (summaries or not way) else f'contract_leaf [{unfold}]'
    body = f'contract_probe {steps}{way}' if probe else f'contract_run {steps}{way} => {leaf}'
    cases = ''
    for l, h, xs in (('sc', 'h1', vs), ('rg', 'h2', rs), ('ps', 'h3', ps)):
        for k, x in enumerate(xs):
            cases += f'  obtain ⟨{x}, {l}{k + 1}, rfl, {h}{k + 1}⟩ := cons_of_length {h}{k or ""}\n'
        cases += f'  obtain rfl := nil_of_length {h}{len(xs) or ""}\n'
    out = head(image, contract, text, module_name, data, frame, entry) + f'''set_option maxHeartbeats 0 in
theorem run{args} (s : Machine.RiscV.State)
    (hpre : {name}.contract.pre {i} = true) (e : Entry target {i} {L(ps)} s) :
    Goal (env target {name}.contract {i} {L(ps)} s) True (start target {i} {L(ps)} s) := by
  have f := hpre
  contract_facts [{unfold}] at f
  all_goals {body}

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
        out += witness(image, name, inputs, frame)
        if not way:         # a run by rounds has them listed from the compiled module, see `axioms`
            out += '\n#print axioms meets\n#print axioms inhabited\n'
    return out + f'\nend RV2Lean.Meets{name}\n'


def axioms(name, out, env, limit, memory, cpus):
    """The axioms of the compiled proof, listed by a process of its own. In the process that made the proof the listing can take a minute
    for a run by rounds, because terms that are equal are not yet shared; from the compiled file it takes a second."""
    f = out / f'Axioms{name}.lean'
    f.write_text(f'import Meets{name}\n' + ''.join(f'#print axioms RV2Lean.Meets{name}.{x}\n' for x in ('meets', 'inhabited')))
    return lean([f], out, env, out / f'{name}.axioms.log', limit, memory, cpus)


def compile_contract(contract_dir, out, limit=300, memory=6, cpus=None):
    """Copy the frozen contract text into the work folder and compile it there. Always: a compiled contract that an earlier
    run left in the folder may be another contract. Returns why it failed, or an empty string."""
    d, out = pathlib.Path(contract_dir), pathlib.Path(out).resolve()
    name = json.loads((d / 'contract.json').read_text())['id']
    src, olean = out / f'Contract{name}.lean', out / f'Contract{name}.olean'
    out.mkdir(parents=True, exist_ok=True)
    olean.unlink(missing_ok=True)
    shutil.copyfile(d / 'Contract.lean', src)       # the frozen text, unchanged
    env = dict(os.environ, LEAN_PATH=f'{ROOT}/.lake/build/lib/lean:{out}', LEAN_NUM_THREADS='2')
    r, log = lean(['-o', olean, src], out, env, out / f'{name}.contract.log', limit, memory, cpus)
    if r != 0:
        olean.unlink(missing_ok=True)
        return f'the contract does not elaborate: {r if isinstance(r, str) else first_error(log)}'
    return ''


def resident(group):
    """Resident KB of a process group, from /proc. `ps` is missing in small containers."""
    page, total = os.sysconf('SC_PAGE_SIZE') // 1024, 0
    for f in pathlib.Path('/proc').glob('[0-9]*/stat'):
        try:
            x = f.read_text().rsplit(')', 1)[1].split()
        except OSError:         # the process has ended
            continue
        if int(x[2]) == group:
            total += int(x[21]) * page
    return total


def lean(args, *rest):
    return limited(['lean', *args], *rest)


def limited(cmd, cwd, env, log, limit, memory, cpus=None):
    """Run a command in its own process group under a time and memory limit."""
    t = time.time()
    with open(log, 'w') as f:
        p = sp.Popen([*(['taskset', '-c', cpus] if cpus else []), *map(str, cmd)], cwd=cwd, env=env, stdout=f, stderr=f, start_new_session=True)
        why = None
        while p.poll() is None:
            if resident(p.pid) > memory * 2 ** 20:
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


def start_data(image, loaded, written):
    """The target of a proof from start data: the constants that the run reads and all writable sections in the place of the writable segments. Where the
    sections don't say it well, the segments that the run uses, for a theorem that is `conditional`."""
    out = []
    for k, g in enumerate(image.data):
        parts = [s for s in image.start if g[0] <= s[0] < g[0] + g[1]] if g[0] in image.writable else []
        if parts:
            out += [(s, True, k in written) for s in parts]
        elif k in loaded or k in written:
            out.append((g, k in loaded, k in written))
    return out


# The proof tries loop summaries first if the dry run needs more than this share of the step limit and has unrolled a loop that has a summary (`spared`).
# A long run alone says little: if the values of a loop are numbers on each path, 300000 steps are proved in two minutes, and no summary fits.
LONG = 1 / 4
SUMMARIES = 2 / 3       # share of the time left for that attempt


ANY_DATA = 1 / 6         # share of the time left for a proof that assumes no start value of writable data, if the run reads one
ANY_DATA_LONG = 1 / 10   # the same after a long dry run, which has used much of the time


AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


OLD_WAY = 15        # seconds for the dry run in the old way where a run by rounds could help
ROUNDS = 180        # seconds for the dry run and the proof by rounds together; the old way gets what is left if they fail


def prove(contract_dir, elf, out, limit=300, memory=6, steps=400000, samples=None, cpus=None):
    t0 = time.time()
    left = lambda: max(1, limit - (time.time() - t0))
    d, out = pathlib.Path(contract_dir), pathlib.Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    contract = json.loads((d / 'contract.json').read_text())
    name = contract['id']
    text = (d / 'Contract.lean').read_text()
    image = Image(elf)
    kinds = [p['kind'] for p in contract['params']]
    inputs = read_samples(samples, kinds) if samples else []
    entry = image.symbols.get(f'cc2lean_{name}')
    row = {'id': name, 'elf_sha256': image.sha, 'label': 'inconclusive', 'cause': ''}

    def done(label, cause=''):
        row.update(label=label, cause=cause, seconds=round(time.time() - t0, 1))
        (out / f'{name}.json').write_text(json.dumps(row, indent=1) + '\n')
        return row

    if entry is None:
        return done('unsupported', f'the ELF has no function symbol cc2lean_{name}')
    env = dict(os.environ, LEAN_PATH=f'{ROOT}/.lake/build/lib/lean:{out}', LEAN_NUM_THREADS='2')
    (out / f'Meets{name}.olean').unlink(missing_ok=True)      # nothing compiled by an earlier run stays
    bad = compile_contract(d, out, left(), memory, cpus)
    if bad:
        return done('unsupported', bad)
    probe = out / f'Probe{name}.lean'

    def dry(way, limit):
        probe.write_text(module(image, contract, text, f'Contract{name}', [(g, True, True) for g in image.data], 4096, True, steps, entry, way=way))
        r, log = lean([probe], out, env, out / f'{name}.probe.log', min(limit, left()), memory, cpus)
        return r, log, stats(log)

    def full(way, s, most=limit):
        """The proof run after the dry run with the numbers `s`, within `most` seconds."""
        row['probe'] = s
        data = [(g, k in s['loaded'], k in s['written']) for k, g in enumerate(image.data) if k in s['loaded'] or k in s['written']]
        frame = (s['frame'] + 15) // 16 * 16
        log_name, t0 = f'{name}{'.' + way if way else ''}', time.time()
        rest = lambda: max(1, min(most - (time.time() - t0), left()))

        def attempt(data, time_limit, summaries=False):
            m.write_text(module(image, contract, text, f'Contract{name}', data, frame, False, steps, entry, candidates(inputs, kinds), s.get('tables', 0) > 0, '' if summaries else way, summaries))
            r, log = lean(['-o', out / f'Meets{name}.olean', m], out, env, out / f'{log_name}.log', time_limit, memory, cpus)
            if way and not summaries and r == 0:
                r, more = axioms(name, out, env, rest(), memory, cpus)
                log += more
            return r, log

        long = s['steps'] > LONG * steps and s.get('spared', 0) > 0 and not way
        r = None
        if start_class(image, data)[0] != 'unconditional':
            # The run reads start values of writable data. First without them: the stronger claim, and always as for any other function. Then with all of them, whichever the run reads.
            t = time.time()
            r, log = attempt([(g, g[0] not in image.writable, k in s['written']) for k, g in enumerate(image.data)], rest() * ANY_DATA)
            row['any_data'] = 'proved' if r == 0 else r if isinstance(r, str) else first_error(log)
            row['any_data_seconds'] = round(time.time() - t, 1)
            if r == 0:
                data = [(g, g[0] not in image.writable, k in s['written']) for k, g in enumerate(image.data)]
            else:
                (out / f'{log_name}.log').replace(out / f'{log_name}.any.log')
                (out / f'Meets{name}.olean').unlink(missing_ok=True)
                data = start_data(image, s['loaded'], s['written'])
        if r != 0 and long:     # summaries first, and unrolling in the time that is left
            t = time.time()
            r, log = attempt(data, rest() * SUMMARIES, True)
            row['summaries_seconds'] = round(time.time() - t, 1)
            if r != 0:
                shutil.copyfile(out / f'{log_name}.log', out / f'{name}.summaries.log')
            row['route'] = 'summaries' if r == 0 else f'unrolled, after summaries: {r if isinstance(r, str) else first_error(log)[:80]}'
        if r != 0:
            r, log = attempt(data, rest())
        row['run'] = stats(log)
        return r, log, data

    m = out / f'Meets{name}.lean'
    r, log, s = dry('ask', limit)
    rounds = False
    if not s and 'error: rounds:' in log:
        # A run by rounds could help. The old way comes first, and rounds only if its dry run fails or finds no end soon. If a run by rounds
        # fails, the old way has the time that is left.
        r, log, s = dry('', OLD_WAY)
        if not s:
            old, ended = (r, log), not isinstance(r, str)
            t1 = time.time()
            r, log, t = dry('rounds', ROUNDS)
            if t:
                r, log, data = full('rounds', t, max(1, ROUNDS - (time.time() - t1)))
                rounds = r == 0
            if not rounds:      # the old way follows, and its cause is the one of the row
                row['rounds'] = r if isinstance(r, str) else first_error(log)
                r, log = old
            if not rounds and not ended:
                r, log, s = dry('', limit)
    if not rounds:
        if not s:
            return done('inconclusive', f'{'proof by rounds' if row.get('run') or row.get('probe') else 'symbolic run'}: {r if isinstance(r, str) else first_error(log) or 'nothing to run, pre may hold for no input'}')
        r, log, data = full('', s)
    if r != 0:
        return done('inconclusive', f'proof: {r if isinstance(r, str) else first_error(log)}')
    used = set()
    for theorem in ('meets', 'inhabited'):
        ax = re.search(rf"'\S*{theorem}' (?:depends on axioms: \[(.*?)\]|does not depend)", log, re.S)
        used |= {a.strip() for a in (ax[1] or '').split(',')} - {''} if ax else {'unknown'}
    row['axioms'] = sorted(used)
    if not used <= AXIOMS:
        return done('inconclusive', f'axioms beyond the standard three: {sorted(used - AXIOMS)}')
    row['module_sha256'] = hashlib.sha256(m.read_bytes()).hexdigest()
    return done(*start_class(image, data))


REFUTE_FRAME = 4096     # stack bytes in the target of a refutation


def whole_data(image):
    """Every data segment with its start values, writable where the file says so: the weakest claim a proof could make."""
    return [(g, True, g[0] in image.writable) for g in image.data]


def refutation(image, contract, text, module_name, steps, entry, scalars, regions):
    """A module that ends in `refuted : ¬ Meets target contract`, from the run of one input."""
    name, L = contract['id'], lambda xs: '[' + ', '.join(xs) + ']'
    vs = [f'v{k}' for k in range(len(scalars))]
    bs = [[f'b{k}_{j}' for j in range(len(r))] for k, r in enumerate(regions)]
    ps = [f'p{k}' for k in range(len(regions))]
    i = f'⟨{L(vs)}, {L(L(b) for b in bs)}⟩'
    cond = 'True'
    for x, v in [*zip(vs, scalars), *((b, v) for names, r in zip(bs, regions) for b, v in zip(names, r))]:
        cond = f'({cond} ∧ {x}.toNat = {v})'
    args = ''.join(f' ({x} : BitVec 64)' for x in vs) + (f" ({' '.join(b for r in bs for b in r)} : BitVec 8)" if any(bs) else '') + \
        (f" ({' '.join(ps)} : Nat)" if ps else '')
    lit, at, sp, ra = placed(image, scalars, regions, REFUTE_FRAME)
    held = 'True'       # the condition of the run at the values of the input, one conjunct for each value so that no instance is deep
    for v in [f'{v:#x}#64' for v in scalars] + [f'{b}#8' for r in regions for b in r]:
        held = f'({held} ∧ ({v}).toNat = {int(v.split("#")[0], 0)})'
    values = ' '.join([f'{v:#x}#64' for v in scalars] + [f'{b}#8' for r in regions for b in r] + [str(a) for a in at])
    return head(image, contract, text, module_name, whole_data(image), REFUTE_FRAME, entry, 'Refutes', 'import RV2Lean.ContractRefute\n') + f'''set_option maxHeartbeats 0 in
/-- The run of one input. `opposite` asks for the opposite of `post` at the return. -/
theorem run{args} (s : Machine.RiscV.State)
    (hpre : (opposite {name}.contract).pre {i} = true) (e : Entry target {i} {L(ps)} s) :
    Goal (env target (opposite {name}.contract) {i} {L(ps)} s) {cond} (start target {i} {L(ps)} s) := by
  contract_run {steps} => contract_refute_leaf [{', '.join(definitions(text, name))}]

/-- The bytes do not meet the frozen contract. -/
theorem refuted : ¬ Meets target {name}.contract := by
  have room : Room target {lit} {at} {sp} {ra} {sp + 96} := by decide +kernel
  have hpre : {name}.contract.pre {lit} = true := by decide +kernel
  have values : {held} := by
    repeat' apply And.intro
    all_goals first | exact True.intro | decide +kernel
  exact Meets.not_of_run hpre room.entry values (run {values} _ hpre room.entry)

#print axioms refuted

end RV2Lean.Refutes{name}
'''


def refute(contract_dir, elf, out, given, limit=300, memory=6, steps=400000, cpus=None):
    """Look for a Lean proof that the bytes do not meet the contract, from one input `(scalars, regions)`."""
    t0 = time.time()
    left = lambda: max(1, limit - (time.time() - t0))
    d, out = pathlib.Path(contract_dir), pathlib.Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    contract = json.loads((d / 'contract.json').read_text())
    name, text, image = contract['id'], (d / 'Contract.lean').read_text(), Image(elf)
    kinds = [p['kind'] for p in contract['params']]
    scalars, regions = [int(v) for v in given[0]], [bytes(r) for r in given[1]]
    entry = image.symbols.get(f'cc2lean_{name}')
    row = {'id': name, 'elf_sha256': image.sha, 'refuted': False, 'cause': ''}

    def done(cause=''):
        row.update(refuted=not cause, cause=cause, seconds=round(time.time() - t0, 1))
        (out / f'{name}.refute.json').write_text(json.dumps(row, indent=1) + '\n')
        return row

    if entry is None:
        return done(f'the ELF has no function symbol cc2lean_{name}')
    if len(scalars) != len(kinds) - kinds.count('region') or len(regions) != kinds.count('region') or any(not 0 <= v < 2 ** 64 for v in scalars):
        return done('the input does not have the parameters of the contract')
    env = dict(os.environ, LEAN_PATH=f'{ROOT}/.lake/build/lib/lean:{out}', LEAN_NUM_THREADS='2')
    m = out / f'Refutes{name}.lean'
    m.with_suffix('.olean').unlink(missing_ok=True)           # nothing compiled by an earlier run stays
    bad = compile_contract(d, out, left(), memory, cpus)
    if bad:
        return done(bad)
    m.write_text(refutation(image, contract, text, f'Contract{name}', steps, entry, scalars, regions))
    r, log = lean(['-o', m.with_suffix('.olean'), m], out, env, out / f'{name}.refute.log', left(), memory, cpus)
    row['run'] = stats(log)
    if r != 0:
        return done(f'refutation: {r if isinstance(r, str) else first_error(log)}')
    ax = re.search(r"'\S*refuted' (?:depends on axioms: \[(.*?)\]|does not depend)", log, re.S)
    used = {a.strip() for a in (ax[1] or '').split(',')} - {''} if ax else {'unknown'}
    row['axioms'] = sorted(used)
    if not used <= AXIOMS:
        return done(f'axioms beyond the standard three: {sorted(used - AXIOMS)}')
    row.update(theorem=f'RV2Lean.Refutes{name}.refuted', module_sha256=hashlib.sha256(m.read_bytes()).hexdigest(), frame=REFUTE_FRAME)
    return done()


def given_input(path, name):
    """One input from a file `{id: {"scalars": [..], "regions": [[..] or hex text, ..]}}`, or None."""
    x = json.loads(pathlib.Path(path).read_text()).get(name) if path else None
    return x and ([int(v) for v in x['scalars']], [bytes.fromhex(r) if isinstance(r, str) else bytes(r) for r in x['regions']])


def main(argv=None):
    p = argparse.ArgumentParser(prog='rv2lean prove-contract', description=__doc__.split('\n')[0])
    p.add_argument('contract', help='directory with contract.json and Contract.lean')
    p.add_argument('--elf', required=True, help='linked RV32IMC executable of the compiled shim')
    p.add_argument('--samples', help='frozen inputs; the shortest one that works shows that the premises can hold')
    p.add_argument('--out', default='build/contract', help='directory for the Lean module and the logs')
    p.add_argument('--limit', type=float, default=300, help='seconds for everything')
    p.add_argument('--memory', type=float, default=6, help='GB for one Lean process')
    p.add_argument('--steps', type=int, default=400000, help='symbolic instructions over all paths')
    p.add_argument('--counterexample', default=os.environ.get('CC2LEAN_COUNTEREXAMPLES'), help='JSON file {id: {scalars, regions}} with one input '
                   'that is said to break the contract. Lean then checks a proof that the bytes do not meet it. Default: $CC2LEAN_COUNTEREXAMPLES')
    a = p.parse_args(argv)
    given = given_input(a.counterexample, json.loads((pathlib.Path(a.contract) / 'contract.json').read_text())['id'])
    spent, tried = 0, {}
    if given:
        r = refute(a.contract, a.elf, a.out, given, a.limit, a.memory, a.steps)
        if r['refuted']:
            print(json.dumps({**r, 'label': 'contradicted'}, indent=1))
            return 3
        # The input didn't refute the contract, so the proof is tried in the time that is left.
        spent, tried = r['seconds'], {'refuted': False, 'refute_cause': r['cause']}
    row = {**prove(a.contract, a.elf, a.out, max(1, a.limit - spent), a.memory, a.steps, a.samples), **tried}
    print(json.dumps(row, indent=1))
    return 0 if row['label'] in ('unconditional', 'restricted') else 1


if __name__ == '__main__':
    sys.exit(main())
