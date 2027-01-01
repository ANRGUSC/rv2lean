"""Judge a theorem of prove-contract. The processes that judge never elaborate the contract file.

    judge.py CONTRACT_DIR ELF OUT             OUT holds MeetsID.lean, MeetsID.olean and ContractID.olean
    judge.py CONTRACT_DIR ELF OUT refuted     OUT holds RefutesID.lean, RefutesID.olean and ContractID.olean

The contract is the file in CONTRACT_DIR: its text is compiled again into OUT, alone and in a process of its own, so that the
theorem is judged against the contract that the caller names and not against one that an earlier run left compiled in OUT.
The target is written again from the ELF file and contract.json, and compiled without the contract. Only the frame
size, the parts of the file's data that the module lists (segments, or writable sections), and two flags for each of them (read, written) are read from the module, because the proof search chooses
them. The caller gets the frame, the hash of the ELF file and the class of the theorem: `unconditional`, `start-data` if it assumes
that exactly the writable sections of the ELF file hold their start values, each in full, and `conditional` with the reason for any other choice.
This file reads the segments and sections from the ELF headers itself (`places`) and refuses a prover that reads them differently.
Lean's kernel decides the class of the target that Judge.lean has compared with the module (`classOf` in RV2Lean/ContractStart.lean). A module that lets the code change read-only data is refused. Judge.lean then compares and checks everything as plain constants.

A refutation claims `¬ Meets target contract`. Its target leaves the search no choice but the frame: the judge writes every
data segment of the file as loaded, and as written exactly where the file makes it writable. That is the weakest claim a proof
could make, so its negation refutes the others too. The frame must be the fixed one of prove-contract, because a claim with too
small a frame is false of correct code that uses its stack, and its negation would say nothing.
"""
import json, os, pathlib, re, struct, sys
HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import contract as prover

START, END = '/-- The bytes of the executable segment. -/', 'set_option maxHeartbeats 0 in'
EXPECTED = '''import RV2Lean.ContractWitness
open RV2Lean.Contract
set_option maxRecDepth 100000
namespace RV2Lean.Expected{id}

{target}def meets (c : CC2Lean.Contract) : Prop := Meets target c
def inhabited (c : CC2Lean.Contract) : Prop := ∃ i ps s, c.pre i = true ∧ Entry target i ps s
def refuted (c : CC2Lean.Contract) : Prop := ¬ Meets target c

end RV2Lean.Expected{id}
'''

# The class of the target. `writable` is read from the ELF file, for every function in the same way.
KLASS = '''import RV2Lean.ContractStart
{text}
/-- All writable data segments of the ELF file, and all its writable sections: address and size. -/
def RV2Lean.Expected{id}.writable : List (Nat × Nat) := [{writable}]
def RV2Lean.Expected{id}.sections : List (Nat × Nat) := [{sections}]
theorem RV2Lean.Expected{id}.klass : classOf RV2Lean.Expected{id}.writable RV2Lean.Expected{id}.sections RV2Lean.Expected{id}.target = .{klass} := by decide +kernel
'''
NAMES = {'unconditional': 'unconditional', 'startData': 'start-data', 'conditional': 'conditional'}      # Lean's name, and the label


def places(raw):
    """The writable data segments of an ELF file as (address, size), its writable sections as (address, size, bytes in the file; the rest is zero) in address order, and why there is no
    list of sections. Read from the headers here, without the prover's reader."""
    phoff, shoff = struct.unpack_from('<II', raw, 28)
    phsize, phcount, shsize, shcount = struct.unpack_from('<HHHH', raw, 42)
    loads = [h for h in (struct.unpack_from('<8I', raw, phoff + phsize * k) for k in range(phcount)) if h[0] == 1 and h[5]]     # type, offset, address, _, file size, size, flags
    segments = [(h[2], h[5]) for h in loads if h[6] & 3 == 2]
    out = []
    for h in sorted((struct.unpack_from('<10I', raw, shoff + shsize * k) for k in range(shcount)), key=lambda h: h[3]):         # name, type, flags, address, offset, size
        _, kind, flags, at, _, size = h[:6]
        if flags & 3 != 3 or not size or not kind:
            continue
        home = [g for g in loads if g[2] <= at and at + size <= g[2] + g[5]]
        if flags & 0x400:
            return segments, [], 'a writable section is thread-local'
        if len(home) != 1 or home[0][6] & 3 != 2:
            return segments, [], 'a writable section is not in one writable data segment'
        if out and at < out[-1][0] + out[-1][1]:
            return segments, [], 'writable sections overlap'
        _, off, base, _, filesz = home[0][:5]
        out.append((at, size, raw[off:off + filesz][at - base:at - base + size]))
    return segments, out, ''


def target_data(image, module):
    """The parts of the ELF file's data that the module lists, with its two flags for each. A part is a segment or a writable section."""
    parts = {(g[0], g[1]): g for g in [*image.start, *image.data]}
    out = [(parts.get((int(b, 16), int(n))), l == 'true', w == 'true') for b, n, l, w in
           re.findall(r'⟨⟨(0x[0-9a-f]+), (\d+), [^⟨⟩]*⟩, (true|false), (true|false)⟩', module)]
    if any(g is None for g, _, _ in out):
        raise ValueError('the module lists data that is no segment and no writable section of the ELF file')
    return out


def expected(contract_dir, elf, module, refuted=False):
    """The target's definitions from the ELF file, and what the search chose."""
    contract, image = json.loads((pathlib.Path(contract_dir) / 'contract.json').read_text()), prover.Image(elf)
    segments, sections, why = places(image.raw)
    if (sorted(segments), sections, why) != (sorted((g[0], g[1]) for g in image.data if g[0] in image.writable), image.start, image.no_start):
        raise ValueError('the prover reads other segments or sections from the ELF file')
    frame = int(re.search(r'^  frame := (\d+)$', module, re.M)[1])
    data = prover.whole_data(image) if refuted else target_data(image, module)
    text = prover.module(image, contract, '', 'none', data, frame, True, 0, image.symbols[f"cc2lean_{contract['id']}"])
    klass, why = prover.start_class(image, data)
    chosen = {'frame': frame, 'elf_sha256': image.sha, **({'refuted': True} if refuted else {'class': klass, **({'not_start_data': why} if klass == 'conditional' else {})})}
    if any(written and g[0] not in image.writable and g not in image.start for g, _, written in data):
        raise ValueError('the module lets the code change read-only data')
    return contract['id'], text[text.index(START):text.index(END)], chosen


def judge(contract_dir, elf, out, limit=300, memory=6, cpus=None, refuted=False):
    """Why the theorem is refused, or an empty string, and the choices of the search. With `refuted`, the theorem is the negation."""
    out, kind = pathlib.Path(out).resolve(), 'Refutes' if refuted else 'Meets'
    module, = out.glob(f'{kind}*.lean')
    name, target, chosen = expected(contract_dir, elf, module.read_text(), refuted)
    if module.name != f'{kind}{name}.lean':
        return f'no module for {name}', chosen
    if refuted and chosen['frame'] != prover.REFUTE_FRAME:     # with a small frame the negation is true of correct code that uses its stack
        return f'a refutation must use the frame of {prover.REFUTE_FRAME} bytes', chosen
    bad = prover.compile_contract(contract_dir, out, limit, memory, cpus)
    if bad:
        return bad, chosen
    env = dict(os.environ, LEAN_PATH=f'{ROOT}/.lake/build/lib/lean:{out}', LEAN_NUM_THREADS='2')
    f = out / f'Expected{name}.lean'
    source = EXPECTED.format(id=name, target=target)
    if not refuted:
        segments, sections, _ = places(pathlib.Path(elf).read_bytes())
        pairs = lambda xs: ', '.join(f'({x[0]:#x}, {x[1]})' for x in xs)
        source = KLASS.format(id=name, text=source, writable=pairs(segments), sections=pairs(sections), klass={v: k for k, v in NAMES.items()}[chosen['class']])
    f.write_text(source)
    f.with_suffix('.olean').unlink(missing_ok=True)
    r, log = prover.lean(['-o', f.with_suffix('.olean'), f], out, env, out / 'expected.log', limit, memory, cpus)
    if r != 0:
        return f'the target does not compile alone: {r}', chosen
    r, log = prover.limited([ROOT / '.lake/build/bin/contract-judge', name, *(['refuted'] if refuted else [])], out, env, out / 'judge.log', limit, memory, cpus)
    if r == 0 and not refuted:
        said = NAMES.get(log.strip().removeprefix('accepted '))
        return '' if said == chosen['class'] else f'the class is not {chosen["class"]}: {log.strip()[:300]}', chosen
    return '' if r == 0 and log.strip() == 'accepted' else r if isinstance(r, str) else log.strip()[:400] or f'exit code {r}', chosen


if __name__ == '__main__':
    if sys.argv[4:] not in ([], ['refuted']):
        sys.exit(__doc__)
    why, chosen = judge(*sys.argv[1:4], refuted=bool(sys.argv[4:]))
    print(why or f'accepted {json.dumps(chosen)}')
    sys.exit(bool(why))
