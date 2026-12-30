"""Judge a theorem of prove-contract. The processes that judge never elaborate the contract file.

    judge.py CONTRACT_DIR ELF OUT             OUT holds MeetsID.lean, MeetsID.olean and ContractID.olean
    judge.py CONTRACT_DIR ELF OUT refuted     OUT holds RefutesID.lean, RefutesID.olean and ContractID.olean

The contract is the file in CONTRACT_DIR: its text is compiled again into OUT, alone and in a process of its own, so that the
theorem is judged against the contract that the caller names and not against one that an earlier run left compiled in OUT.
The target is written again from the ELF file and contract.json, and compiled without the contract. Only the frame
size and two flags for each data segment (read, written) are read from the module, because the proof search chooses
them. The caller gets the frame, the hash of the ELF file, and whether start values of writable data are assumed. A
module that lets the code change read-only data is refused. Judge.lean then compares and checks everything as plain constants.

A refutation claims `¬ Meets target contract`. Its target leaves the search no choice but the frame: the judge writes every
data segment of the file as loaded, and as written exactly where the file makes it writable. That is the weakest claim a proof
could make, so its negation refutes the others too. The frame must be the fixed one of prove-contract, because a claim with too
small a frame is false of correct code that uses its stack, and its negation would say nothing.
"""
import json, os, pathlib, re, sys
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


def expected(contract_dir, elf, module, refuted=False):
    """The target's definitions from the ELF file, and what the search chose."""
    contract, image = json.loads((pathlib.Path(contract_dir) / 'contract.json').read_text()), prover.Image(elf)
    flags = {int(b, 16): (l == 'true', w == 'true') for b, l, w in
             re.findall(r'⟨⟨(0x[0-9a-f]+), \d+, [^⟨⟩]*⟩, (true|false), (true|false)⟩', module)}
    frame = int(re.search(r'^  frame := (\d+)$', module, re.M)[1])
    data = prover.whole_data(image) if refuted else [(g, *flags[g[0]]) for g in image.data if g[0] in flags]
    text = prover.module(image, contract, '', 'none', data, frame, True, 0, image.symbols[f"cc2lean_{contract['id']}"])
    start = [g[0] for g, loaded, _ in data if loaded and g[0] in image.writable]
    chosen = {'frame': frame, 'conditional': bool(start) and not refuted, 'elf_sha256': image.sha, **({'refuted': True} if refuted else {})}
    if any(written and g[0] not in image.writable for g, _, written in data):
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
    f.write_text(EXPECTED.format(id=name, target=target))
    f.with_suffix('.olean').unlink(missing_ok=True)
    r, log = prover.lean(['-o', f.with_suffix('.olean'), f], out, env, out / 'expected.log', limit, memory, cpus)
    if r != 0:
        return f'the target does not compile alone: {r}', chosen
    r, log = prover.limited([ROOT / '.lake/build/bin/contract-judge', name, *(['refuted'] if refuted else [])], out, env, out / 'judge.log', limit, memory, cpus)
    return '' if r == 0 and log.strip() == 'accepted' else r if isinstance(r, str) else log.strip()[:400] or f'exit code {r}', chosen


if __name__ == '__main__':
    if sys.argv[4:] not in ([], ['refuted']):
        sys.exit(__doc__)
    why, chosen = judge(*sys.argv[1:4], refuted=bool(sys.argv[4:]))
    print(why or f'accepted {json.dumps(chosen)}')
    sys.exit(bool(why))
