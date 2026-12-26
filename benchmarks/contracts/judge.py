"""Judge a theorem of prove-contract in processes that never elaborate the contract file.

    judge.py OUT ID     OUT holds MeetsID.lean, MeetsID.olean and ContractID.olean

The definitions of the target are written by tools/contract.py from the ELF file alone. They are compiled here
once more without the contract. Judge.lean then compares and checks everything as plain constants.
"""
import os, pathlib, sys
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

end RV2Lean.Expected{id}
'''


def judge(out, name, limit=300, memory=6, cpus=None):
    """An empty string, or why the theorem is refused."""
    out = pathlib.Path(out).resolve()
    text = (out / f'Meets{name}.lean').read_text()
    target = text[text.index(START):text.index(END)]
    env = dict(os.environ, LEAN_PATH=f'{ROOT}/.lake/build/lib/lean:{out}', LEAN_NUM_THREADS='2')
    f = out / f'Expected{name}.lean'
    f.write_text(EXPECTED.format(id=name, target=target))
    f.with_suffix('.olean').unlink(missing_ok=True)
    r, log = prover.lean(['-o', f.with_suffix('.olean'), f], out, env, out / 'expected.log', limit, memory, cpus)
    if r != 0:
        return f'the target does not compile alone: {r}'
    r, log = prover.limited([ROOT / '.lake/build/bin/contract-judge', name], out, env, out / 'judge.log', limit, memory, cpus)
    return '' if r == 0 and log.strip() == 'accepted' else r if isinstance(r, str) else log.strip()[:400] or f'exit code {r}'


if __name__ == '__main__':
    why = judge(*sys.argv[1:3])
    print(why or 'accepted')
    sys.exit(bool(why))
