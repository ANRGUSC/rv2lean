"""Run prove-contract over a frozen cohort and write the scorecard row.

    python3 tools/contract_cohort.py --cohort dev-v1 --images DIR --base ROW.json --out DIR --row ROW.json

Two functions at a time, two cores and 6 GB each, five minutes from start to finish, and no
second try. `label`, `admitted` and `cause` come from this run. `agree` and `forms` measure the
machine model and are copied from the base row, as is the evidence for a contradicted contract."""
import argparse, collections, concurrent.futures as cf, hashlib, json, os, pathlib, queue, subprocess as sp
import contract as c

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


def admitted(name, out, contract, samples):
    """How many frozen inputs satisfy `pre`, evaluated by Lean."""
    kinds = [p['kind'] for p in contract['params']]
    n = kinds.count('region')
    f = out / f'Admitted{name}.lean'
    f.write_text(ADMITTED.format(module=f'Contract{name}', name=name, scalars=len(kinds) - n, regions=n, samples=samples))
    r = sp.run(['lean', str(f)], cwd=out, env=dict(os.environ, LEAN_PATH=f'{c.ROOT}/.lake/build/lib/lean:{out}'), capture_output=True, text=True)
    text = r.stdout.split()
    if r.returncode or text[2:] != ['of', '200']:
        raise SystemExit(f'{name}: cannot evaluate the samples: {r.stdout}{r.stderr}')
    return int(text[1])


def main():
    p = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    p.add_argument('--cohort', required=True, help='the frozen cohort: contracts/, samples/, dev.json')
    p.add_argument('--images', required=True, help='directory with <id>/image.elf and manifest.json')
    p.add_argument('--base', required=True, help='earlier row of the same tool and profile')
    p.add_argument('--out', required=True)
    p.add_argument('--row', required=True)
    p.add_argument('--evidence', default='https://github.com/ANRGUSC/rv2lean/tree/{commit}')
    a = p.parse_args()
    cohort, images, out = (pathlib.Path(x).resolve() for x in (a.cohort, a.images, a.out))
    base = json.loads(pathlib.Path(a.base).read_text())
    built = json.loads((images / 'manifest.json').read_text())['images']
    git = lambda *x: sp.check_output(['git', '-C', str(c.ROOT), *x], text=True).strip()
    commit = git('rev-parse', 'HEAD')
    if git('status', '--porcelain', '--untracked-files=no'):
        raise SystemExit('commit first: the row names one commit')
    cores = sorted(os.sched_getaffinity(0))
    slots = queue.Queue()
    for k in range(2):
        slots.put(','.join(map(str, cores[2 * k:2 * k + 2])) if len(cores) >= 4 else None)

    def one(name):
        cpus = slots.get()
        try:
            folder = next((cohort / 'contracts').glob(f'*/{name}'))
            elf, samples = images / name / 'image.elf', cohort / 'samples' / f'{name}.bin'
            if hashlib.sha256(elf.read_bytes()).hexdigest() != built[name]['elf_sha256']:
                raise SystemExit(f'{name}: not the image in the manifest')
            r = c.prove(folder, elf, out / name, limit=300, memory=6, samples=samples, cpus=cpus)
            if r['label'] == 'unconditional':
                r['admitted'] = admitted(name, out / name, json.loads((folder / 'contract.json').read_text()), samples)
            print(name, r['label'], r['seconds'], r['cause'][:160], flush=True)
            return r
        finally:
            slots.put(cpus)

    names = sorted(base['functions'])
    with cf.ThreadPoolExecutor(2) as ex:
        results = dict(zip(names, ex.map(one, names)))
    functions = {}
    for name, r in results.items():
        old = base['functions'][name]
        new = {'import': old['import'], 'agree': old['agree'], 'admitted': r.get('admitted', 0), 'cause': r['cause'], 'label': r['label']}
        if r['label'] == 'unconditional':
            if old['label'] == 'contradicted':
                raise SystemExit(f'{name}: proved and contradicted')
            # the theorem is about the exact bytes, so the image was read, whatever the older importer did
            new.update({'import': True, 'theorem': f'RV2Lean.Meets{name}.meets', 'module_sha256': r['module_sha256'], 'elf_sha256': r['elf_sha256']})
        elif old['label'] == 'contradicted':
            new.update(label='contradicted', cause=old['cause'])
        new['seconds'] = r['seconds']
        functions[name] = new
    row = {**base, 'commit': commit, 'command': 'python3 tools/contract_cohort.py', 'evidence': a.evidence.format(commit=commit), 'functions': functions}
    pathlib.Path(a.row).write_text(json.dumps(row, indent=1) + '\n')
    print(collections.Counter(x['label'] for x in functions.values()))


if __name__ == '__main__':
    main()
