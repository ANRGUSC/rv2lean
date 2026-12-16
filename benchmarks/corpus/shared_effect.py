"""Recheck the final proof module, sharing the domain and output computations."""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

from composition import ROOT, budget, audit, obligations, require


def share(code):
    """Expose the same layout expression to the kernel in one decision."""
    layout = 'witnessMemory.layout fieldAddresses witnessRegs 1048576'
    premise = f'accepts ({layout}) = true'
    witness = f'theorem witness_ok :\n    {premise} := by\n  decide +kernel'
    found = re.search(r'theorem buffer_checked : (layoutCheck.postBytes sampleLayout \d+ \d+ = '
                      r'\.known \d+) := by\n  decide \+kernel',code)
    require(code.count(witness)==1 and found and code.count(found[0])==1 and
            code.count('def sampleLayout := '+layout+'\n')==1,'unsupported observation')
    post = found[1].replace('sampleLayout',f'({layout})')
    joint = f"""theorem joint_check : {premise} ∧
    {post} := by
  decide +kernel

theorem witness_ok : {premise} := joint_check.1"""
    return code.replace(witness,joint).replace(found[0],
        f'theorem buffer_checked : {found[1]} := joint_check.2')


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('effects',type=Path,help='fresh, checked --effects replay')
    p.add_argument('out',type=Path)
    args = p.parse_args()
    src = args.effects.resolve()/'lv_textarea_del_char_forward'
    out = args.out.resolve()
    out.mkdir(parents=True)
    row = json.loads((src/'result.json').read_text())
    require(row['status']=='closed','require a completed original check')
    witness = json.loads((src/'stages.json').read_text())[-1]
    require(witness['stage']=='witness' and witness['exit']==0,'missing witness measurement')
    code = (src/'Program.lean').read_text()
    dest = out/'Program.lean'
    dest.write_text(share(code))
    lean,path = json.loads(subprocess.check_output(['lake','env','python3','-c',
        "import os,shutil,json;print(json.dumps([shutil.which('lean'),os.environ['LEAN_PATH']]))"],cwd=ROOT))
    # Reuse the checked, unchanged image and summary from this replay.
    log = out/'lean.log'
    result = budget.measure([lean,'-j2','-s262144','-DwarningAsError=true','-R',out,dest],
        log,1200,env=dict(os.environ,LEAN_PATH=str(src)+os.pathsep+path,LEAN_NUM_THREADS='2'))
    require(result['exit']==0,'failed shared check, see '+str(log))
    audit(log.read_text(),obligations(False,True))
    costs = {k:witness[k] for k in result}
    data = dict(symbol=row['symbol'],sha256=row['sha256'],source_sha256=row['proof_sha256'],
                separate_module_sha256=sha256(code.encode()).hexdigest(),
                joint_module_sha256=sha256(dest.read_bytes()).hexdigest(),separate=costs,joint=result)
    (out/'shared-effect.json').write_text(json.dumps(data,indent=2)+'\n')
    print(data)


if __name__=='__main__':
    main()
