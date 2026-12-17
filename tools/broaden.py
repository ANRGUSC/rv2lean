"""Seek a strictly larger domain for a trusted, generated RV32IM entry certificate.

Like Lean itself, this executes local source commands. Supply the original ELF,
the generated Lean file and the matching RV2Lean report. The prior artifact is
never overwritten. No file is published on failed or redundant extensions.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from branch_cover import paths
from firmware import require
import lift
import portfolio
import realize

def inputs(raw,old,report):
    digest=hashlib.sha256(raw).hexdigest()
    require(report['sha256']==digest and 'ELF SHA-256 '+digest in old,'ELF digest mismatch')
    require(report['certificate'].startswith('total restricted-') and
            report['flow']['blocked'] and 'witness' in report,'need a restricted explored certificate')
    entry=realize.image(raw)[0][1]
    require(int(report['selection']['entry'],0)==entry,'expected the ELF entry')
    portfolio.authenticate(raw,old,entry,False)
    m=re.search(r'^namespace ([A-Z][A-Za-z0-9_]*)$',old,re.M)
    require(m and m[1] not in ('Combined','Other'),'unexpected or reserved namespace')
    return m[1],entry

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('elf',type=Path)
    p.add_argument('prior',type=Path)
    p.add_argument('report',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--size',type=int,help='entry size for a stripped ELF')
    a=p.parse_args()
    require(a.output.suffix=='.lean' and not a.output.exists(),'supply a fresh .lean output')
    raw,old,report=a.elf.read_bytes(),a.prior.read_text(),json.loads(a.report.read_text())
    name,entry=inputs(raw,old,report)
    item=dict(address=entry,bytes=a.size)
    lift.prepared=True
    built=False
    with TemporaryDirectory(dir=lift.ROOT) as tmp:
        src=Path(tmp)/'Joined.lean'
        for extra in paths(raw,item,report,report['witness']):
            code=portfolio.merge(old,extra,name,'Other',share=True)
            portfolio.authenticate(raw,code,entry,True)
            src.write_text(code)
            if not built:
                subprocess.run(['lake','build','RV2Lean.Portfolio','RV2Lean.Counted'],
                               cwd=lift.ROOT,check=True)
                built=True
            trial=subprocess.run(['lake','env','lean','-j1','-s65536','-DwarningAsError=true',src],
                                 cwd=lift.ROOT,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            if trial.returncode:
                print(trial.stdout[:512])
                continue
            portfolio.audit(trial.stdout)
            a.output.parent.mkdir(exist_ok=True,parents=True)
            with a.output.open('x') as out: out.write(code)
            print('Checked strict union',a.output)
            return
    raise SystemExit('no strict extension verified')

if __name__=='__main__':main()
