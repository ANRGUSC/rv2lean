"""Recheck independent generated modules, reusing only their common imports.

Input must be trusted locally generated Lean source. Like invoking Lean
directly, this executes source commands and is not a sandbox.
"""
import argparse
import re
import subprocess
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
FORBIDDEN=rb'\b(sorry|admit|axiom|native_decide)\b|#eval'

def command(sources):
    return ['lean','-j1','-M2400','-s65536','--run',ROOT/'tools/Batch.lean',*sources]

def response(output,n):
    lines=output.splitlines()
    if len(lines)!=n or not all(re.fullmatch(f'verified {i} [0-9]+',s) for i,s in enumerate(lines)):
        raise ValueError('incomplete kernel batch response')
    return [int(s.split()[-1]) for s in lines]

def batches(files,limit,byte_limit):
    """Cheap header prediction. Batch.lean checks the actual parsed header again."""
    if limit<1 or byte_limit<1:
        raise ValueError('expected positive group limits')
    group=[]
    total=0
    header=None
    for file in files:
        data=file.read_bytes()
        if re.search(FORBIDDEN,data):
            raise ValueError('refusing unchecked input')
        current=tuple(re.findall(rb'^import [^\n]+',data,re.M))
        if group and (header!=current or len(group)>=limit or total+len(data)>byte_limit):
            yield group
            group=[]
            total=0
        header=current
        group.append(file)
        total+=len(data)
    if group:
        yield group

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('files',nargs='+',type=Path)
    p.add_argument('--compiled',type=Path,help='compiled tools/Batch.lean executable')
    p.add_argument('--group-size',type=int,default=8)
    p.add_argument('--group-bytes',type=int,default=512000)
    args=p.parse_args()
    for group in batches(args.files,args.group_size,args.group_bytes):
        if len(group)==1:
            subprocess.run(['lean','-j1','-s65536','-DwarningAsError=true',group[0]],check=True)
            print(group[0],'verified independently')
            continue
        cmd=[args.compiled.resolve(),*group] if args.compiled else command(group)
        run=subprocess.run(cmd,text=True,stdout=subprocess.PIPE,check=True)
        times=response(run.stdout,len(group))
        for path,ms in zip(group,times,strict=True):
            print(path,ms,'ms')

if __name__=='__main__':
    main()
