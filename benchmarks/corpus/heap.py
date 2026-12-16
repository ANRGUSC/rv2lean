"""Check the RV32 LVGL TLSF initializer independently of development coverage."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import time

import build
import heap_layout as layout
from composition import HERE, ROOT, audit, budget, lift, realize, require, validate, write

# Separate harness, linked against the same pinned LVGL archive as the callers.
IMAGE = 'a6dffd9d44662596936dc7a6d4fc7978045fc16d9e932ab7d66870bf88801e20'


def generate(dest):
    raw = (dest/'heap.elf').read_bytes()
    args = [layout.CONTROL,layout.POOL,layout.LENGTH,1,2,3,4,5]
    lift.prepared = True
    code,stats = realize(raw,'Heap',args,{},paged=True)
    validate(code,dict(address=0x20000,sha256=IMAGE),raw,None)
    words = layout.words()
    require(not stats['fields'] and len(words)==338,'unexpected input or metadata')
    extra = (HERE/'Heap.lean.in').read_text().replace('@META@',str(list(words.items())))
    code = 'import RV2Lean.Observation\n'+code+extra.replace('@POOL@',str(layout.POOL))
    (dest/'Heap.lean').write_text(code)
    stats.update(metadata_words=len(words),source_bytes=len(code.encode()),
                 proof_sha256=sha256(code.encode()).hexdigest())
    (dest/'proposal.json').write_text(json.dumps(stats,indent=2)+'\n')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('directory',type=Path)
    p.add_argument('--generate',action='store_true',help=argparse.SUPPRESS)
    args = p.parse_args()
    d = args.directory.resolve()
    if args.generate:
        generate(d)
        return
    d.mkdir(parents=True)
    lib = build.PICO/'lib/rv32im/ilp32'
    gcc = subprocess.check_output(['riscv64-unknown-elf-gcc','-march=rv32im','-mabi=ilp32',
                                   '-print-libgcc-file-name'],text=True).strip()
    subprocess.run(['lake','build','RV2Lean.Observation','RV2Lean.Counted','RV2Lean.Windows'],
                   cwd=ROOT,check=True)
    lean,path = json.loads(subprocess.check_output(['lake','env',sys.executable,'-c',
        "import os,shutil,json;print(json.dumps([shutil.which('lean'),os.environ['LEAN_PATH']]))"],cwd=ROOT))
    stages = []
    def run(stage,cmd):
        result = budget.measure(cmd,d/(stage+'.log'),1200,env=dict(os.environ,LEAN_PATH=path))
        stages.append(dict(stage=stage,**result))
        write(d/'heap-stages.csv',stages)
        require(result['exit']==0,'failed '+stage+' in '+str(d))
    start = time.monotonic()
    run('compile',['clang-19','--target=riscv32-unknown-elf','-march=rv32im','-mabi=ilp32',
        '-Os','-ffreestanding','-fno-builtin','-DLV_CONF_SKIP','-I',build.SRC/'lvgl/src/misc',
        '-isystem',build.PICO/'include','-c',HERE/'heap.c','-o',d/'heap.o'])
    run('link',['ld.lld-19','--threads=1','-m','elf32lriscv','--gc-sections','--build-id=none',
        '-Ttext=0x20000','-e','initialize',d/'heap.o',build.OUT/'lvgl/lib.a',
        lib/'libc.a',lib/'libm.a',gcc,'-o',d/'heap.elf'])
    run('generate',[sys.executable,__file__,'--generate',d])
    run('lean',[lean,'-j1','-s262144','-DwarningAsError=true',d/'Heap.lean'])
    audit((d/'lean.log').read_text(),['Heap.initialized','Heap.initial_inhabited'])
    row = json.loads((d/'proposal.json').read_text())
    row.update(elapsed_ms=round(1000*(time.monotonic()-start)),
               cpu_ms=sum(r['cpu_ms'] for r in stages),rss_kib=max(r['rss_kib'] for r in stages))
    (d/'heap.json').write_text(json.dumps(row,indent=2)+'\n')
    print(row)


if __name__=='__main__':
    main()
