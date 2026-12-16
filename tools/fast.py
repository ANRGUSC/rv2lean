"""Untrusted RV32IM producer and per-search compilation context.

Only hints are cached. The kernel still checks validate against the ELF bytes.
"""
from contextlib import contextmanager
from contextvars import ContextVar
from tempfile import TemporaryDirectory
from functools import lru_cache
import json
from pathlib import Path
import subprocess

from firmware import jump_destination
from discover import signed


@lru_cache(maxsize=65536)
def decode(w):
    if not 0 <= w < 2**32:
        return None
    op, d, f, a, b, hi = w&127, w>>7&31, w>>12&7, w>>15&31, w>>20&31, w>>25
    imm = signed(w>>20,12)
    if op in (55,23):
        return ("lui" if op==55 else "auipc"), (d,w>>12)
    if op==111:
        return "jal",(d,jump_destination(0,w))
    if op==103 and f==0:
        return "jalr",(d,a,imm)
    if op==99 and f not in (2,3):
        disp = signed((w>>31<<12) | ((d&1)<<11) | ((hi&63)<<5) | (d&30),13)
        return ("beq","bne","","","blt","bge","bltu","bgeu")[f],(a,b,disp)
    if op==3 and f in (0,1,2,4,5):
        return ("lb","lh","lw","","lbu","lhu")[f],(d,a,imm)
    if op==35 and f<3:
        return ("sb","sh","sw")[f],(a,b,signed(hi*32+d,12))
    if op==19:
        if f not in (1,5):
            return ("addi","","slti","sltiu","xori","","ori","andi")[f],(d,a,imm)
        if hi==0 or (hi==32 and f==5):
            return ("slli" if f==1 else "srai" if hi else "srli"),(d,a,b)
    if op==51:
        if hi==0:
            return ("add","sll","slt","sltu","xor","srl","or","and")[f],(d,a,b)
        if hi==1:
            return ("mul","mulh","mulhsu","mulhu","div","divu","rem","remu")[f],(d,a,b)
        if hi==32 and f in (0,5):
            return ("sub" if f==0 else "sra"),(d,a,b)
    if op==15 and f==0:
        return "fence",(w>>28,w>>24&15,w>>20&15)
    if w in (115,1048691):
        return ("ecall" if w==115 else "ebreak"),()
    return None


# The parent owns a private lifetime. No persistent success tokens, no reuse
# after rebuild, and no implicit trust in a cache path supplied by a client.
session = ContextVar("session", default=None)


directory = ContextVar("directory", default=None)


@contextmanager
def workspace():
    """Never read cached discovery data from a caller's output directory."""
    with TemporaryDirectory() as folder:
        token = directory.set(folder)
        try:
            yield folder
        finally:
            directory.reset(token)


def prepare(root):
    subprocess.run(["lake","build","RV2Lean.Counted"],cwd=root,check=True,stdout=subprocess.DEVNULL)
    env = subprocess.check_output(["lake","env","python3","-c",
        "import json,os,shutil;print(json.dumps([shutil.which('lean'),os.environ['LEAN_PATH']]))"],
        cwd=root,text=True)
    return json.loads(env)


def command(root,argv,folder):
    lean,lean_path = session.get()
    bootstrap = ("import os,sys,runpy;sys.path.insert(0,sys.argv.pop(1));"
                 "os.environ['LEAN_PATH']=sys.argv.pop(1);"
                 "settings=(sys.argv.pop(1),sys.argv.pop(1));"
                 "sys.argv.pop(0);runpy.run_path(sys.argv[0],init_globals={'prepared':settings},run_name='__main__')")
    return [argv[0],"-c",bootstrap,root/"tools",lean_path,lean,folder,*argv[1:]]


def selection(raw,args,report,folder,select):
    """Reuse only discovery results with the same ELF, selector and graph policy."""
    from hashlib import sha256
    key = (report["sha256"],args.symbol,args.address,args.size,args.target,
           args.explore,args.sparse,args.rescue=="callee")
    path = Path(folder)/("selection-"+sha256(json.dumps(key).encode()).hexdigest())
    if path.exists():
        record = json.loads(path.read_text())
        report.update(record["graph"])
        start,entry,offset = record["span"]
        return (start,entry,offset,bytes.fromhex(record["code"])),record["data"]
    before = set(report)
    (start,entry,offset,code),data = select(raw,args,report)
    graph = {k:v for k,v in report.items() if k not in before}
    path.write_text(json.dumps(dict(graph=graph,span=[start,entry,offset],code=code.hex(),data=data)))
    return (start,entry,offset,code),data


def retry(lean,root,attempts,folder):
    """Only use same-header alternatives. Crashes and unknown responses
    must fall through to isolated checks, never count as a success."""
    variants = []
    for i,(_,code,_) in enumerate(attempts):
        path = folder/f"Variant{i}.lean"
        path.write_text(code)
        variants.append(path)
    r = subprocess.run([lean,"-j1","-M4096","-s65536","--run",root/"tools/Retry.lean",*variants],
                       cwd=root,capture_output=True,text=True)
    if not r.returncode:
        for i in range(len(variants)):
            if r.stdout==f"verified {i}\n":
                return i
    return None
