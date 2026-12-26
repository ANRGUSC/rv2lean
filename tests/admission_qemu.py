#!/usr/bin/env python3
"""Replay audit inputs on the linked bytes in QEMU and compare with the emulator.

Each case is one ELF holding the original segments, the sampled objects, the
stack and a stub at an unused address. The stub installs the registers, calls
the entry and writes a0, the objects and writable data to standard output.
"""
import argparse
import io
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from elftools.elf.elffile import ELFFile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"tools"))
from admission import ARENA, INCOMING, OBJECT, OBJECTS, Program, SP, STACK, collect

STUB, TABLE = 0xC0000, 0xC1000


def li(d, n):
    hi, lo = (n+0x800 >> 12) & 0xfffff, n & 0xfff
    return [hi << 12 | d << 7 | 0x37, lo << 20 | d << 15 | d << 7 | 0x13]


def stub(regs, entry, blocks):
    code = []
    for i in range(2,32):
        if i != 5: code += li(i,regs[i])
    code += li(1,entry)+[1 << 15 | 1 << 7 | 0x67]           # jalr ra, 0(ra)
    code += li(5,TABLE)+[10 << 20 | 5 << 15 | 2 << 12 | 0x23] # sw a0, 0(t0)
    for lo,n in [(TABLE,4),*blocks]:
        code += li(17,64)+li(10,1)+li(11,lo)+li(12,n)+[0x73]
    return struct.pack(f"<{len(code)+5}I",*code,*li(17,93),*li(10,0),0x73)


def image(raw, case, entry):
    """A static ELF with page-aligned segments at the audit's addresses."""
    parts, blocks = [], [(ARENA,OBJECTS*OBJECT)]
    for p in ELFFile(io.BytesIO(raw)).iter_segments():
        if p["p_type"] == "PT_LOAD" and p["p_memsz"]:
            data = p.data()+bytes(p["p_memsz"]-p["p_filesz"])
            parts.append([p["p_vaddr"],p["p_flags"],data])
            if p["p_flags"] & 2: blocks.append((p["p_vaddr"],len(data)))
    regs = list(case["start"])
    parts += [[ARENA,6,case["arena"]],[STUB,5,stub(regs,entry,blocks)],[TABLE,6,bytes(4)],
              [SP-STACK,6,bytes(STACK)+case["stack"]]]
    pages = {}
    for at,flags,data in parts:
        for i,b in enumerate(data):
            page = pages.setdefault((at+i) >> 12,[0,bytearray(4096)])
            page[0] |= flags
            page[1][(at+i) & 4095] = b
    head = struct.pack("<16sHHIIIIIHHHHHH",b"\x7fELF\x01\x01\x01",2,243,1,STUB,52,0,0,52,32,len(pages),0,0,0)
    table, body = b"", b""
    for k,(page,(flags,data)) in enumerate(sorted(pages.items())):
        table += struct.pack("<8I",1,4096*(1+k),page << 12,page << 12,4096,4096,flags,4096)
        body += data
    assert 52+len(table) <= 4096
    return (head+table).ljust(4096,b"\0")+body, blocks


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf",type=Path,nargs="+")
    p.add_argument("--samples",type=int,default=10)
    p.add_argument("--seed",type=int,default=1)
    a = p.parse_args()
    runs, failures, steps = 0, [], 0
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder)/"case"
        for elf in a.elf:
            raw = elf.read_bytes()
            entry = int.from_bytes(raw[24:28],"little")
            program = Program(raw)
            # t0 holds the stub's scratch pointer and is caller-saved.
            good,_,_ = collect(program,entry,seed=a.seed,samples=a.samples,attempts=1000,controls=0)
            for i,case in enumerate(good):
                data,blocks = image(raw,case,entry)
                exe.write_bytes(data)
                exe.chmod(0o755)
                r = subprocess.run(["qemu-riscv32",exe],capture_output=True,timeout=20)
                want = case["regs"][10].to_bytes(4,"little")+b"".join(bytes(case["mem"][lo:lo+n]) for lo,n in blocks)
                runs += 1
                steps += case["steps"]
                if r.returncode or r.stdout != want:
                    failures.append([elf.stem,i,r.returncode,r.stdout[:4] == want[:4],r.stderr.decode()[:200]])
    print(json.dumps(dict(images=len(a.elf),runs=runs,instructions=steps,failures=len(failures),first=failures[:12]),indent=1))
    sys.exit(bool(failures))


if __name__ == "__main__":
    main()
