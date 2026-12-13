#!/usr/bin/env python3
"""Exercise the exact RX images in QEMU and Spike and compare with Lean and Python."""
import argparse
import os
from pathlib import Path
import random
import subprocess as sp
import sys
from elftools.elf.elffile import ELFFile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from lift import extract

MASK = 2**32-1
BUILD = ROOT / "build/diff"
LINK = """
ENTRY(_start)
SECTIONS {
  . = 0x80000000;
  .text : { *(.text) }
  . = 0x80008000;
  .data : { *(.data) }
  . = 0x80010000;
  .program : { *(.program) }
}
"""
# All comparisons are full 32-bit, including values with the high bit set.
# A failure uses the same status code for Spike HTIF and Linux exit.
START = """
.option norvc
.option norelax
.section .text
.globl _start
_start:
  la sp, stack_top
  la s0, vectors
  la s1, end_vectors
test:
  lw a0, 0(s0)
  lw a1, 4(s0)
  lw a2, 8(s0)
  ARRAY_PTR
  la s2, stack_top
  call subject
  bne sp, s2, fail
  lw t0, 12(s0)
  bne a0, t0, fail
  li t0, 0
check:
  add t1, t0, s0
  lbu t2, 16(t1)
  lbu t3, 48(t1)
  bne t2, t3, fail
  addi t0, t0, 1
  li t1, 32
  bltu t0, t1, check
  addi s0, s0, 80
  bltu s0, s1, test
  li a0, 0
  j exit
fail:
  li a0, 1
exit:
  la t0, tohost
  slli t1, a0, 1
  ori t1, t1, 1
  sw t1, 0(t0)
  sw zero, 4(t0)  # complete the 64-bit HTIF command on RV32
  li t0, 40000
1: addi t0,t0,-1
  bnez t0, 1b
  li a7, 93
  ecall
.section .data
.balign 64
.globl tohost
tohost: .dword 0
.globl fromhost
fromhost: .dword 0
.space 256
.balign 16
stack_top:
vectors:
"""


def cases(tag):
    rng = random.Random(402)
    pool = [0, 1, 2, 0x7fffffff, 0x80000000, 0xfffffffe, MASK]
    triples = [(a, b, MASK) for a in pool for b in pool]
    triples += [tuple(rng.getrandbits(32) for _ in range(3)) for _ in range(31)]
    for k, (x, y, z) in enumerate(triples):
        data = [rng.randrange(256) for _ in range(32)]
        after = data.copy()
        if tag.endswith("_mix"):
            out = (x*y+z) & MASK
        elif tag.endswith("_bigger"):
            out = max(x, y)
        elif tag.endswith("_square_n"):
            y = k % 33
            out = pow(x, 2**y, 2**32)
        elif tag == "c_nested":
            y, z = k % 8, k // 8
            out = x
            for i in range(y, 0, -1):
                for j in range(z):
                    out = (out*out+j) & MASK
                out ^= i
        elif tag == "c_bump":
            x, y = 4, k % 29
            data[x] = after[x] = 255
            after[x:x+y] = [(b+1) % 256 for b in data[x:x+y]]
            out = sum(after[x:x+y])
        elif tag == "c_caller":
            out = (x*x+1) & MASK
            # The Lean run uses ra=0 and sp=32. The emulator uses a real stack.
            after[28:32] = [0]*4
        else:
            raise ValueError(tag)
        yield (x, y, z, data, out, after)


def run(*args):
    sp.run(args, check=True, timeout=90)


def harness(elf, vectors, imc=False):
    tag = elf.stem
    base, entry, _, code = extract(elf.read_bytes(), compressed=imc)
    assert base == (0x42010000 if imc else 0x80010000)
    text = START.replace("ARRAY_PTR", "addi a0, s0, 20" if tag == "c_bump" else "")
    for x, y, z, mem, out, after in vectors:
        expected_mem = after if tag == "c_bump" else mem
        text += f".word {x}, {y}, {z}, {out}\n.byte " + ",".join(map(str, mem+expected_mem))+"\n"
    text += 'end_vectors:\n.section .program,"ax"\n'
    for pos in range(0, len(code), 2):
        if pos == entry-base:
            text += "subject:\n"
        text += ".byte " + ",".join(map(str, code[pos:pos+2]))+"\n"
    if imc:
        tag = "imc_" + tag
    src, obj, exe = (BUILD / (tag+suffix) for suffix in (".S", ".o", ".elf"))
    src.write_text(text)
    run("clang-19", "--target=riscv32-unknown-elf", "-march=rv32im", "-mabi=ilp32", "-c", src, "-o", obj)
    script = BUILD / (tag+".ld")
    # Keep the harness near the original subject for PC-relative calls.
    script.write_text(LINK.replace("0x8000", "0x4200").replace("0x8001", "0x4201") if imc else LINK)
    run("ld.lld-19", "-m", "elf32lriscv", "-T", script, obj, "-o", exe)
    with exe.open("rb") as f:
        section = ELFFile(f).get_section_by_name(".program")
        assert section["sh_addr"] == base and section.data() == code
    return exe


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sail", type=Path, help="also run the reference Sail simulator, using its default RV32 profile")
    args = parser.parse_args()
    sail = args.sail.resolve() if args.sail else None
    os.chdir(ROOT)
    BUILD.mkdir(parents=True, exist_ok=True)
    inputs, expected = [], []
    for elf in sorted(Path("artifacts").rglob("*.elf")):
        imc = elf.parent.name == "imc"
        name = ("imc_" if imc else "") + elf.stem
        vectors = list(cases(elf.stem))
        for x, y, z, data, out, after in vectors:
            inputs.append(" ".join(map(str, [name, x, y, z, *data])))
            expected.append([out, *after])
        exe = harness(elf, vectors, imc)
        run("qemu-riscv32", exe)
        if imc:
            run("spike", "--isa=rv32imc", "-m0x42000000:0x1000000", "--pc=0x42000000", exe)
        else:
            run("spike", "--isa=rv32im", "-m16", exe)
        if sail and not imc:
            run(sail, "--rv32", "--inst-limit", "2000000", exe)
        engines = "QEMU + Spike + Sail" if sail and not imc else "QEMU + Spike"
        print(name, len(vectors), engines, "passed", flush=True)
    path = BUILD/"inputs.txt"
    path.write_text("\n".join(inputs)+"\n")
    result = sp.check_output(["lake", "env", "lean", "--run", "tests/Run.lean", path],
                             text=True, timeout=120)
    rows = result.splitlines()
    assert len(rows) == len(expected) == 1440
    for line, want, case in zip(rows, expected, inputs):
        assert list(map(int, line.split())) == want, (case, line, want)
    print(f"All {len(expected)} vectors also agree with lifted Lean including RAM and preserved registers.")


if __name__ == "__main__":
    main()
