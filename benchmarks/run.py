#!/usr/bin/env python3
"""Compile 17 probes per compiler. Count only modules accepted by Lean."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import json
import subprocess as sp

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT/"build"/"probes"
NAMES = ("mix bigger square_n bump caller nested constant eight divide remainder "
         "high read_word read_pair sum_bytes recurrence compose indirect").split()
GCC = "riscv64-unknown-elf-gcc"


def run(*cmd):
    sp.run(cmd, check=True, cwd=ROOT)


def compile_all():
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT/"probes.rs").write_text((ROOT/"examples/kernels.rs").read_text() +
                                 (ROOT/"benchmarks/probes.rs").read_text())
    for cc, args in (("clang", ["clang-19","--target=riscv32-unknown-elf"]), ("gcc", [GCC])):
        run(*args, "-march=rv32im", "-mabi=ilp32", "-ffreestanding", "-O2",
            "-ffunction-sections", "-fno-unroll-loops", "-c", "benchmarks/probes.c", "-o", OUT/f"{cc}.o")
    run("rustc", "+1.85.0", "--edition=2021", "--target=riscv32im-unknown-none-elf",
        "--crate-type=lib", "-Copt-level=s", "-Cpanic=abort", "-Coverflow-checks=no",
        "--emit=obj", OUT/"probes.rs", "-o", OUT/"rustc.o")
    for cc in ["clang","gcc","rustc"]:
        for name in NAMES:
            elf = OUT/f"{cc}-{name}.elf"
            run("ld.lld-19","-m","elf32lriscv","--gc-sections","--build-id=none",
                "-T","examples/link.ld","-e",name, OUT/f"{cc}.o","-o",elf)
            yield elf


def check(job):
    root, elf = job
    dest = elf.with_name("Probe"+elf.stem.replace("-","_")+".lean")
    p = sp.run(["python3","tools/lift.py",elf,dest],cwd=root, capture_output=True,text=True,timeout=160)
    log = p.stdout+p.stderr
    elf.with_suffix(".log").write_text(log)
    if p.returncode:
        msg = log.strip().splitlines()[-1]
        if not msg.startswith("rv2lean: ") or "exit status" in msg:
            raise RuntimeError(f"{elf.name} failed verification. See {elf.with_suffix('.log')}")
        status = "rejected"
    else:
        msg = ""
        status = ("state-only" if "whole state only" in log else
                  "guarded" if "guarded structured" in log else "total")
        if "whole state" not in log:
            raise RuntimeError(f"Unrecognized output for {elf}")
    print(elf.stem,status,msg,flush=True)
    return elf.stem,dict(status=status,sha256=sha256(elf.read_bytes()).hexdigest(),reason=msg)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root",type=Path,default=ROOT,help="checkout of the lifter under test")
    parser.add_argument("--write",type=Path,help="record the reviewed results at this path")
    parser.add_argument("--compile-only",action="store_true")
    args=parser.parse_args()
    jobs = [(args.root.resolve(),elf) for elf in compile_all()]
    if args.compile_only: return
    sp.run(["lake","build","RV2Lean.Total"],cwd=args.root,check=True)
    with ThreadPoolExecutor(max_workers=2) as pool:
        results=dict(pool.map(check,jobs))
    encoded=json.dumps(results,indent=2,sort_keys=True)+"\n"
    (OUT/"actual.json").write_text(encoded)
    for cc in ["clang","gcc","rustc"]:
        print(cc,*[sum(r["status"]==s for k,r in results.items() if k.startswith(cc+"-"))
                   for s in ("total","guarded","state-only","rejected")])
    if args.write:
        args.write.write_text(encoded)
    elif encoded!=(ROOT/"benchmarks/results.json").read_text():
        raise SystemExit("Benchmark drift. Compare build/probes/actual.json with benchmarks/results.json.")


if __name__=="__main__":
    main()
