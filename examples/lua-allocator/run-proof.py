"""Replay the upstream app and run the Lean-producing frontend on the first non-null free."""
from pathlib import Path
import json, os, re, resource, subprocess, sys, time

root = Path(__file__).resolve().parent
os.chdir(root)
py = sys.executable
rows = [json.loads(line) for line in subprocess.check_output([py,"run-init.py"],text=True).splitlines()]
row = next({k: int(v,16) for k,v in r.items()} for r in rows if r["block"]!="0x0" and r["free_list"]=="0x0")
# Offsets are for the documented RV32 build and must be confirmed in the original disassembly.
assert row == dict(L=0x806b4,block=0x80d60,size=32,g=0x80728,allocator=0x13084,ud=0,
                   gcdebt=0x96b,free_list=0,chunk_size=0x30),row
subprocess.run([py,"proof-pilot.py"],check=True)
fields = [(row["L"]+16,row["g"]), (row["g"],row["allocator"]), (row["g"]+4,row["ud"]),
          (row["g"]+12,row["gcdebt"]), (row["block"]-4,row["chunk_size"]), (0x8006c,0)]
args = [row["L"],row["block"],row["size"],1,1,1,1,1]
start = time.monotonic()
subprocess.run([py,"tools/realize.py","../lua-selected.elf","Pilot.lean",
                "--args", *map(str,args), *[x for a,w in fields for x in ("--word",f"{a}={w}")]],
               cwd="rv2lean",check=True)
print(f"Checked in {time.monotonic()-start:.3f}s; maximum child process RSS "
      f"{resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss/1024:.1f} MiB (Linux).")
subprocess.run([py,"verify-bytes.py"],check=True)
