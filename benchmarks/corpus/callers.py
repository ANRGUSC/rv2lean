#!/usr/bin/env python3
"""Count which finished certificates also get the every-caller theorem.

Reads a disclosed manifest and the folder of its adaptive modules. Each module
is extended by tools/every.py and checked by Lean from scratch.
"""
import argparse
import csv
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/"tools"))
from budget import bounded  # noqa: E402
from every import attach, attach_joined  # noqa: E402

FIELDS = ["project","symbol","result","premise","reason","seconds","certificate_sha256","module_sha256"]
AXIOMS = {"propext","Classical.choice","Quot.sound"}


def check(row, folder, keep, seconds, joined):
    name = "C"+row["sha256"][:12]+("Wide" if joined else "")
    out = dict(project=row["project"],symbol=row["symbol"],result="no certificate")
    source = folder/(name+".lean")
    if not source.is_file():
        return out
    code = source.read_text()
    out["certificate_sha256"] = sha256(code.encode()).hexdigest()
    try:
        module, kind = (attach_joined(code,name),"checked") if joined else attach(code,name)
    except ValueError as error:
        return dict(out,result="not extended",reason=str(error))
    out["module_sha256"] = sha256(module.encode()).hexdigest()
    start = time.monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        path = (keep or Path(tmp))/(name+".lean")
        path.write_text(module+f"#print axioms {name}.returns_to_every_caller\n")
        try:
            run = bounded(["lake","env","lean","-j1","-M6144","-s131072","-DwarningAsError=true",str(path)],seconds)
        except Exception as error:
            return dict(out,result="not extended",reason=type(error).__name__,seconds=round(time.monotonic()-start,1))
    out["seconds"] = round(time.monotonic()-start,1)
    log = run.stdout+run.stderr
    axioms = re.search(name+r"\.returns_to_every_caller' depends on axioms: \[(.*?)\]",log,re.S)
    used = set(re.split(r",\s*",axioms[1])) if axioms else set()
    if not run.returncode and used and used <= AXIOMS:
        return dict(out,result="every caller",premise="none" if kind=="leaf" else "callerConditions")
    reason = "check is false" if "is false" in log else "memory" if "memory" in log else "time" if "deterministic" in log else log[:200]
    return dict(out,result="not extended",reason=" ".join(reason.split()))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("manifest",type=Path)
    p.add_argument("modules",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--jobs",type=int,default=2)
    p.add_argument("--seconds",type=int,default=1200)
    p.add_argument("--keep",type=Path)
    p.add_argument("--joined",action="store_true",help="the folder holds joined modules, NAMEWide.lean")
    a = p.parse_args()
    rows = [json.loads(line) for line in a.manifest.read_text().splitlines()]
    done = {}
    if a.output.exists():
        done = {(r["project"],r["symbol"]):r for r in csv.DictReader(a.output.open())}
    if a.keep:
        a.keep.mkdir(parents=True,exist_ok=True)
        a.keep = a.keep.resolve()
    todo = [r for r in rows if (r["project"],r["symbol"]) not in done]
    with ThreadPoolExecutor(a.jobs) as pool:
        for job in as_completed([pool.submit(check,r,a.modules,a.keep,a.seconds,a.joined) for r in todo]):
            r = job.result()
            done[r["project"],r["symbol"]] = r
            print(r["project"],r["symbol"],r["result"],r.get("premise",""),r.get("reason","")[:100],r.get("seconds",""),flush=True)
            with a.output.open("w",newline="") as f:
                w = csv.DictWriter(f,FIELDS,lineterminator="\n")
                w.writeheader()
                w.writerows(done[r["project"],r["symbol"]] for r in rows if (r["project"],r["symbol"]) in done)


if __name__ == "__main__":
    main()
