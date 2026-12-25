#!/usr/bin/env python3
"""Audit the input coverage of witnessed certificates for one locked manifest.

Generation uses the ordinary adaptive CLI. The audit runs afterwards and never
influences which proof is kept. Results are separate from every closed count.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import json
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT/"tools"))
import admission

COLUMNS = ("project","symbol","status","certificate","evaluated","admitted","rate","low","high","observable",
           "observable_rate","paths","paths_admitted","paths_observable","path_rate","observable_path_rate",
           "edges","edges_admitted","edges_observable","unlisted","refused","precision",
           "fault_controls","null_controls","controls_admitted","draws","long","elf_sha256","certificate_sha256","reason")


def case(row, a):
    name = "C"+row["sha256"][:12]
    elf = HERE/"build"/row["project"]/"images"/(row["symbol"]+".elf")
    module, report = a.folder/(name+".lean"), a.folder/(name+".json")
    out = dict.fromkeys(COLUMNS,"")
    out.update(project=row["project"],symbol=row["symbol"])
    if not report.exists():
        with (a.folder/(name+".log")).open("w") as log:
            subprocess.run([ROOT/"bin/rv2lean",elf,module,"--symbol",row["symbol"],"--adaptive","--witnessed",
                            "--adaptive-seconds",str(a.proof_seconds),"--report",report],cwd=ROOT,stdout=log,stderr=log)
    if not module.exists():
        return {**out,"status":"no certificate"}
    out["certificate"] = json.loads(report.read_text())["certificate"].split(" + ")[0].removeprefix("total ")
    try:
        r = admission.audit(elf,module,seed=a.seed,samples=a.samples,seconds=a.seconds)
    except (ValueError,subprocess.CalledProcessError) as error:
        return {**out,"status":"error","reason":str(error).splitlines()[0][:160]}
    (a.folder/(name+".admission.json")).write_text(json.dumps(r,indent=1)+"\n")
    out.update({k:r[k] for k in COLUMNS if k in r and k != "draws"})
    out.update(status="measured" if r["evaluated"] else "evaluation limit" if r["draws"].get("return") else "no clean run",draws=sum(r["draws"].values()),long=r["draws"].get("long",0))
    if r["evaluated"]:
        out.update(low=r["rate_95"][0],high=r["rate_95"][1],unlisted=r["causes"].get("unlisted memory word",0),
                   refused=r["causes"].get("refused path",0),precision=r["causes"].get("checker precision",0))
    if "fault_controls_admitted" in r:
        out["controls_admitted"] = r["fault_controls_admitted"]+r["null_controls_admitted"]
    return out


def report(rows):
    m = [r for r in rows if r["status"] == "measured"]
    num = lambda r,k: float(r[k])
    print("status",dict(Counter(r["status"] for r in rows)))
    for label,part in [("all",m),("unrestricted",[r for r in m if not r["certificate"].startswith("restricted")]),
                       ("restricted",[r for r in m if r["certificate"].startswith("restricted")])]:
        if not part: continue
        n = len(part)
        mean = lambda k: sum(num(r,k) for r in part)/n
        print(f"{label}: n={n} mean input {mean('rate'):.3f}->{mean('observable_rate'):.3f}, "
              f"mean path {mean('path_rate'):.3f}->{mean('observable_path_rate'):.3f}, "
              f"zero {sum(not num(r,'admitted') for r in part)}->{sum(not num(r,'observable') for r in part)}, "
              f"all {sum(num(r,'rate') == 1 for r in part)}->{sum(num(r,'observable_rate') == 1 for r in part)}, "
              f"paths {int(sum(num(r,'paths_admitted') for r in part))}->{int(sum(num(r,'paths_observable') for r in part))}"
              f"/{int(sum(num(r,'paths') for r in part))}, "
              f"edges {int(sum(num(r,'edges_admitted') for r in part))}->{int(sum(num(r,'edges_observable') for r in part))}"
              f"/{int(sum(num(r,'edges') for r in part))}")
    lost = {k:sum(num(r,k)/num(r,"evaluated") for r in m) for k in ("unlisted","refused","precision")}
    print("function-weighted loss",{k:round(v,2) for k,v in lost.items()})
    print("controls",*(int(sum(float(r[k] or 0) for r in rows)) for k in ("fault_controls","null_controls","controls_admitted")))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--manifest",default="blind")
    p.add_argument("--folder",type=Path,required=True,help="certificate directory, reused when present")
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--jobs",type=int,default=2)
    p.add_argument("--samples",type=int,default=200)
    p.add_argument("--seconds",type=int,default=120)
    p.add_argument("--proof-seconds",type=int,default=90)
    p.add_argument("--seed",type=int,default=0)
    p.add_argument("--project",action="append",help="limit to these projects")
    p.add_argument("--summary",action="store_true",help="recompute totals from an existing table")
    a = p.parse_args()
    if a.summary:
        with a.output.open() as f: return report(list(csv.DictReader(f)))
    a.folder = a.folder.resolve()
    a.folder.mkdir(parents=True,exist_ok=True)
    subprocess.run(["lake","build","RV2Lean.Admission","RV2Lean.Counted"],cwd=ROOT,check=True,stdout=subprocess.DEVNULL)
    rows = [json.loads(x) for x in (HERE/(a.manifest+".jsonl")).read_text().splitlines()]
    rows = [r for r in rows if not a.project or r["project"] in a.project]
    start = time.monotonic()
    with ThreadPoolExecutor(a.jobs) as pool:
        done = list(pool.map(lambda r: case(r,a),rows))
    with a.output.open("w",newline="") as f:
        w = csv.DictWriter(f,COLUMNS,lineterminator="\n")
        w.writeheader()
        w.writerows(done)
    print(f"{len(done)} functions in {time.monotonic()-start:.0f} s")
    report(done)


if __name__ == "__main__":
    main()
