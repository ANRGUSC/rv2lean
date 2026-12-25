#!/usr/bin/env python3
"""Run the whole coverage comparison for one manifest, in resumable batches.

Each function gets its adaptive certificate, two audits and, unless seed 0 is
fully covered, a guided certificate. One JSON file per finished function keeps
a stopped run from losing work. `--tables` writes the three result tables.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import importlib.util
import json
from pathlib import Path
import subprocess
import time
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SAMPLES, PROOF, AUDIT, GUIDED, TRAIN, SEEDS = 200, 90, 60, 90, 101, (0,1)


def load(name):
    spec = importlib.util.spec_from_file_location("bench_"+name,HERE/(name+".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


A, W = load("admission"), load("workload")


def reason(error):
    lines = [x for x in str(error).splitlines() if x.strip()]
    deep = any("deep recursion" in x for x in lines)
    return ("evaluator recursion limit" if deep else lines[0] if lines else repr(error))[:160]


def one(row, folder):
    path = folder/"rows"/("C"+row["sha256"][:12]+".json")
    start, result = time.time(), dict(audit=[])
    for seed in SEEDS:
        try:
            r = A.case(row,SimpleNamespace(folder=folder/"adaptive",seed=seed,samples=SAMPLES,seconds=AUDIT,proof_seconds=PROOF))
        except Exception as error:
            r = {**dict.fromkeys(A.COLUMNS,""),"project":row["project"],"symbol":row["symbol"],"status":"error","reason":reason(error)}
        result["audit"].append(r)
    first = result["audit"][0]
    if first["status"] != "measured" or first["admitted"] != first["evaluated"]:
        try:
            result["guided"] = W.case(row,SimpleNamespace(folder=folder/"adaptive",output_folder=folder/"guided",train=TRAIN,
                                                         seed=SEEDS,samples=SAMPLES,seconds=GUIDED))
        except Exception as error:
            result["guided"] = [{**dict.fromkeys(W.COLUMNS,""),"project":row["project"],"symbol":row["symbol"],"status":"error",
                                 "seed":s,"evaluated":0,"undecided":0,"controls":0,"controls_admitted":0,"reason":reason(error)} for s in SEEDS]
    result["wall"] = round(time.time()-start,1)
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(result)+"\n")
    temporary.rename(path)
    print(row["project"],row["symbol"],first["status"],result["wall"],flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--manifest",required=True)
    p.add_argument("--folder",type=Path,required=True)
    p.add_argument("--jobs",type=int,default=2)
    p.add_argument("--seconds",type=float,default=float("inf"),help="start no new function after this time")
    p.add_argument("--retry-errors",action="store_true",help="rerun each failed function once, alone")
    p.add_argument("--tables",action="store_true")
    a = p.parse_args()
    folder = a.folder.resolve()
    for name in ("rows","adaptive","guided","first"): (folder/name).mkdir(parents=True,exist_ok=True)
    rows = [json.loads(x) for x in (HERE/(a.manifest+".jsonl")).read_text().splitlines()]
    path = lambda r,sub="rows": folder/sub/("C"+r["sha256"][:12]+".json")
    stop = time.time()+a.seconds
    if a.tables:
        done = [json.loads(path(r).read_text()) for r in rows]
        for name,columns,data in ((f"admission-{a.manifest}",A.COLUMNS,[d["audit"][0] for d in done]),
                                  (f"admission-{a.manifest}-seed1",A.COLUMNS,[d["audit"][1] for d in done]),
                                  (f"workload-{a.manifest}",W.COLUMNS,[x for d in done for x in d.get("guided",[])])):
            with (HERE/(name+".csv")).open("w",newline="") as f:
                w = csv.DictWriter(f,columns,lineterminator="\n")
                w.writeheader()
                w.writerows(data)
        return
    subprocess.run(["lake","build","RV2Lean.Admission","RV2Lean.Counted"],cwd=ROOT,check=True,stdout=subprocess.DEVNULL)
    if a.retry_errors:
        for r in rows:
            if time.time() >= stop: break
            if path(r,"first").exists(): continue
            d = json.loads(path(r).read_text())
            if any(x["status"] == "error" for x in [*d["audit"],*d.get("guided",[])]):
                path(r).rename(path(r,"first"))
                one(r,folder)
        return
    todo = [r for r in rows if not path(r).exists()]
    def bounded(r):
        if time.time() < stop: one(r,folder)
    with ThreadPoolExecutor(a.jobs) as pool: list(pool.map(bounded,todo))
    print("left",sum(not path(r).exists() for r in rows),flush=True)


if __name__ == "__main__":
    main()
