"""Existing witness-producing modes on all inconclusive uniform audit cases."""
import csv
import hashlib
import json
import os
import re
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import threading

import heldout
from paired import ROOT, monitor
from check import HERE
from domains import inspect_winner
from recovery import audit as sparse_audit
sys.path.insert(0,str(ROOT/"tools"))
from budget import measure
import psutil

FLAGS=(
    ("explore",["--explore","--search-steps","8192"],90),
    ("sparse",["--sparse","--search-steps","8192"],90),
    ("refine",["--sparse","--expanded","--focus","--refine"],180),
)

def main():
    cases={(x["project"],x["symbol"]):x for x in heldout.inputs()}
    with (HERE/"heldout-inhabitation.csv").open() as f:
        rows=[cases[r["project"],r["symbol"]] for r in csv.DictReader(f) if r["status"]!="inhabited"]
    dest=HERE/"build"/"heldout-witness-retry"
    dest.mkdir(exist_ok=False)
    def run(x):
        results=[]
        for tier,flags,limit in FLAGS:
            folder=dest/tier
            folder.mkdir(exist_ok=True)
            stem=folder/("Case"+x["sha256"][:16])
            peak=0
            def sample(pid):
                nonlocal peak
                try:
                    p=psutil.Process(pid)
                    peak=max(peak,sum(q.memory_info().rss for q in [p,*p.children(recursive=True)])/1024)
                except psutil.Error:
                    pass
            cmd=[sys.executable,ROOT/"tools/lift.py",x["elf"],stem.with_suffix(".lean"),
                 "--report",stem.with_suffix(".json"),"--address",str(x["address"]),
                 "--size",str(x["bytes"]),"--auto","--require-summary",*flags]
            stats=measure(cmd,stem.with_suffix(".log"),limit,sample=sample)
            status="timeout" if stats["timeout"] else "rejected"
            method=reason=digest=""
            proof=0
            if stats["exit"]==0 and not stats["timeout"]:
                try:
                    code=stem.with_suffix(".lean").read_bytes()
                    report=json.loads(stem.with_suffix(".json").read_text())
                    cert=report["certificate"]
                    assert cert.startswith("total ") and b"theorem domain_inhabited " in code
                    assert not re.search(rb"\b(sorry|admit|axiom|native_decide)\b|#eval",code)
                    method=cert.split(" + ")[0][6:]
                    if "--sparse" in flags:
                        sparse_audit(folder,x,method)
                    else:
                        inspect_winner(x,folder,{x["project"]+"/"+x["symbol"]:["total",method]})
                    status="inhabited"
                    proof=len(code)
                    digest=hashlib.sha256(code).hexdigest()
                except Exception as ex:
                    status="audit-error"
                    reason=repr(ex)
            else:
                lines=stem.with_suffix(".log").read_text(errors="replace").strip().splitlines()
                reason=lines[-1][:160] if lines else ""
            results.append(dict(project=x["project"],symbol=x["symbol"],tier=tier,status=status,
                                method=method,**stats,tree_kib=round(peak),proof_bytes=proof,digest=digest,reason=reason))
            if status=="inhabited":
                break
        print(x["project"],x["symbol"],results[-1]["status"],flush=True)
        return results
    stop=threading.Event()
    stats=dict(pool_peak_kib=0,pool_kib_s=0.)
    th=threading.Thread(target=monitor,args=(stop,stats),daemon=True)
    start=time.monotonic()
    th.start()
    try:
        with ThreadPoolExecutor(2) as pool:
            results=[r for group in pool.map(run,rows) for r in group]
    finally:
        stop.set()
        th.join()
    stats.update(elapsed=time.monotonic()-start,cases=len(rows),jobs=2)
    (HERE/"heldout-witness-retry-pool.json").write_text(json.dumps(stats,indent=2)+"\n")
    with (HERE/"heldout-witness-retry.csv").open("w") as f:
        w=csv.DictWriter(f,results[0].keys(),lineterminator="\n")
        w.writeheader()
        w.writerows(results)

if __name__=="__main__":
    main()
