"""Bounded paired dev-only throughput experiment. Run with a clean, built checkout."""
import argparse
import csv
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from types import SimpleNamespace

import psutil

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def inputs():
    rows = list(map(json.loads,(HERE/"dev.jsonl").read_text().splitlines()))
    if len(rows)!=800 or len({r["sha256"] for r in rows})!=800:
        raise ValueError("development cohort mismatch")
    for x in rows:
        elf = HERE/"build"/x["project"]/"images"/(x["symbol"]+".elf")
        if hashlib.sha256(elf.read_bytes()).hexdigest()!=x["sha256"]:
            raise ValueError("wrong ELF "+str(elf))
        x["elf"] = str(elf)
    return rows


def dev_hints(ledgers=("adaptive","late","memory","frontier")):
    """Choose a strategy from frozen development outcomes, never a verdict."""
    scores = {}
    for name in ledgers:
        with (HERE/(name+".csv")).open() as stream:
            for row in csv.DictReader(stream):
                # Extended requires knowledge of the previous failed strategy.
                if row["status"]!="total" or row["tier"]=="extended":
                    continue
                key = (row["project"],row["symbol"])
                value = 1 if row["method"].startswith("restricted-") else 2
                if value>scores.get(key,(0,None))[0]:
                    scores[key] = value,row["tier"]
    return {k:tier for k,(_,tier) in scores.items()}


def worker(root,folder,limit,x):
    sys.path.insert(0,str(root/"tools"))
    import budget
    if "RV2LEAN_BENCH_PREPARED" in os.environ:
        import fast
        fast.session.set(json.loads(os.environ["RV2LEAN_BENCH_PREPARED"]))
    name = "Case"+x["sha256"][:16]
    path = folder/name
    args = SimpleNamespace(elf=Path(x["elf"]),output=path.with_suffix(".lean"),
        name=name,report=path.with_suffix(".json"),symbol=None,address=x["address"],preferred=x.get("preferred"),
        size=x["bytes"],target=[],adaptive_seconds=limit,check=False,no_z3=False,witnessed=x.get("witnessed",False))
    original = budget.measure
    measurements = []
    def measure(cmd,log,seconds,**opts):
        stop = threading.Event()
        peak = cpu = 0
        parent = psutil.Process()
        def sample():
            nonlocal peak,cpu
            while not stop.wait(.1):
                rss = ticks = 0
                for child in parent.children(recursive=True):
                    try:
                        rss += child.memory_info().rss
                        t = child.cpu_times()
                        ticks += t.user+t.system+t.children_user+t.children_system
                    except psutil.Error:
                        continue
                peak, cpu = max(peak,rss),max(cpu,ticks)
        th = threading.Thread(target=sample,daemon=True)
        th.start()
        try:
            r = original(cmd,log,seconds,**opts)
        finally:
            stop.set()
            th.join()
        proof = log.with_suffix(".lean")
        measurements.append(dict(tree_kib=peak//1024,sampled_cpu_ms=round(cpu*1000),
            proof_bytes=proof.stat().st_size if proof.exists() else 0))
        return r
    budget.measure = measure
    start = time.monotonic()
    try:
        budget.adaptive(args)
    except ValueError as ex:
        if str(ex)!="all adaptive attempts failed":
            raise
    finally:
        budget.measure = original
    elapsed = round((time.monotonic()-start)*1000)
    report = json.loads(args.report.read_text())
    data = report["adaptive"]
    results = []
    for r,m in zip(data["attempts"],measurements,strict=True):
        won = r["tier"]==data["winner"]
        if won:
            source = args.output.read_text()
            if x["sha256"] not in source or "_correct" not in source:
                raise ValueError("missing digest or transform")
        results.append(dict(project=x["project"],symbol=x["symbol"],tier=r["tier"],status=r["status"],
            method=r["method"],winner=int(won),wall_ms=r["wall_ms"],cpu_ms=r["cpu_ms"],
            rss_kib=r["rss_kib"],**m,case_ms=elapsed,reason=r["reason"][:120],
            cuts=len(report.get("flow",{}).get("blocked",{})) if won else "",
            fields=len(report.get("witness",{}).get("fields",[])) if won else "",
            digest=hashlib.sha256(source.encode()).hexdigest() if won else ""))
    path.with_suffix(".rows").write_text(json.dumps(results))


def audit(x,folder,group):
    """Independently extract selected bytes from every winner in a campaign."""
    from domains import inspect_winner
    from recovery import audit as check_sparse
    if not group or any((r["project"],r["symbol"])!=(x["project"],x["symbol"]) for r in group):
        raise ValueError("cohort or row mismatch")
    path = folder/("Case"+x["sha256"][:16])
    data = json.loads(path.with_suffix(".json").read_text())
    winner = data["adaptive"]["winner"]
    best = max(group,key=lambda r:0 if r["status"]!="total" else
               1 if r["method"].startswith("restricted-") else 2)
    if (winner is not None)!=(best["status"]=="total") or sum(r["winner"] for r in group)!=int(bool(winner)):
        raise ValueError("winner mismatch")
    if not winner:
        return
    code = path.with_suffix(".lean").read_bytes()
    if (not best["winner"] or best["tier"]!=winner or data["sha256"]!=x["sha256"]
            or best["digest"]!=hashlib.sha256(code).hexdigest() or best["proof_bytes"]!=len(code)
            or re.search(rb"\b(sorry|admit|axiom|native_decide)\b|#eval",code)):
        raise ValueError("unchecked or stale output")
    if x.get("witnessed"):
        if not all(("theorem "+n+" ").encode() in code for n in
                   ("domain_inhabited","transform_correct","transform_frame")):
            raise ValueError("missing witnessed summary")
    kind = best["method"]
    if "sparse_selection" in data:
        check_sparse(folder,x,kind)
    else:
        inspect_winner(x,folder,{x["project"]+"/"+x["symbol"]:["total",kind]})


class Capacity:
    """Admit work by prior peak RSS. A single outlier can still run alone."""
    def __init__(self,mib):
        self.limit = 1024*mib
        self.used = 0
        self.cv = threading.Condition()

    @contextmanager
    def reserve(self,kib):
        with self.cv:
            self.cv.wait_for(lambda:not self.limit or not self.used or self.used+kib<=self.limit)
            self.used += kib
        try:
            yield
        finally:
            with self.cv:
                self.used -= kib
                self.cv.notify_all()


def estimates(path,cases):
    # Read only the cost columns for the requested development keys.
    cohort = {(x["project"],x["symbol"]) for x in cases}
    weights = {}
    if path:
        with path.open() as f:
            for row in csv.DictReader(f):
                key = row["project"],row["symbol"]
                if key not in cohort:
                    continue
                ram,time_ms = weights.get(key,(0,0))
                weights[key] = (max(ram,int(row["tree_kib"]),int(row["rss_kib"])),
                                time_ms+int(row["wall_ms"]))
    return {x["sha256"]:weights.get((x["project"],x["symbol"]),(1024*1024,0)) for x in cases}


def monitor(stop,stats):
    """Simultaneous sum over the entire pool, including the Python workers."""
    proc = psutil.Process()
    last = time.monotonic()
    while not stop.wait(.1):
        rss = 0
        for child in [proc,*proc.children(recursive=True)]:
            try:
                rss += child.memory_info().rss//1024
            except psutil.Error:
                continue
        now = time.monotonic()
        stats["pool_peak_kib"] = max(stats["pool_peak_kib"],rss)
        stats["pool_kib_s"] += rss*(now-last)
        last = now


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("label")
    p.add_argument("--root",type=Path,default=ROOT)
    p.add_argument("--jobs",type=int,default=6)
    p.add_argument("--seconds",type=int,default=15)
    p.add_argument("--collect",action="store_true")
    p.add_argument("--resume",action="store_true")
    p.add_argument("--cold",action="store_true",help="disable batch preparation and producer caches")
    p.add_argument("--sample",type=int,help="first N by SHA-256, without looking at outcomes")
    p.add_argument("--dev-hints",action="store_true",help="try a pre-campaign strategy, rechecking every proof")
    p.add_argument("--history",type=Path,help="stage CSV for peak RSS estimates and longest-first order")
    p.add_argument("--memory-mib",type=int,default=0,help="target in-flight RSS, zero disables admission control")
    p.add_argument("--monitor-pool",action="store_true",help="also record aggregate RSS for all concurrent jobs")
    args = p.parse_args()
    if args.memory_mib<0:
        p.error("memory target must be nonnegative")
    if not re.fullmatch(r"[A-Za-z0-9_-]+",args.label):
        p.error("use a simple benchmark label")
    if args.jobs<1 or args.seconds<1 or (args.sample is not None and not 1<=args.sample<=800):
        p.error("positive jobs, seconds and sample of at most 800 required")
    root = args.root.resolve()
    folder = HERE/"build"/"paired"/args.label
    folder.mkdir(parents=True,exist_ok=True)
    cases = inputs()
    if args.dev_hints:
        hints = dev_hints()
        for x in cases:
            x["preferred"] = hints.get((x["project"],x["symbol"]))
    if args.sample:
        cases = sorted(cases,key=lambda x:x["sha256"])[:args.sample]
    os.environ.pop("RV2LEAN_BENCH_PREPARED",None)
    if (root/"tools/fast.py").is_file() and not args.cold and not args.collect:
        sys.path.insert(0,str(root/"tools"))
        import fast
        start = time.monotonic()
        os.environ["RV2LEAN_BENCH_PREPARED"] = json.dumps(fast.prepare(root))
        print("prepare",time.monotonic()-start,flush=True)
    weights = estimates(args.history,cases)
    capacity = Capacity(args.memory_mib)
    if args.history:
        cases.sort(key=lambda x:-weights[x["sha256"]][1])
    def launch(x):
        path = folder/("Case"+x["sha256"][:16])
        if not args.collect and not (args.resume and path.with_suffix(".rows").exists()):
            with capacity.reserve(weights[x["sha256"]][0]),path.with_suffix(".log").open("w") as out:
                subprocess.run([sys.executable,Path(__file__).resolve(),"_worker",root,folder,
                                str(args.seconds),json.dumps(x)],cwd=root,stdout=out,stderr=out,check=True)
        group = json.loads(path.with_suffix(".rows").read_text())
        if args.dev_hints:
            for r in group:
                r["preferred"] = x["preferred"]
        return group
    start = time.monotonic()
    rows = []
    stats = dict(pool_peak_kib=0,pool_kib_s=0.)
    stop = threading.Event()
    if args.monitor_pool and not args.collect:
        recorder = threading.Thread(target=monitor,args=(stop,stats),daemon=True)
        recorder.start()
    with ThreadPoolExecutor(args.jobs) as pool:
        for i,group in enumerate(pool.map(launch,cases),1):
            rows.extend(group)
            if i%25==0:print(i,sum(r["winner"] for r in rows),round(time.monotonic()-start,2),flush=True)
    elapsed = time.monotonic()-start
    print("elapsed",elapsed,flush=True)
    if args.monitor_pool and not args.collect:
        stop.set()
        recorder.join()
        stats.update(elapsed=elapsed,jobs=args.jobs,memory_mib=args.memory_mib,
                     seconds=args.seconds,dev_hints=args.dev_hints,history=args.history.name if args.history else None)
        (HERE/(args.label+"-pool.json")).write_text(json.dumps(stats,indent=2)+"\n")
    groups = {}
    for row in rows:
        groups.setdefault((row["project"],row["symbol"]),[]).append(row)
    for x in cases:
        audit(x,folder,groups[x["project"],x["symbol"]])
    with (HERE/(args.label+".csv")).open("w") as f:
        w = csv.DictWriter(f,rows[0].keys(),lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


if __name__=="__main__":
    if sys.argv[1:2]==["_worker"]:
        worker(Path(sys.argv[2]),Path(sys.argv[3]),int(sys.argv[4]),json.loads(sys.argv[5]))
    else:
        main()
