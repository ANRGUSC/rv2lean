"""Replay the locked original test cohort, using no case-specific inputs or hints."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed

import build
import check
import paired

def inputs():
    check.manifests()
    rows = list(map(json.loads, (build.HERE / "test.jsonl").read_text().splitlines()))
    for x in rows:
        path = build.OUT / x["project"] / "images" / (x["symbol"] + ".elf")
        if hashlib.sha256(path.read_bytes()).hexdigest() != x["sha256"]:
            raise ValueError("ELF drift: " + str(path))
        x["elf"] = str(path)
    return rows

def rebuild():
    check.manifests()
    rows = list(map(json.loads, (build.HERE / "test.jsonl").read_text().splitlines()))
    for key in sorted({r["project"] for r in rows}, key=lambda k: (k != "zlib", k)):
        build.fetch(key)
        build.compile_lib(key)
        build.link(key, {r["symbol"] for r in rows if r["project"] == key})
    inputs()

def blind_inputs():
    import blind_build
    path = build.HERE/"blind.jsonl"
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    check.require(digest=="c6923150ebbe604a02cc20da6b1ae2d0fc88917574715e599e3f9fb3e6ff1a66","blind manifest changed")
    rows = list(map(json.loads,path.read_text().splitlines()))
    check.require(rows==blind_build.sample(),"blind sampling drift")
    for x in rows:
        path = build.OUT/x["project"]/"images"/(x["symbol"]+".elf")
        check.require(hashlib.sha256(path.read_bytes()).hexdigest()==x["sha256"],"ELF drift")
        x.update(elf=str(path),witnessed=True)
    return rows

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--blind", action="store_true")
    p.add_argument("--rebuild", action="store_true")
    p.add_argument("--seconds", type=int, default=15)
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--label", default="heldout-15")
    p.add_argument("--retry-from", type=Path, action="append", help="repeat only earlier-pass misses; separate arm")
    a = p.parse_args()
    if a.rebuild:
        rebuild()
        return
    if a.blind and (a.label not in ("blind-15","blind-90","blind-600") or a.rebuild):
        p.error("use a blind label and blind_build.py for the new split")
    cases = blind_inputs() if a.blind else inputs()
    if a.retry_from:
        prior = []
        for path in a.retry_from:
            with path.open() as f:
                prior.extend(csv.DictReader(f))
        cohort = {(r["project"],r["symbol"]) for r in prior}
        if cohort != {(r["project"],r["symbol"]) for r in cases}:
            raise ValueError("retry source must cover the entire test split")
        won = {(r["project"],r["symbol"]) for r in prior if r["winner"]=="1"}
        cases = [r for r in cases if (r["project"],r["symbol"]) not in won]
    folder = build.OUT / a.label
    folder.mkdir(exist_ok=False)
    root = paired.ROOT
    sys.path.insert(0, str(root / "tools"))
    import fast
    start = time.monotonic()
    os.environ["RV2LEAN_BENCH_PREPARED"] = json.dumps(fast.prepare(root))
    prepare = time.monotonic() - start
    stats = dict(pool_peak_kib=0, pool_kib_s=0.)
    stop = threading.Event()
    recorder = threading.Thread(target=paired.monitor, args=(stop, stats), daemon=True)
    def launch(x):
        path = folder / ("Case" + x["sha256"][:16])
        with path.with_suffix(".log").open("w") as out:
            subprocess.run([sys.executable, str(Path(paired.__file__)), "_worker", str(root),
                            str(folder), str(a.seconds), json.dumps(x)], cwd=root,
                           stdout=out, stderr=out, check=True)
        group = json.loads(path.with_suffix(".rows").read_text())
        paired.audit(x, folder, group)
        return group
    start = time.monotonic()
    recorder.start()
    groups = {}
    try:
        with ThreadPoolExecutor(a.jobs) as pool:
            tasks = {pool.submit(launch, x): x for x in cases}
            for task in as_completed(tasks):
                x = tasks[task]
                try:
                    group = task.result()
                except Exception as ex:
                    # Keep audit/infrastructure failures in the denominator.
                    group = [dict(project=x["project"],symbol=x["symbol"],tier="runner",
                                  status="error",method="",winner=0,wall_ms="",cpu_ms="",
                                  rss_kib="",tree_kib="",sampled_cpu_ms="",proof_bytes=0,
                                  case_ms="",reason=repr(ex),cuts="",fields="",digest="")]
                groups[x["sha256"]] = group
                print(len(groups), sum(r["winner"] for g in groups.values() for r in g),
                      x["project"], x["symbol"], round(time.monotonic()-start, 2), flush=True)
    finally:
        elapsed = time.monotonic() - start
        stop.set()
        recorder.join()
    stats.update(elapsed=elapsed, jobs=a.jobs, seconds=a.seconds, prepare_seconds=prepare,
                 revision=subprocess.check_output(["git","rev-parse","HEAD"],cwd=root,text=True).strip(),
                 manifest_sha256=hashlib.sha256((build.HERE/("blind.jsonl" if a.blind else "test.jsonl")).read_bytes()).hexdigest(), cases=len(groups),
                 retry_from=[str(p) for p in a.retry_from] if a.retry_from else None)
    (build.HERE / (a.label+"-pool.json")).write_text(json.dumps(stats,indent=2)+"\n")
    rows = [r for x in cases for r in groups[x["sha256"]]]
    with (build.HERE / (a.label+".csv")).open("w") as f:
        w = csv.DictWriter(f,rows[0].keys(),lineterminator="\n")
        w.writeheader()
        w.writerows(rows)

if __name__ == "__main__":
    main()
