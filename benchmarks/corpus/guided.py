"""A separate history-informed second budget on paired misses with a known successful tier."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import json
import os
import subprocess
import sys
import time

from paired import inputs, audit, ROOT, HERE
from compare_speed import key, read, save


def targets():
    scores = {}
    for name in ("adaptive","late","memory","frontier","speed-recovery"):
        with (HERE/(name+".csv")).open() as f:
            for r in csv.DictReader(f):
                if r["status"]!="total" or r["tier"]=="extended":
                    continue
                value = 1 if r["method"].startswith("restricted-") else 2
                if value>scores.get(key(r),(0,None))[0]:
                    scores[key(r)] = value,r["tier"]
    done = {key(r) for r in read("after") if int(r["winner"])}
    for x in inputs():
        k = key(x)
        if k in scores and k not in done:
            yield dict(x,preferred=scores[k][1])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs",type=int,default=4)
    p.add_argument("--collect",action="store_true")
    args = p.parse_args()
    sys.path.insert(0,str(ROOT/"tools"))
    from fast import prepare
    folder = HERE/"build"/"paired"/"guided"
    folder.mkdir(exist_ok=True,parents=True)
    if not args.collect:
        os.environ["RV2LEAN_BENCH_PREPARED"] = json.dumps(prepare(ROOT))
    def launch(x):
        path = folder/("Case"+x["sha256"][:16])
        if not args.collect:
            with path.with_suffix(".log").open("w") as stream:
                subprocess.run([sys.executable,HERE/"paired.py","_worker",ROOT,folder,
                                "15",json.dumps(x)],cwd=ROOT,stdout=stream,stderr=stream,check=True)
        group = json.loads(path.with_suffix(".rows").read_text())
        audit(x,folder,group)
        return [dict(preferred=x["preferred"],**r) for r in group]
    rows = []
    cases = list(targets())
    start = time.monotonic()
    with ThreadPoolExecutor(args.jobs) as pool:
        for i,group in enumerate(pool.map(launch,cases),1):
            rows.extend(group)
            if i%20==0 or i==len(cases):
                print(i,sum(r["winner"] for r in rows),round(time.monotonic()-start,3),flush=True)
    save("guided",rows)


if __name__=="__main__":
    main()
