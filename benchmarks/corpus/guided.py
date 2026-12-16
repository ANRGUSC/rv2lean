"""A separate history-informed second budget on paired misses with a known successful tier."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
import subprocess
import sys
import time

from paired import dev_hints, inputs, audit, ROOT, HERE
from compare_speed import key, read, save, summarize, paired


def targets():
    hints = dev_hints(("adaptive","late","memory","frontier","speed-recovery"))
    done = {key(r) for r in read("after") if int(r["winner"])}
    for x in inputs():
        k = key(x)
        if k in hints and k not in done:
            yield dict(x,preferred=hints[k])


def crossover(run,jobs):
    """Alternate order within pairs. Measure only cases where the first tier can change."""
    hints = dev_hints()
    eligible = [x for x in inputs() if hints.get(key(x),"standard")!="standard"]
    cases = sorted(eligible,key=lambda x:x["sha256"])[:32]
    def pair(item):
        i,x = item
        rows = []
        for j,arm in enumerate(("default","hint") if i%2==0 else ("hint","default")):
            plan = dict(x,preferred=hints[key(x)] if arm=="hint" else None)
            attempts = run(plan,"cross-"+arm)
            rows.extend(dict(arm=arm,period=j+1,**r) for r in attempts)
        return rows
    arms = {"default":{},"hint":{}}
    output = []
    with ThreadPoolExecutor(jobs) as pool:
        for i,rows in enumerate(pool.map(pair,enumerate(cases)),1):
            output.extend(rows)
            for arm in arms:
                arms[arm][key(rows[0])] = summarize([r for r in rows if r["arm"]==arm])
            if i%8==0:
                print("pairs",i,flush=True)
    save("crossover",output)
    result = paired(arms["default"],arms["hint"],list(map(key,cases)))
    result.update(eligible=len(eligible),jobs=jobs)
    (HERE/"speed-crossover-summary.json").write_text(json.dumps(result,indent=2)+"\n")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs",type=int,default=4)
    p.add_argument("--collect",action="store_true")
    p.add_argument("--crossover",action="store_true",help="compare frozen hints with ordinary scheduling on identical code")
    args = p.parse_args()
    if args.jobs<1:
        p.error("positive job count required")
    sys.path.insert(0,str(ROOT/"tools"))
    from fast import prepare
    if not args.collect:
        os.environ["RV2LEAN_BENCH_PREPARED"] = json.dumps(prepare(ROOT))
    def launch(x,label="guided"):
        folder = HERE/"build"/"paired"/label
        folder.mkdir(exist_ok=True,parents=True)
        path = folder/("Case"+x["sha256"][:16])
        if not args.collect:
            with path.with_suffix(".log").open("w") as stream:
                subprocess.run([sys.executable,HERE/"paired.py","_worker",ROOT,folder,
                                "15",json.dumps(x)],cwd=ROOT,stdout=stream,stderr=stream,check=True)
        group = json.loads(path.with_suffix(".rows").read_text())
        audit(x,folder,group)
        return [dict(preferred=x["preferred"],**r) for r in group]
    if args.crossover:
        return crossover(launch,args.jobs)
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
