#!/usr/bin/env python3
"""Recompute the coverage comparison from the committed tables, without Lean."""
import argparse
import csv
from pathlib import Path

HERE = Path(__file__).resolve().parent


def table(name):
    with (HERE/name).open() as f:
        return list(csv.DictReader(f))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("set",nargs="?",choices=("blind","dev","unseen"),default="blind")
    which = p.parse_args().set
    guided = table(f"workload-{which}.csv")
    for seed,name in (("0",f"admission-{which}.csv"),("1",f"admission-{which}-seed1.csv")):
        extra = {(r["project"],r["symbol"]):r for r in guided if r["seed"] == seed}
        rows = []
        for r in table(name):
            if r["status"] != "measured": continue
            x = extra.get((r["project"],r["symbol"]))
            if x is None:
                # No guided attempt, so the adaptive certificate counts for both.
                rate, path, k = float(r["rate"]), float(r["path_rate"]), int(r["paths_admitted"])
                rows.append((r,rate,rate,path,path,int(r["paths"]),k,k))
            elif int(x["evaluated"]):
                n = int(x["evaluated"])
                rows.append((r,int(x["prior_admitted"])/n,int(x["either"])/n,float(x["prior_path_rate"]),
                             float(x["either_path_rate"]),int(x["paths"]),int(x["prior_paths"]),int(x["either_paths"])))
        print(f"seed {seed}: {len(rows)} functions with an adaptive certificate and a decided sample")
        for label,part in (("all",rows),("no refusals",[r for r in rows if not r[0]["certificate"].startswith("restricted")]),
                           ("restricted",[r for r in rows if r[0]["certificate"].startswith("restricted")])):
            mean = lambda j: 100*sum(r[j] for r in part)/len(part)
            count = lambda j,test: sum(test(r[j]) for r in part)
            print(f"  {label}: n {len(part)}, inputs {mean(1):.1f}% -> {mean(2):.1f}%, path-weighted {mean(3):.1f}% -> {mean(4):.1f}%, "
                  f"paths {sum(r[6] for r in part)} -> {sum(r[7] for r in part)} of {sum(r[5] for r in part)}, "
                  f"full {count(1,lambda x:x == 1)} -> {count(2,lambda x:x == 1)}, "
                  f"below half {count(1,lambda x:x < .5)} -> {count(2,lambda x:x < .5)}, none {count(1,lambda x:not x)} -> {count(2,lambda x:not x)}")
        fresh = [r for r in extra.values() if r["prior"] == "none" and r["status"] == "checked"]
        print("  no adaptive certificate before:",", ".join(f"{r['symbol']} {r['new_admitted']}/{r['evaluated']}" for r in fresh))
        print("  controls",sum(int(r["controls"]) for r in extra.values()),"admitted",sum(int(r["controls_admitted"]) for r in extra.values()),
              "undecided",sum(int(r["undecided"]) for r in extra.values()))
    one = [r for r in guided if r["seed"] == "0"]
    print(f"guided certificates {sum(r['status'] == 'checked' for r in one)} of {len(one)} attempted")


if __name__ == "__main__":
    main()
