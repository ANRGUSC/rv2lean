#!/usr/bin/env python3
"""Recompute the joined-certificate tables from committed results, without Lean."""
import argparse
from collections import Counter
import csv
from pathlib import Path

HERE = Path(__file__).resolve().parent


def table(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def kind(certificate):
    return "none" if certificate in ("","none") else "restricted" if certificate.startswith("restricted") else "closed"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("set",choices=("blind","dev","unseen"))
    p.add_argument("--joined",type=Path,help="default: joined-SET.csv")
    p.add_argument("--seed",action="append",choices=("0","1"))
    a = p.parse_args()
    joined = table(a.joined or HERE/f"joined-{a.set}.csv")
    guided = {(r["project"],r["symbol"],r["seed"]):r for r in table(HERE/f"workload-{a.set}.csv")}
    ran = {(r["project"],r["symbol"],r["seed"]):r for r in joined}
    for seed in a.seed or ("0","1"):
        audit = table(HERE/f"admission-{a.set}{'' if seed == '0' else '-seed1'}.csv")
        rows, skipped, pending = [], 0, 0
        for r in audit:
            if r["status"] != "measured": continue
            key, n = (r["project"],r["symbol"],seed), int(r["evaluated"])
            old = guided.get(key)
            if old and int(old["evaluated"]): n0, before, before_path = int(old["evaluated"]), int(old["either"]), float(old["either_path_rate"])
            else: n0, before, before_path = n, int(r["admitted"]), float(r["path_rate"])
            x = ran.get(key)
            if x is None:
                if r["admitted"] == r["evaluated"] and kind(r["certificate"]) == "closed":
                    # Full and unrestricted already. The joined domain contains it by theorem.
                    skipped += 1
                    rows.append((r["project"],"closed","closed",1,1,1,1,1,1,1,1,int(r["paths"]),int(r["paths"]),int(r["paths"]),0,1,1,0))
                else: pending += 1
                continue
            if not int(x["evaluated"]):
                pending += 1
                continue
            m = int(x["evaluated"])
            rows.append((r["project"],kind(x["prior"]),kind(x["joined"] or x["prior"]),int(x["prior_admitted"])/m,before/n0,
                         int(x["prior_observable"])/m,int(x["admitted"])/m,float(x["prior_path_rate"]),before_path,
                         float(x["observable_path_rate"]),float(x["joined_path_rate"]),int(x["prior_paths"]),int(x["joined_paths"]),
                         int(x["paths"]),int(x["lost"]),int(x["published"])/m,float(x["published_path_rate"]),int(x["zero_measure"] or 0)))
        print(f"{a.set} seed {seed}: {len(rows)} functions with an adaptive certificate and a decided sample "
              f"({skipped} complete before, {pending} not decided or not run)")
        for label,part in (("all",rows),("adaptive restricted",[r for r in rows if r[1] == "restricted"]),
                           ("adaptive closed",[r for r in rows if r[1] == "closed"])):
            if not part: continue
            mean = lambda j: f"{100*sum(r[j] for r in part)/len(part):.1f}%"
            count = lambda j,test: sum(test(r[j]) for r in part)
            print(f"  {label}: n {len(part)}")
            print("    inputs: adaptive",mean(3),"| with earlier guided",mean(4),"| adaptive observable",mean(5),"| joined, fixed lists",mean(15),"| joined",mean(6))
            print("    path-weighted: adaptive",mean(7),"| with earlier guided",mean(8),"| adaptive observable",mean(9),"| joined, fixed lists",mean(16),"| joined",mean(10))
            print(f"    distinct paths {sum(r[11] for r in part)} -> {sum(r[12] for r in part)} of {sum(r[13] for r in part)}; "
                  f"full {count(3,lambda x:x == 1)} / {count(4,lambda x:x == 1)} -> {count(6,lambda x:x == 1)}; "
                  f"below half {count(3,lambda x:x < .5)} / {count(4,lambda x:x < .5)} -> {count(6,lambda x:x < .5)}; "
                  f"worse than with earlier guided {sum(r[6] < r[4] for r in part)}")
        print("  certificates before",dict(Counter(r[1] for r in rows)),"after",dict(Counter(r[2] for r in rows)),
              "| became closed",sum(r[1] != "closed" and r[2] == "closed" for r in rows),"of which",
              sum(r[1] != "closed" and r[2] == "closed" and r[17] for r in rows),"only with a loop that may not repeat")
        print("  states lost",sum(r[14] for r in rows))
        for project in sorted({r[0] for r in rows}):
            part = [r for r in rows if r[0] == project]
            mean = lambda j: f"{100*sum(r[j] for r in part)/len(part):.1f}%"
            print(f"    {project}: n {len(part)}, {mean(3)} | {mean(4)} -> {mean(6)}")
        mine = [r for r in joined if r["seed"] == seed]
        fresh = [r for r in mine if r["prior"] == "none" and r["status"] == "checked"]
        print("  first certificates:",", ".join(f"{r['symbol']} {kind(r['joined'])} {r['admitted']}/{r['evaluated']}" for r in fresh) or "none")
        print("  controls",sum(int(r["controls"]) for r in mine),"admitted",sum(int(r["controls_admitted"]) for r in mine),
              "undecided states",sum(int(r["undecided"]) for r in mine),"status",dict(Counter(r["status"] for r in mine)))


if __name__ == "__main__":
    main()
