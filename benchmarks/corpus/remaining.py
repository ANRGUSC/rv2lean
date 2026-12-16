"""Retry exactly the unresolved development set from frontier.csv, without changing historical ledgers."""
import argparse
import csv
import json
from concurrent.futures import ThreadPoolExecutor
from frontier import a, key, schedule, run, LEDGER, COLUMNS
from budget import ROOT, FRONTIER
from fast import session, prepare


def cohort():
    with LEDGER.open() as stream:
        ledger = list(csv.DictReader(stream))
        done = {key(r) for r in ledger if r["status"]=="total"}
        last = {key(r):r["tier"] for r in ledger if r["tier"]!="open"}
    items = []
    for x,_ in schedule():
        if key(x) not in done:
            # All remaining deeply checked misses exhausted either a latch
            # check or the extended checker. Replay the last closed route.
            items.append((x,last[key(x)]))
    a.require(len(items)==22,"unexpected recovery cohort")
    return items


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--group",choices=["short","extended","all","collect"],default="all")
    p.add_argument("--jobs",type=int,default=2)
    args = p.parse_args()
    a.BASE = a.OUT/"remaining"
    items = cohort()
    if args.group!="collect":
        context = prepare(ROOT)
        def retry(item):
            x,tier = item
            token = session.set(context)
            try:
                return run(x,tier,FRONTIER.get(tier,900))
            finally:
                session.reset(token)
        for mode in ("short","extended"):
            if args.group in (mode,"all"):
                with ThreadPoolExecutor(1 if mode=="extended" else args.jobs) as pool:
                    group = [i for i in items if (i[1]=="extended")==(mode=="extended")]
                    list(pool.map(retry,group[::-1] if mode=="extended" else group))
        if args.group!="all":
            return
    rows = []
    for x,tier in items:
        path = a.stem(x,tier)
        r = json.loads(path.with_suffix(".stats").read_text())
        a.require(key(r)==key(x) and r["tier"]==tier and (r["exit"]==0)==(r["status"]=="total"),"mismatch")
        r.pop("timeout",None)
        r.pop("widen",None)
        if r["status"]=="total":
            from hashlib import sha256
            code = path.with_suffix(".lean").read_bytes()
            a.require(sha256(code).hexdigest()==r["proof_sha256"],"changed module")
            a.audit(path.parent,x,r["method"])
            r["proof_bytes"] = len(code)
        rows.append(r)
    with (a.HERE/"speed-recovery.csv").open("w") as f:
        w = csv.DictWriter(f,COLUMNS+["proof_bytes"],lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


if __name__=="__main__":
    main()
