"""Rebuild a targeted development-only experiment. No held-out data is selected."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import argparse
import csv
import io
import json
import sys

from artifacts import inspect
from domains import ROOT, OUT, SEARCH, inspect_winner, run_one
from check import manifests, require
sys.path.insert(0,str(ROOT/"tools"))
from firmware import ELFFile, Symbols
from discover import discover


HEADER = ["project","symbol","mode","status","method","blocked","probe_used_table"]


def check_ledger(items, path):
    with path.open() as f:
        reader = csv.DictReader(f)
        require(reader.fieldnames==HEADER,"unexpected dispatch columns")
        rows = list(reader)
    ids = {(x["project"],x["symbol"]) for x in items}
    seen, counts = set(), Counter()
    for r in rows:
        key = r["project"],r["symbol"]
        mode, status, method = r["mode"],r["status"],r["method"]
        require(key in ids and (key,mode) not in seen and mode in ("tables","callbacks"),
                "unexpected or duplicate development row")
        seen.add((key,mode))
        cuts, hit = r["blocked"],r["probe_used_table"]
        if status in ("error","timeout","rejected"):
            require(not any((method,cuts,hit)),"failed attempt has evidence")
        elif mode=="callbacks":
            require(status=="guarded" and method=="callbacks" and cuts.isdigit() and hit=="",
                    "callback theorem mislabeled")
        else:
            require(status=="total" and cuts.isdigit() and hit in ("0","1") and
                    method.removeprefix("restricted-") in ("inputs","descriptors") and
                    bool(int(cuts))==method.startswith("restricted-"),"bad table result")
        counts[mode,status,cuts=="0"] += 1
    require(Counter(m for _,m in seen)=={"callbacks":31,"tables":41},"dispatch cohort changed")
    print(counts)


def cases(items):
    for x in items:
        path = OUT/x["project"]/"images"/(x["symbol"]+".elf")
        raw = path.read_bytes()
        require(sha256(raw).hexdigest()==x["sha256"],"ELF drift "+str(path))
        f = ELFFile(io.BytesIO(raw))
        r = {}
        start, n = x["address"], x["bytes"]
        discover(f,start,n,r,{},Symbols(f))
        if r["tables"]:
            yield "tables", x, r
        if any(start <= int(pc,0) < start+n and reason=="unresolved JALR"
               for pc,reason in r["refused"].items()):
            yield "callbacks", x, r


def measure(case):
    mode, x, r = case
    folder = OUT/("dev-"+mode)
    folder.mkdir(exist_ok=True)
    options = SEARCH+["--search-steps","8192"] if mode=="tables" else ["--auto","--open-calls"]
    key, score = run_one(ROOT,folder,x,options)
    status, detail = score
    cuts = hit = ""
    if status in ("guarded","total"):
        report = json.loads((folder/("Case"+x["sha256"][:16]+".json")).read_text())
        cuts = len(report["flow"]["blocked"])
        if mode=="tables":
            require(status=="total","wrong table result")
            inspect_winner(x,folder,{key:score})
            hit = int(any(pc in r["tables"] for pc,_ in report["witness"]["transfers"]))
        else:
            require(score==["guarded","callbacks"],"wrong callback result")
            inspect(x,[(folder,{key:score},Counter())])
    print(key,mode,status,detail,cuts,hit,flush=True)
    return [x["project"],x["symbol"],mode,status,detail if status in ("guarded","total") else "",cuts,hit]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs",type=int,default=3)
    parser.add_argument("--check",action="store_true",help="validate the published ledger without rerunning Lean")
    args = parser.parse_args()
    manifests()
    items = list(map(json.loads,(OUT.parent/"dev.jsonl").read_text().splitlines()))
    require(len(items)==800,"wrong development split")
    if args.check:
        return check_ledger(items,OUT.parent/"dispatch.csv")
    with ThreadPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(measure,cases(items)))
    with (OUT/"dispatch.csv").open("w",newline="") as f:
        csv.writer(f,lineterminator="\n").writerows([HEADER,*rows])
    check_ledger(items,OUT/"dispatch.csv")


if __name__=="__main__":
    main()
