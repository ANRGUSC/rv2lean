"""Compare the automatic contract pass with the frozen first experiment on development."""
from collections import Counter
import argparse
import csv
import json

from check import HERE, STATUS, manifests, pair, require, summary

RESULTS = HERE / "contracts-results.csv"
COLUMNS = ("project", "symbol", "status", "detail", "span", "contracts", "loops", "indirect", "words", "shared")


def record(ids):
    """Generate new rows only after checking the actual Lean instruction images."""
    from artifacts import inspect, OUT
    folder = OUT / "dev-contracts"
    scores = json.loads((folder / "scores.json").read_text())
    require(set(scores) == {p+"/"+s for p,s in ids}, "unexpected scores")
    counts, rows = Counter(), []
    for line in (HERE / "dev.jsonl").read_text().splitlines():
        item = json.loads(line)
        inspect(item, [(folder, scores, counts)])
        project, symbol = item["project"], item["symbol"]
        key = project + "/" + symbol
        status, detail = scores[key]
        extras = [""] * 6
        if status in ("total", "guarded", "state"):
            stem = folder / ("Case" + item["sha256"][:16])
            report = json.loads(stem.with_suffix(".json").read_text())
            code = stem.with_suffix(".lean").read_text()
            span = report["selection"]
            flow = report.get("flow", {})
            expected = {"guarded": "guarded structured + whole state", "state": "whole state only"}
            require(report["certificate"] == expected.get(status,"total "+detail+" + whole state"),
                    f"certificate label mismatch for {key}")
            require(not report.get("layout"), f"supplied layout for {key}")
            require(not report.get("public_words") or "theorem transform_frame " in code,
                    f"missing frame for {key}")
            require(all("def "+name+" : Flow.Contract " in code
                        for name in flow.get("contracts", {}).values()), f"missing helper for {key}")
            extras = [int(span["end"],16)-int(span["start"],16), len(flow.get("contracts",{})),
                      len(flow.get("ranks",{})), len(report["indirect"]), len(report.get("public_words",[])),
                      sum(code.count(name+".sound ")>1 for name in flow.get("contracts",{}).values())]
        rows.append([project, symbol, status, detail, *extras])
    print("Audited images", dict(counts))
    with RESULTS.open("w",newline="") as out:
        csv.writer(out,lineterminator="\n").writerows([COLUMNS,*rows])


def check_probes(rows):
    with (HERE / "contracts-nonzero.csv").open() as stream:
        header, *probes = csv.reader(stream)
    require(header==["project","symbol","nonzero"], "invalid probe header")
    expected = [r[:2] for r in rows if r[2:4]==["total","fields"]]
    require([r[:2] for r in probes]==expected, "incomplete public word probes")
    require(all(len(r)==3 and r[2] in ("accepted","excluded","error","timeout")
                for r in probes), "invalid probe result")
    print("Nonzero probes",dict(Counter(r[2] for r in probes)))


def comparison(ids, checked_in=True):
    old = pair("dev",ids,None,None)
    with RESULTS.open() as stream:
        header, *new = csv.reader(stream)
    require(tuple(header)==COLUMNS and len(old)==len(new), "wrong contract table shape")
    rows = []
    for left, right in zip(old,new,strict=True):
        require(len(right)==len(COLUMNS) and left[:2]==right[:2], "case mismatch")
        status,detail = right[2:4]
        require(status in STATUS, "unknown status")
        if status in ("total","guarded","state"):
            span, helpers, loops, sites, words, shared = map(int,right[4:])
            require(span>0 and span%4==0 and min(loops,sites,words)>=0 and 0<=shared<=helpers,"invalid metrics")
            require((words>0)==(status=="total" and detail=="fields"),"inconsistent public words")
        else:
            require(not any(right[4:]), "metrics for unsuccessful lift")
        rows.append([*left[:2],*left[4:],status,detail])
    if checked_in:
        check_probes(new)
    print(summary(rows))
    print("Total methods",dict(Counter(r[5] for r in rows if r[4]=="total")))
    print("Rejections",dict(Counter(r[5].split(" at ")[0] for r in rows if r[4]=="rejected")))
    print("Functions with a contract, loop rank, indirect site, public words or reused contract",
          [sum(int(r[i] or 0)>0 for r in new) for i in range(5,10)])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--record",action="store_true",help="audit dev-contracts and overwrite contracts-results.csv")
    args = parser.parse_args()
    ids = manifests()["dev"]
    if args.record:
        record(ids)
    comparison(ids,checked_in=not args.record)
