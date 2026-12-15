"""Validate split integrity and summarize paired outcomes without optional exclusions."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import argparse
import csv
import json

HERE = Path(__file__).resolve().parent
LOCKS = {
    "dev": (800,"585625fb2ceeec31b3ece6741222669610e709884ff6b35f12e8d7e20ebf817f"),
    "test": (200,"4a9a39477ff963d1d8002f636887483dcc2557e17483d27e139d499c77ba01f1"),
}
STATUS = ("total","guarded","state","rejected","error","timeout")
FIELDS = ("project","symbol","baseline","baseline_detail","candidate","candidate_detail")


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def manifests():
    projects = json.loads((HERE/"projects.json").read_text())
    require(len({p["repo"].lower() for p in projects.values()}) == len(projects), "repeated repo")
    seen = {k:set() for k in ("symbol","obj","code","sha256")}
    result = {}
    for split,(count,digest) in LOCKS.items():
        data = (HERE/(split+".jsonl")).read_bytes()
        require(sha256(data).hexdigest() == digest, f"unexpected {split} digest")
        rows = [json.loads(s) for s in data.splitlines()]
        require(len(rows)==count, "wrong split size")
        for r in rows:
            require(projects[r["project"]]["split"]==split,"project leakage")
            for k in seen:
                require(r[k] not in seen[k], f"repeated {k}")
                seen[k].add(r[k])
            require(16 <= r["bytes"] <= 256 and r["bytes"]%4 == r["address"]%4 == 0,"bad extent")
        result[split] = [(r["project"],r["symbol"]) for r in rows]
    return result


def pair(split, ids, base, candidate):
    path = HERE/(split+"-results.csv")
    if base:
        left,right = [json.loads(f.read_text()) for f in (base,candidate)]
        require(set(left)==set(right)=={p+"/"+s for p,s in ids},"missing or unexpected results")
        with path.open("w", newline="") as f:
            w = csv.writer(f,lineterminator="\n")
            w.writerow(FIELDS)
            for p,s in ids:
                key = p+"/"+s
                w.writerow([p,s,*left[key],*right[key]])
    with path.open() as f:
        data = list(csv.reader(f))
    require(tuple(data[0])==FIELDS and [tuple(row[:2]) for row in data[1:]]==ids,"case mismatch")
    for row in data[1:]:
        require(len(row)==6 and row[2] in STATUS and row[4] in STATUS,"invalid outcome")
    return data[1:]


def summary(rows):
    lines = ["| Project | N | Total before | Total after | Guarded | State only | Rejected | Errors | Timeouts |",
             "|---|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for project in sorted({r[0] for r in rows})+[None]:
        subset = [r for r in rows if not project or r[0]==project]
        before = Counter(r[2] for r in subset)
        after = Counter(r[4] for r in subset)
        values = [project or "**All**",len(subset),before["total"],*(after[s] for s in STATUS)]
        lines.append("| "+" | ".join(map(str,values))+" |")
    changes = Counter((r[2],r[4]) for r in rows)
    gained = sum(n for (a,b),n in changes.items() if a!="total" and b=="total")
    lost = sum(n for (a,b),n in changes.items() if a=="total" and b!="total")
    failures = sum(n for (a,b),n in changes.items() if a in ("timeout","error") and b=="total")
    lines.extend(["",f"The candidate retained {changes['total','total']} total summaries, gained {gained} "
                  f"and lost {lost}. Of the gains, {failures} followed baseline errors or timeouts.",
                  "", "| Baseline → candidate | Total | Guarded | State only | Rejected | Error | Timeout |",
                  "|---|---:|---:|---:|---:|---:|---:|"])
    for s in STATUS:
        lines.append("| "+s+" | "+" | ".join(str(changes[s,t]) for t in STATUS)+" |")
    return "\n".join(lines)


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("--split",choices=LOCKS)
    a.add_argument("--pair",nargs=2,type=Path,metavar=("BASE","CANDIDATE"))
    a.add_argument("--data-only",action="store_true")
    args = a.parse_args()
    if args.pair and not args.split:
        a.error("--pair needs --split")
    for split,ids in manifests().items():
        if args.split and split!=args.split:
            continue
        print(f"## {split} ({len(ids)})\n")
        if not args.data_only:
            print(summary(pair(split,ids,*(args.pair or (None,None))))+"\n")
