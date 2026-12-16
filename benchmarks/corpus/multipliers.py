"""Targeted post-run repeat of every archived scalar memory-limit failure."""
import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
import sys
from paired import inputs, HERE, ROOT


def trial(root,tag,cases):
    sys.path.insert(0,str(root/"tools"))
    import budget
    import fast
    budget.ROOT = root
    d = HERE/"build"/"multipliers"/tag
    d.mkdir(parents=True,exist_ok=True)
    fast.session.set(fast.prepare(root))
    for x in cases:
        path = d/("Case"+x["sha256"][:16]+".lean")
        r = budget.attempt(Path(x["elf"]),path,["--address",str(x["address"]),"--size",str(x["bytes"])],[],60)
        if r["status"]=="total":
            from domains import inspect_winner
            inspect_winner(x,d,{x["project"]+"/"+x["symbol"]:["total",r["method"]]})
            r.update(proof_bytes=path.stat().st_size,digest=sha256(path.read_bytes()).hexdigest())
        elif "excessive memory consumption" in path.with_suffix(".log").read_text():
            r["reason"]="Lean memory limit"
        r.pop("widen",None)
        print(tag,x["symbol"],r["status"],r["wall_ms"],r["rss_kib"],flush=True)
        yield dict(version=tag,project=x["project"],symbol=x["symbol"],**r)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("previous",type=Path)
    p.add_argument("--current",type=Path,default=ROOT)
    args = p.parse_args()
    with (HERE/"adaptive.csv").open() as f:
        failed = {(r["project"],r["symbol"]) for r in csv.DictReader(f)
                  if r["tier"]=="standard" and r["reason"]=="Lean memory limit"}
    cases = [x for x in inputs() if (x["project"],x["symbol"]) in failed]
    if not cases or len(cases)!=len(failed):
        raise ValueError("wrong cohort")
    # Both tags use the original measurement driver. The child generator,
    # Lake build and Lean environment come from the corresponding root.
    rows = [*trial(args.previous.resolve(),"previous",cases),*trial(args.current.resolve(),"current",cases)]
    with (HERE/"speed-multipliers.csv").open("w") as f:
        w = csv.DictWriter(f,list(dict.fromkeys(k for r in rows for k in r)),lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


if __name__=="__main__":
    main()
