"""Prespecified external evaluation. A second attempt only follows a non-total result."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from collections import Counter
from hashlib import sha256
import argparse
import json
import subprocess as sp

from check import HERE, manifests, require
from run import OUT, run_one

DIGEST = "9b91be321e762acb079a87965881c3be60eff65969849d9dffc7d7bfc4f78c01"
ROOT = HERE.parents[1]
STAGES = {"standard":["--auto"], "search":["--auto","--explore","--search-steps","8192","--require-summary"]}


def sample():
    manifests()
    data = (HERE/"fresh.jsonl").read_bytes()
    require(sha256(data).hexdigest()==DIGEST,"unexpected fresh manifest")
    rows = list(map(json.loads,data.splitlines()))
    original = [json.loads(line) for split in ("dev","test")
                for line in (HERE/(split+".jsonl")).read_text().splitlines()]
    require(len(rows)==200 and not {r["project"] for r in rows} & {r["project"] for r in original},
            "project overlap or missing rows")
    for k in ("symbol","sha256","code","obj"):
        require(len({r[k] for r in rows+original})==1200,"duplicate "+k)
    return rows


def evaluate(item):
    outcomes = {}
    for name, flags in STAGES.items():
        key, row = run_one(ROOT,OUT/("fresh-"+name),item,flags)
        outcomes[name] = row
        if row[0]=="total":
            break
    return key,outcomes


def main():
    a = argparse.ArgumentParser()
    a.add_argument("--jobs",type=int,default=3)
    a.add_argument("--check-data",action="store_true")
    args = a.parse_args()
    items = sample()
    print(Counter(r["project"] for r in items),flush=True)
    if args.check_data:
        return
    sp.run(["lake","build","RV2Lean.Explore"],cwd=ROOT,check=True)
    results = {name:{} for name in STAGES}
    for name in STAGES:
        (OUT/("fresh-"+name)).mkdir(parents=True,exist_ok=True)
    with ThreadPoolExecutor(args.jobs) as pool:
        for task in as_completed([pool.submit(evaluate,r) for r in items]):
            key,outcomes = task.result()
            for name,row in outcomes.items():
                results[name][key] = row
                (OUT/("fresh-"+name)/"scores.json").write_text(json.dumps(results[name],sort_keys=True)+"\n")
            print(key,outcomes,flush=True)


if __name__=="__main__":
    main()
