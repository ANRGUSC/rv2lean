"""Audit every successful ELF/Lean pair, or summarize the checked-in ledgers."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import argparse
import csv
import json
import subprocess as sp

from check import HERE, STATUS, manifests, require
from evaluate import ROOT, STAGES, sample
from run import OUT, run_one

LOCKED = {
    "dev": "366798039f215b5dbe2ab164dff82b288fcec45b469b2fd4aa438ef413e6703c",
    "fresh": "73196776a12b6f4b1cd8581c0ead584ea0dd47041794a234593f14ffad9e6583",
}
BASE = ["--auto"]
SEARCH = BASE + ["--explore","--require-summary"]
DEV = {"replay":BASE, "retry":BASE, "explore":SEARCH, "long":SEARCH+["--search-steps","8192"],
       "focus":SEARCH+["--focus"], "refine":SEARCH+["--focus"]}
META = ["span","blocked","loops","words","slots","fill","steps","instructions","bytes_written"]
METHODS = {"scalar","transform","read-only","inputs","fields","descriptors",
           "restricted-inputs","restricted-descriptors"}


def load(split):
    if split=="dev":
        manifests()
        items = list(map(json.loads,(HERE/"dev.jsonl").read_text().splitlines()))
        with (HERE/"contracts-results.csv").open() as f:
            prior = {(r["project"],r["symbol"]):r["status"] for r in csv.DictReader(f)}
        return items,prior,DEV
    return sample(),{},STAGES


def inspect_winner(item, folder, scores):
    from artifacts import inspect
    key = item["project"]+"/"+item["symbol"]
    inspect(item,[(folder,scores,Counter())])
    stem = folder/("Case"+item["sha256"][:16])
    info = json.loads(stem.with_suffix(".json").read_text())
    src = stem.with_suffix(".lean").read_text()
    kind = scores[key][1]
    require(info["certificate"]=="total "+kind+" + whole state","wrong certificate "+key)
    require(not info.get("layout"),"external layout "+key)
    require("ELF SHA-256 "+item["sha256"] in src,"missing digest "+key)
    flow = info.get("flow",{})
    cuts = flow.get("blocked",{})
    require(("Flow.blocked " in src)==bool(cuts)==kind.startswith("restricted-"),"wrong restriction "+key)
    require(all("Flow.blocked "+pc+")" in src for pc in cuts),"missing refusal "+key)
    witness = info.get("witness",{})
    if witness:
        require(all("theorem "+t+" " in src for t in
                    ("witness_ok","domain_inhabited","transform_correct","transform_frame")),
                "missing proof "+key)
        require(all(witness["args"]) and len(witness["args"])==8,"invalid ABI probe "+key)
        require(bool(witness["fields"])==kind.endswith("descriptors"),"wrong fields "+key)
    require(("refused" in info)==bool(witness),"missing search witness "+key)
    span = info["selection"]
    return [int(span["end"],16)-int(span["start"],16),len(cuts),len(flow.get("ranks",{})),
            len(witness.get("fields",info.get("public_words",[]))),len(info.get("pointer_slots",{})),
            *[witness.get(k,"") for k in ("fill","steps","instructions","stores")]]


def collect(split,items,prior,stages,path,tag):
    folders = {s:OUT/(split+"-"+tag+s) for s in stages}
    scores = {s:json.loads((folder/"scores.json").read_text()) for s,folder in folders.items()}
    keys = {x["project"]+"/"+x["symbol"] for x in items}
    require(all(set(run)<=keys for run in scores.values()),"foreign score keys")
    rows = []
    for item in items:
        p,s = item["project"],item["symbol"]
        key = p+"/"+s
        attempts = {stage:run[key] for stage,run in scores.items() if key in run}
        wins = [name for name,r in attempts.items() if r[0]=="total"]
        require(len(wins)<=1,"ambiguous winner "+key)
        winner = wins[0] if wins else ""
        meta = inspect_winner(item,folders[winner],scores[winner]) if winner else [""]*len(META)
        old = prior.get((p,s),attempts.get("standard",[""])[0])
        rows.append([p,s,old,*[attempts.get(k,[""])[0] for k in stages],winner,
                     attempts[winner][1] if winner else "",*meta])
    with path.open("w",newline="") as out:
        csv.writer(out,lineterminator="\n").writerows(
            [["project","symbol","prior",*stages,"winner","method",*META],*rows])


def validate(split,items,prior,stages,path):
    with path.open() as f:
        reader = csv.DictReader(f)
        require(reader.fieldnames==["project","symbol","prior",*stages,"winner","method",*META],"wrong header")
        rows = list(reader)
    require(len(rows)==len(items),"incomplete ledger")
    for item,r in zip(items,rows):
        key = item["project"],item["symbol"]
        require((r["project"],r["symbol"])==key and None not in r and None not in r.values(),"bad row")
        require(r["prior"] in STATUS and all(r[k] in (*STATUS,"") for k in stages),"unknown outcome")
        if split=="dev":
            require(prior[key]==r["prior"],"prior status mismatch")
            require(bool(r["replay"])==(r["prior"]=="total") and
                    bool(r["explore"])==(r["prior"]!="total"),"wrong development assignment")
            require(not r["retry"] or r["replay"] in ("error","timeout"),"invalid replay retry")
            other = [k for k in ("focus","long","refine") if r[k]]
            require(not other or (len(other)==1 and r["explore"] in ("error","timeout","rejected")),
                    "invalid extra attempt")
        else:
            require(r["prior"]==r["standard"] and bool(r["search"])==(r["standard"]!="total"),
                    "wrong external assignment")
        wins = [k for k in stages if r[k]=="total"]
        require(wins==([r["winner"]] if r["winner"] else []),"winner mismatch")
        if not wins:
            require(not r["method"] and not any(r[k] for k in META),"unverified summary")
            continue
        require(r["method"] in METHODS,"unknown method")
        span,cuts,loops,words,slots = [int(r[k]) for k in META[:5]]
        require(span>=item["bytes"] and span%4==0 and min(cuts,loops,words,slots)>=0,"bad counts")
        require((cuts>0)==r["method"].startswith("restricted-"),"missing restriction")
        require((words>0)==r["method"].endswith(("descriptors","fields")),"missing fields")
        if r["winner"] in ("replay","retry","standard"):
            require(not cuts and not slots and not any(r[k] for k in META[5:]),"unexpected probe data")
        else:
            fill,steps,insns,writes = [int(r[k]) for k in META[5:]]
            limit = 8192 if r["winner"] in ("long","search") else 512
            require(fill in (0,16) and 0<insns<=steps<=limit and insns<=span//4 and 0<=writes<=4*steps,
                    "bad probe metadata")
    return rows


def replay(split,rows,items,stages,jobs):
    """Replay the scheduled methods, stopping after the first verified win."""
    sp.run(["lake","build","RV2Lean.Explore"],cwd=ROOT,check=True)
    won = set()
    for name,flags in stages.items():
        folder = OUT/(split+"-repeat-"+name)
        folder.mkdir(exist_ok=True)
        results = {}
        with ThreadPoolExecutor(jobs) as pool:
            tasks = [pool.submit(run_one,ROOT,folder,item,flags)
                     for item,row in zip(items,rows) if row[name] and row["project"]+"/"+row["symbol"] not in won]
            for task in as_completed(tasks):
                key,outcome = task.result()
                results[key] = outcome
                if outcome[0]=="total":
                    won.add(key)
                print(name,key,*outcome,flush=True)
        (folder/"scores.json").write_text(json.dumps(results,sort_keys=True)+"\n")


def summary(rows):
    print("Project | N | Prior | Without blocked paths | Restricted | Combined")
    for name in sorted({r["project"] for r in rows})+[None]:
        part = [r for r in rows if not name or r["project"]==name]
        wins = [r for r in part if r["winner"]]
        restricted = sum(int(r["blocked"])>0 for r in wins)
        print(name or "All",len(part),sum(r["prior"]=="total" for r in part),
              len(wins)-restricted,restricted,len(wins),sep=" | ")
    print("Methods",dict(Counter(r["method"] or "none" for r in rows)))
    print("Gains",dict(Counter(r["winner"] for r in rows if r["winner"] and r["prior"]!="total")))
    print("Unrecovered prior totals",sum(r["prior"]=="total" and not r["winner"] for r in rows))


if __name__=="__main__":
    p = argparse.ArgumentParser()
    p.add_argument("split",choices=["dev","fresh"])
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--record",action="store_true",help="audit original local files and write the ledger")
    mode.add_argument("--repeat",action="store_true",help="rerun ledger and audit to a separate CSV")
    p.add_argument("--jobs",type=int,default=3)
    args = p.parse_args()
    split = args.split
    items,prior,stages = load(split)
    path = HERE/(split+"-domains.csv")
    if args.record:
        collect(split,items,prior,stages,path,"")
    else:
        require(sha256(path.read_bytes()).hexdigest()==LOCKED[split],"ledger differs from published results")
    rows = validate(split,items,prior,stages,path)
    if args.repeat:
        replay(split,rows,items,stages,args.jobs)
        path = OUT/(split+"-repeat.csv")
        collect(split,items,prior,stages,path,"repeat-")
        rows = validate(split,items,prior,stages,path)
    summary(rows)
