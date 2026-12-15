"""Development-only, per-attempt measurements. Requires the locked development ELFs."""
import argparse
import csv
import math
import re
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import json
import sys
import time

from check import HERE, manifests, require
from domains import ROOT, OUT, inspect_winner
from recovery import audit
sys.path.insert(0,str(ROOT/"tools"))
from budget import attempt, TIERS, schedule, score, options

BASE = OUT/"adaptive"


def stem(item, tier):
    return BASE/tier/("Case"+item["sha256"][:16])


def run(item,tier):
    p,s = item["project"],item["symbol"]
    elf = OUT/p/"images"/(s+".elf")
    require(sha256(elf.read_bytes()).hexdigest()==item["sha256"],"ELF drift")
    path = stem(item,tier)
    selection = ["--address",str(item["address"]),"--size",str(item["bytes"])]
    previous = history(item,tier) if tier=="expanded" else []
    result = attempt(elf,path.with_suffix(".lean"),selection,*options(tier,previous))
    if result["status"]=="total":
        method = result["method"]
        if "--sparse" in TIERS[tier][0]:
            audit(path.parent,item,method)
        else:
            inspect_winner(item,path.parent,{p+"/"+s:["total",method]})
    row = dict(project=p,symbol=s,tier=tier,**result)
    path.with_suffix(".stats").write_text(json.dumps(row)+"\n")
    return row


def items():
    manifests()
    return list(map(json.loads,(HERE/"dev.jsonl").read_text().splitlines()))


def stage(tier, selected, jobs):
    (BASE/tier).mkdir(parents=True,exist_ok=True)
    begin = time.monotonic()
    counts = Counter()
    print(tier,len(selected),flush=True)
    with ThreadPoolExecutor(jobs) as pool:
        tasks = [pool.submit(run,x,tier) for x in selected]
        for i,task in enumerate(as_completed(tasks)):
            row = task.result()
            counts[row["method"] or row["status"]] += 1
            if (i+1)%20==0:
                print(tier,i+1,round(time.monotonic()-begin,1),dict(counts),flush=True)
    elapsed = time.monotonic()-begin
    (BASE/(tier+".json")).write_text(json.dumps(dict(jobs=jobs,elapsed=elapsed,n=len(selected)))+"\n")
    print(tier,elapsed,counts,flush=True)


def history(x, stop=None):
    rows = []
    while (tier:=schedule(rows)):
        if stop and list(TIERS).index(tier)>=list(TIERS).index(stop):
            break
        rows.append(json.loads(stem(x,tier).with_suffix(".stats").read_text()))
    return rows


def run_stage(tier,jobs):
    selection = [x for x in items() if schedule(history(x,tier))==tier]
    stage(tier,selection,jobs)


PROBE = ["visited","bytes_written","searched_inputs","bit_probes"]
FIELDS = ["project","symbol","tier","status","method","exit","wall_ms","cpu_ms","rss_kib",
          "instructions","blocked","steps",*PROBE,"widen","reason","proof_sha256"]


def record():
    from recovery import diagnostic
    with (BASE/"attempts.csv").open("w",newline="") as f:
        writer = csv.DictWriter(f,FIELDS,lineterminator="\n")
        writer.writeheader()
        for item in items():
            for row in history(item):
                path = stem(item,row["tier"])
                row.pop("timeout")
                row["widen"] = int(row.get("widen",False))
                if row["status"]=="total":
                    info = json.loads(path.with_suffix(".json").read_text())
                    require(info["sha256"]==item["sha256"] and
                            int(info["selection"]["entry"],16)==item["address"],"wrong certificate")
                    if "--sparse" in TIERS[row["tier"]][0]:
                        count,_,cuts,steps,*_ = audit(path.parent,item,row["method"])
                    else:
                        key = row["project"]+"/"+row["symbol"]
                        span,cuts,_,_,_,_,steps,*_ = inspect_winner(item,path.parent,{key:["total",row["method"]]})
                        count = span//4
                    proof = path.with_suffix(".lean").read_bytes()
                    require(b"#eval" not in proof and b"native_decide" not in proof and
                            not re.search(rb"\b(sorry|admit|axiom)\b",proof),"unchecked proof")
                    row.update(instructions=count,blocked=cuts,steps=steps,proof_sha256=sha256(proof).hexdigest())
                    if steps:
                        w = info["witness"]
                        row.update(visited=w["instructions"],bytes_written=w["stores"])
                    if row["tier"]=="refine":
                        row.update(searched_inputs=info["searched_inputs"],bit_probes=info.get("bit_probes",0))
                else:
                    row["reason"] = diagnostic(path,row["status"],row["reason"])
                    if row["status"]=="error" and row["reason"]=="checker or generator":
                        log = path.with_suffix(".log").read_text(errors="replace")
                        if "excessive memory consumption detected" in log:
                            row["reason"] = "Lean memory limit"
                        elif "returned non-zero exit status 137" in log:
                            row["reason"] = "checker exited 137"
                writer.writerow(row)
    summarize(BASE/"attempts.csv")


def read_ledger(path):
    from domains import METHODS
    groups = []
    with path.open() as f:
        data = csv.DictReader(f)
        require(data.fieldnames==FIELDS,"unexpected columns")
        for item in items():
            rows = []
            while (tier:=schedule(rows)):
                r = next(data,None)
                require(r and None not in r and None not in r.values() and r["tier"]==tier and
                        all(item[k]==r[k] for k in ("project","symbol")),"missing or misordered attempt")
                require(r["widen"] in ("0","1"),"invalid widening flag")
                r["widen"] = int(r["widen"])
                for key in ("wall_ms","cpu_ms","rss_kib","exit"):
                    r[key] = int(r[key])
                require(r["wall_ms"]>0 and r["cpu_ms"]>=0 and r["rss_kib"]>0,"missing resource data")
                require(r["status"] in ("total","rejected","timeout","error"),"bad status")
                require((r["exit"]==0)==(r["status"]=="total"),"unexpected exit code")
                if r["status"]=="timeout":
                    require(r["reason"]=="deadline" and r["wall_ms"]>=TIERS[tier][1]*1000,
                            "bad timeout")
                if r["status"]=="total":
                    require(r["method"] in METHODS and not r["reason"],"missing proof")
                    require(re.fullmatch("[0-9a-f]{64}",r["proof_sha256"]),"missing proof digest")
                    if tier=="expanded" and any(score(a) for a in rows):
                        require(score(r)==2,"expanded retry did not improve")
                    cuts = int(r["blocked"])
                    require(cuts>=0 and bool(cuts)==(score(r)==1) and int(r["instructions"])>0,
                            "inconsistent restriction")
                    if tier in ("sparse","expanded","refine"):
                        limit = 512 if tier=="sparse" else 4096
                        require(int(r["instructions"])<=limit,"bad selection size")
                    if tier!="standard":
                        limit = 512 if tier=="focus" else 8192 if tier in ("explore","sparse") else 65536
                        require(0<int(r["steps"])<=limit,"bad probe length")
                        require(0<int(r["visited"])<=min(int(r["instructions"]),int(r["steps"])) and
                                0<=int(r["bytes_written"])<=4*int(r["steps"]),"bad probe footprint")
                    else:
                        require(not any(r[k] for k in ("steps","visited","bytes_written")),"unexpected probe")
                    if tier=="refine":
                        require(0<int(r["searched_inputs"])<=96 and 0<=int(r["bit_probes"])<=64,
                                "bad refinement counts")
                    else:
                        require(not r["searched_inputs"] and not r["bit_probes"],"unexpected refinement")
                    require(not r["widen"] or tier in ("sparse","expanded","refine"),"wrong scope")
                else:
                    require(r["reason"] and not any(r[k] for k in ("method","blocked","steps",*PROBE,"instructions","widen","proof_sha256")),
                            "failed attempt has proof metadata")
                rows.append(r)
            groups.append(rows)
        require(next(data,None) is None,"extra attempts")
    return groups


def previous():
    """Reconstruct the best automatic result per function before this replay."""
    prior = {}
    for name in ("dev-domains.csv","dispatch.csv","recovery.csv"):
        with (HERE/name).open() as f:
            for r in csv.DictReader(f):
                key = r["project"],r["symbol"]
                accepted = r["method"] and r.get("status","total")=="total"
                value = (1 if int(r["blocked"]) else 2) if accepted else 0
                prior[key] = max(value,prior.get(key,0))
    return prior


def distribution(series):
    ordered = sorted(series)
    return [ordered[math.ceil(q*len(ordered))-1] for q in (0.5,0.95)] + [ordered[-1]]


def deadline_curve(groups):
    """Truncate recorded traces. Never credit an unfinished attempt."""
    for seconds in (5,10,30,60,120,300,600):
        counts = Counter()
        work = 0
        for rows in groups:
            elapsed = best = 0
            for r in rows:
                elapsed += r["wall_ms"]
                if elapsed>seconds*1000:
                    break
                best = max(best,score(r))
            work += min(elapsed,seconds*1000)
            counts[best] += 1
        yield seconds,counts[2],counts[1],counts[1]+counts[2],work/1000


def paired(groups):
    prior = previous()
    print("function metric p50 p95 max")
    for metric in ("wall_ms","cpu_ms","rss_kib"):
        aggregate = max if metric=="rss_kib" else sum
        print(metric,*distribution(aggregate(r[metric] for r in g) for g in groups))
    print("truncated prefix: seconds no_cuts restricted any summed_wall_s")
    for entry in deadline_curve(groups):
        print(*entry)
    print("prior to current (0=none, 1=restricted, 2=no explicit refusals)")
    changes = Counter()
    for rows in groups:
        key = rows[0]["project"],rows[0]["symbol"]
        changes[prior[key],max(map(score,rows))] += 1
    for old in range(3):
        print(old,*[changes[old,new] for new in range(3)])
    print("attempts",dict(Counter(r["status"] for g in groups for r in g)))
    print("unsolved by final reason",dict(Counter(g[-1]["reason"] for g in groups if not max(map(score,g)))))


def summarize(path):
    groups = read_ledger(path)
    paired(groups)
    print("stage attempts no_cuts restricted any cpu_s wall_sum_s p50_ms p95_ms p50_KiB p95_KiB peak_KiB")
    for name in TIERS:
        batch = [r for rows in groups for r in rows if r["tier"]==name]
        completed = list(TIERS)[:list(TIERS).index(name)+1]
        counts = Counter(max(score(r) for r in rows if r["tier"] in completed) for rows in groups)
        times = [r["wall_ms"] for r in batch]
        memory = [r["rss_kib"] for r in batch]
        if not times:
            continue
        print(name,len(batch),counts[2],counts[1],counts[1]+counts[2],
              sum(r["cpu_ms"] for r in batch)/1000,sum(times)/1000,
              *distribution(times)[:2],*distribution(memory))
    print("project n no_cuts restricted any summed_wall_s peak_KiB")
    for project in sorted({g[0]["project"] for g in groups})+["ALL"]:
        rows = [g for g in groups if project=="ALL" or g[0]["project"]==project]
        counts = Counter(max(map(score,g)) for g in rows)
        print(project,len(rows),counts[2],counts[1],counts[1]+counts[2],
              sum(r["wall_ms"] for g in rows for r in g)/1000,max(r["rss_kib"] for g in rows for r in g))


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--stage",choices=TIERS)
    mode.add_argument("--check",action="store_true",help="validate the published ledger")
    mode.add_argument("--record",action="store_true",help="audit local certificates and assemble CSV")
    parser.add_argument("--jobs",type=int,default=7)
    args = parser.parse_args()
    if args.check:
        summarize(HERE/"adaptive.csv")
    elif args.record:
        record()
    else:
        for name in TIERS:
            if not args.stage or args.stage==name:
                run_stage(name,min(args.jobs,5) if name in ("expanded","refine") else args.jobs)
        if not args.stage:
            record()
