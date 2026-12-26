#!/usr/bin/env python3
"""Measure joined certificates against the adaptive certificates they contain.

Training states come from one seed and only choose what to try. Every reported
rate uses other seeds. Each state is decided for the adaptive certificate as
published, for its observable domain, and for the joined certificate, first with
the fixed descriptor lists of its arms and then on its whole domain.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT/"tools"))
import admission
import workload

COLUMNS = ("project","symbol","prior","joined","status","seed","evaluated","undecided","prior_admitted","prior_observable","published","admitted",
           "lost","paths","prior_paths","observable_paths","joined_paths","prior_path_rate","observable_path_rate","published_path_rate","joined_path_rate",
           "controls","controls_undecided","prior_controls_admitted","controls_admitted","arms","closed_arms","zero_measure","trained","build_s","elf_sha256","prior_sha256","joined_sha256","reason")


def short(certificate):
    return certificate.split(" + ")[0].removeprefix("total ")


def waiting(megabytes=3500):
    """Several jobs share this machine. Start a function only with memory to spare."""
    while True:
        text = Path("/proc/meminfo").read_text() if Path("/proc/meminfo").exists() else ""
        free = re.search(r"MemAvailable:\s+(\d+)",text)
        if not free or int(free[1]) > 1024*megabytes: return
        time.sleep(5)


def paths(row, a):
    """The ELF, the adaptive module, the joined module and its report."""
    name = "C"+row["sha256"][:12]
    return (HERE/"build"/row["project"]/"images"/(row["symbol"]+".elf"),a.folder/(name+".lean"),
            a.output_folder/(name+"Wide.lean"),a.output_folder/(name+".json"))


def make(row, a):
    """Build the joined certificate once. A failure is recorded in the report."""
    elf, prior, module, report = paths(row,a)
    if report.exists():
        return
    raw = elf.read_bytes()
    waiting()
    start = time.monotonic()
    given = (prior.stem,prior.read_text(),json.loads(prior.with_suffix(".json").read_text())["certificate"]) if prior.exists() else None
    try:
        code, result = workload.widen(raw,module.stem,int.from_bytes(raw[24:28],"little"),given,seed=a.train,
                                      seconds=a.seconds,total=a.total,arms=a.arms,olean=module.with_suffix(".olean"))
        module.write_text(code)
    except (ValueError,subprocess.SubprocessError) as error:
        result = dict(error=str(error)[-600:])
    result["build_s"] = round(time.monotonic()-start,1)
    report.write_text(json.dumps(result,indent=1)+"\n")


def case(row, a):
    elf, prior, module, report = paths(row,a)
    compiled = module.with_suffix(".olean")
    raw = elf.read_bytes()
    entry = int.from_bytes(raw[24:28],"little")
    program = admission.Program(raw)
    out = dict.fromkeys(COLUMNS,"")
    out.update(project=row["project"],symbol=row["symbol"],prior="none",elf_sha256=hashlib.sha256(raw).hexdigest())
    if prior.exists():
        out["prior"] = short(json.loads(prior.with_suffix(".json").read_text())["certificate"])
        out["prior_sha256"] = hashlib.sha256(prior.read_bytes()).hexdigest()
    make(row,a)
    result = json.loads(report.read_text())
    out["build_s"] = result["build_s"]
    if "error" in result:
        out.update(status="no joined certificate",reason=result["error"].replace("\n"," ")[-160:])
    else:
        kinds = [short(d["certificate"]) for d in result["arms"]]
        ranks = [d["ranks"] if "ranks" in d else json.loads(prior.with_suffix(".json").read_text()).get("flow",{}).get("ranks",{})
                 for d in result["arms"]]
        # A zero measure admits no repeat, which is a refusal in effect. A jump
        # to itself never returns, so it loses nothing.
        zero = [any(v == "v.get 0" and program.code.get(int(pc,0)) != 0x6f for pc,v in r.items())
                for r,k in zip(ranks,kinds) if not k.startswith("restricted")]
        out.update(status="checked",joined=short(result["certificate"]),arms=len(kinds),
                   closed_arms=sum(not k.startswith("restricted") for k in kinds),
                   zero_measure=int(bool(zero) and all(zero)),
                   trained=f"{result['training']['joined']}/{result['training']['states']}",
                   joined_sha256=hashlib.sha256(module.read_bytes()).hexdigest())
    samples = [admission.collect(program,entry,seed=seed,samples=a.samples) for seed in a.seed]
    if out["reason"] == "no sampled input returns" and not any(good for good,_,_ in samples):
        out["status"] = "no clean run"
    if prior.exists() and module.exists() and re.sub(r"^import .+\n","",prior.read_text(),flags=re.M) not in module.read_text():
        raise ValueError("the joined module does not contain the adaptive certificate")
    rows = []
    for seed,(good,bad,_) in zip(a.seed,samples):
        states = good+bad
        # The joined module contains the adaptive source unchanged as its first arm,
        # so one checked module answers for both. A missing certificate admits nothing.
        if states and module.exists():
            decided = admission.evaluate(module,program.base,states,seconds=a.audit_seconds,parts=True,olean=compiled)
            old = [d[:2] if prior.exists() else (False,False) for d in decided]
            new = [d[2:] for d in decided]
        elif states and prior.exists():
            old = admission.evaluate(prior,program.base,states,seconds=a.audit_seconds)
            new = [(entry,entry) for entry,_ in old]  # only the published certificate stands
        else:
            old = new = [(False,False)]*len(states)
        n = min(len(new),len(good))
        groups = {}
        for s,p,q in zip(good,old,new):
            g = groups.setdefault(frozenset(s["edges"]),[0]*5)
            for i,v in enumerate((1,p[0],p[1],q[0],q[1])): g[i] += v
        total = lambda j: sum(g[j] for g in groups.values())
        reached = lambda j: sum(g[j] > 0 for g in groups.values())
        rate = lambda j: round(sum(g[j]/g[0] for g in groups.values())/len(groups),4) if groups else ""
        negative = range(len(good),len(new))
        rows.append({**out,"seed":seed,"evaluated":n,"undecided":len(good)-n,"prior_admitted":total(1),"prior_observable":total(2),
            "published":total(3),"admitted":total(4),"lost":sum(any(p) and not q[1] for p,q in zip(old,new[:n])),"paths":len(groups),"prior_paths":reached(1),
            "observable_paths":reached(2),"joined_paths":reached(4),"prior_path_rate":rate(1),"observable_path_rate":rate(2),
            "published_path_rate":rate(3),"joined_path_rate":rate(4),"controls":len(negative),"controls_undecided":len(states)-max(len(good),len(new)),
            "prior_controls_admitted":sum(any(old[i]) for i in negative),"controls_admitted":sum(any(old[i]) or any(new[i]) for i in negative)})
    compiled.unlink(missing_ok=True)
    return rows


def attempt(job):
    """Keep one failed evaluation from discarding the other functions."""
    row, a = job
    saved = a.output_folder/("C"+row["sha256"][:12]+".rows.json")
    try:
        rows = json.loads(saved.read_text()) if saved.exists() else case(row,a)
        saved.write_text(json.dumps(rows)+"\n")
    except (ValueError,subprocess.SubprocessError) as error:
        rows = [{**dict.fromkeys(COLUMNS,""),"project":row["project"],"symbol":row["symbol"],"status":"error","seed":seed,
                 "evaluated":0,"undecided":0,"controls":0,"controls_admitted":0,"reason":str(error).replace("\n"," ")[:160]} for seed in a.seed]
    print(row["project"],row["symbol"],rows[0]["status"],rows[0]["prior"],"->",rows[0]["joined"],
          *(f"{r['prior_admitted']}/{r['prior_observable']}->{r['admitted']}/{r['evaluated']}" for r in rows),flush=True)
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--manifest",default="blind")
    p.add_argument("--folder",type=Path,required=True,help="adaptive certificates")
    p.add_argument("--output-folder",type=Path,required=True)
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--train",type=int,default=101)
    p.add_argument("--seed",type=int,action="append")
    p.add_argument("--samples",type=int,default=200)
    p.add_argument("--seconds",type=int,default=90,help="limit for each preview and each Lean check of one arm")
    p.add_argument("--total",type=int,default=300,help="stop starting new arms after this many seconds")
    p.add_argument("--audit-seconds",type=int,default=120)
    p.add_argument("--arms",type=int,default=4)
    p.add_argument("--jobs",type=int,default=2)
    p.add_argument("--first",type=int,help="only this many functions, in manifest order")
    p.add_argument("--project",action="append",help="limit to these projects")
    p.add_argument("--audit",type=Path,action="append",default=[],
                   help="coverage tables of the same certificates and seeds. Skip functions without clean runs, and "
                        "unrestricted ones that admit every input in all tables: inclusion is a theorem")
    a = p.parse_args()
    a.seed = a.seed or [0,1]
    if a.train in a.seed: p.error("training and scoring seeds must differ")
    a.folder, a.output_folder = a.folder.resolve(), a.output_folder.resolve()
    a.output_folder.mkdir(parents=True,exist_ok=True)
    subprocess.run(["lake","build","RV2Lean.Joined","RV2Lean.Counted"],cwd=ROOT,check=True,stdout=subprocess.DEVNULL)
    rows = [json.loads(x) for x in (HERE/(a.manifest+".jsonl")).read_text().splitlines()][:a.first]
    rows = [r for r in rows if not a.project or r["project"] in a.project]
    if a.audit:
        done = set()
        for i,path in enumerate(a.audit):
            with path.open() as f:
                full = {(r["project"],r["symbol"]) for r in csv.DictReader(f) if r["status"] == "no clean run" or
                        r["status"] == "measured" and r["admitted"] == r["evaluated"] and not r["certificate"].startswith("restricted")}
            done = done & full if i else full
        rows = [r for r in rows if (r["project"],r["symbol"]) not in done]
    print(len(rows),"functions",flush=True)
    with ProcessPoolExecutor(a.jobs) as pool:
        done = [r for rs in pool.map(attempt,[(r,a) for r in rows]) for r in rs]
    with a.output.open("w",newline="") as f:
        w = csv.DictWriter(f,COLUMNS,lineterminator="\n")
        w.writeheader()
        w.writerows(done)


if __name__ == "__main__":
    main()
