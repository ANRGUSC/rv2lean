#!/usr/bin/env python3
"""Compare workload-guided certificates with the adaptive ones on unseen inputs.

Training states come from one seed and choose the selection, descriptors and
loop measures. Every reported rate uses a different seed. The adaptive module
is never modified. `either` counts states admitted by at least one of the two
theorems, which remain separate Lean certificates. Only states decided for both
within the evaluation limit are scored.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import json
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT/"tools"))
import admission
import workload

COLUMNS = ("project","symbol","prior","certificate","status","seed","evaluated","undecided","prior_admitted","new_admitted","either",
           "paths","prior_paths","new_paths","either_paths","prior_path_rate","either_path_rate","controls","controls_admitted",
           "selected_paths","instructions","blocked","build_s","certificate_sha256","reason")


def case(row, a):
    name = "C"+row["sha256"][:12]
    elf = HERE/"build"/row["project"]/"images"/(row["symbol"]+".elf")
    prior, module, report = a.folder/(name+".lean"), a.output_folder/(name+".lean"), a.output_folder/(name+".json")
    raw = elf.read_bytes()
    entry = int.from_bytes(raw[24:28],"little")
    program = admission.Program(raw)
    out = dict.fromkeys(COLUMNS,"")
    out.update(project=row["project"],symbol=row["symbol"],prior="none")
    if prior.exists():
        out["prior"] = json.loads((a.folder/(name+".json")).read_text())["certificate"].split(" + ")[0].removeprefix("total ")
    if not report.exists():
        good,_,_ = admission.collect(program,entry,seed=a.train,samples=a.samples,controls=0)
        start = time.monotonic()
        try:
            result = workload.build(raw,name,entry,good,module,seconds=a.seconds)
        except (ValueError,subprocess.SubprocessError) as error:
            result = dict(error=str(error)[-300:])
        result["build_s"] = round(time.monotonic()-start,1)
        report.write_text(json.dumps(result,indent=1)+"\n")
    result = json.loads(report.read_text())
    out["build_s"] = result["build_s"]
    if "error" in result:
        out.update(status="no new certificate",reason=result["error"].replace("\n"," ")[-160:])
    else:
        out.update(status="checked",certificate=result["certificate"].split(" + ")[0].removeprefix("total "),
                   selected_paths=result["paths"],instructions=result["instructions"],blocked=len(result["blocked"]),
                   certificate_sha256=admission.hashlib.sha256(module.read_bytes()).hexdigest())
    rows = []
    for seed in a.seed:
        good,bad,_ = admission.collect(program,entry,seed=seed,samples=a.samples)
        states = good+bad
        def decide(path):
            # A missing certificate admits nothing. A slow one is undecided.
            if not path.exists(): return [(False,False)]*len(states)
            return admission.evaluate(path,program.base,states,seconds=a.seconds) if states else []
        old, new = decide(prior), decide(module)
        both = min(len(old),len(new))
        n = min(both,len(good))
        undecided, good, bad = len(good)-n, good[:n], bad if both == len(states) else []
        groups = {}
        for s,x,y in zip(good,old,new):
            g = groups.setdefault(frozenset(s["edges"]),[0,0,0,0])
            for i,v in enumerate((1,x[0],y[0],x[0] or y[0])): g[i] += v
        total = lambda j: sum(g[j] for g in groups.values())
        rows.append({**out,"seed":seed,"evaluated":n,"undecided":undecided,"prior_admitted":total(1),"new_admitted":total(2),"either":total(3),
            "paths":len(groups),"prior_paths":sum(g[1]>0 for g in groups.values()),
            "new_paths":sum(g[2]>0 for g in groups.values()),"either_paths":sum(g[3]>0 for g in groups.values()),
            "prior_path_rate":round(sum(g[1]/g[0] for g in groups.values())/len(groups),4) if groups else "",
            "either_path_rate":round(sum(g[3]/g[0] for g in groups.values())/len(groups),4) if groups else "",
            "controls":len(bad),"controls_admitted":sum(any(x) or any(y) for x,y in zip(old[n:],new[n:])) if bad else 0})
    print(row["project"],row["symbol"],out["status"],*(f"{r['prior_admitted']}->{r['either']}/{r['evaluated']}" for r in rows),flush=True)
    return rows


def attempt(row, a):
    """Keep one failed evaluation from discarding the other functions."""
    try:
        return case(row,a)
    except ValueError as error:
        print(row["project"],row["symbol"],"error",str(error)[:160],flush=True)
        return [{**dict.fromkeys(COLUMNS,""),"project":row["project"],"symbol":row["symbol"],"status":"error",
                 "seed":seed,"evaluated":0,"undecided":0,"controls":0,"controls_admitted":0,
                 "reason":str(error).replace("\n"," ")[:160]} for seed in a.seed]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--audit",type=Path,required=True,help="coverage table naming the incomplete certificates")
    p.add_argument("--folder",type=Path,required=True,help="adaptive certificates")
    p.add_argument("--output-folder",type=Path,required=True)
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--manifest",default="blind")
    p.add_argument("--train",type=int,default=101)
    p.add_argument("--seed",type=int,action="append")
    p.add_argument("--samples",type=int,default=200)
    p.add_argument("--seconds",type=int,default=90)
    p.add_argument("--jobs",type=int,default=2)
    a = p.parse_args()
    a.seed = a.seed or [0,1]
    if a.train in a.seed: p.error("training and evaluation seeds must differ")
    a.folder, a.output_folder = a.folder.resolve(), a.output_folder.resolve()
    a.output_folder.mkdir(parents=True,exist_ok=True)
    subprocess.run(["lake","build","RV2Lean.Admission","RV2Lean.Counted"],cwd=ROOT,check=True,stdout=subprocess.DEVNULL)
    with a.audit.open() as f:
        want = {(r["project"],r["symbol"]) for r in csv.DictReader(f)
                if r["status"] != "measured" or r["admitted"] != r["evaluated"]}
    rows = [json.loads(x) for x in (HERE/(a.manifest+".jsonl")).read_text().splitlines()]
    rows = [r for r in rows if (r["project"],r["symbol"]) in want]
    with ThreadPoolExecutor(a.jobs) as pool:
        done = [r for rs in pool.map(lambda r: attempt(r,a),rows) for r in rs]
    with a.output.open("w",newline="") as f:
        w = csv.DictWriter(f,COLUMNS,lineterminator="\n")
        w.writeheader()
        w.writerows(done)


if __name__ == "__main__":
    main()
