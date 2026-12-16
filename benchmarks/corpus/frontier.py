"""Development-only retries after the stack and field experiment."""
import csv
import json
from hashlib import sha256
import argparse
import re
import adaptive as a
from diagnose import misses
from budget import adaptive_stage,attempt,TIERS,FRONTIER,score


def cases():
    with (a.HERE/"memory.csv").open() as f:
        wins = {(r["project"],r["symbol"]) for r in csv.DictReader(f) if r["status"]=="total"}
    with (a.HERE/"diagnosis.csv").open() as f:
        for (x,_),r in zip(misses(),csv.DictReader(f),strict=True):
            a.require((x["project"],x["symbol"])==(r["project"],r["symbol"]),"diagnosis order")
            if (x["project"],x["symbol"]) not in wins:
                yield x,r["diagnosis"]


def run(x,mode,seconds=120):
    path = a.stem(x,mode)
    path.parent.mkdir(parents=True,exist_ok=True)
    elf = a.OUT/x["project"]/"images"/(x["symbol"]+".elf")
    a.require(sha256(elf.read_bytes()).hexdigest()==x["sha256"],"ELF drift")
    flags = TIERS["refine"][0]+["--rescue",mode]
    if mode=="extended":
        flags = TIERS["refine"][0]+["--extended-check"]
        if key(x) in deep_cases():
            flags += ["--rescue","deep"]
        elif key(x) in field_timeout():
            flags += ["--rescue","fields"]
    select = ["--address",str(x["address"]),"--size",str(x["bytes"])]
    r = attempt(elf,path.with_suffix(".lean"),select,flags,seconds)
    if r["status"]=="total":
        n,_,cuts,steps,fields,_ = a.audit(path.parent,x,r["method"])
        r.update(instructions=n,blocked=cuts,steps=steps,fields=fields,
                 proof_sha256=sha256(path.with_suffix(".lean").read_bytes()).hexdigest())
    row = dict(project=x["project"],symbol=x["symbol"],tier=mode,**r)
    path.with_suffix(".stats").write_text(json.dumps(row)+"\n")
    print(mode,x["symbol"],r["method"] or r["reason"],r["wall_ms"],flush=True)
    return row


def conditional(x):
    import os
    import sys
    from tempfile import TemporaryDirectory
    from budget import ROOT,measure
    path = a.stem(x,"open")
    path.parent.mkdir(parents=True,exist_ok=True)
    elf = a.OUT/x["project"]/"images"/(x["symbol"]+".elf")
    a.require(sha256(elf.read_bytes()).hexdigest()==x["sha256"],"ELF drift")
    module,report = path.with_suffix(".lean"),path.with_suffix(".json")
    command = [sys.executable,ROOT/"tools/lift.py",elf,module,"--report",report,
               "--address",str(x["address"]),"--size",str(x["bytes"]),
               "--auto","--sparse","--expanded","--open-calls"]
    with TemporaryDirectory(dir=ROOT) as scratch:
        r = measure(command,path.with_suffix(".log"),60,env={**os.environ,"RV2LEAN_SCRATCH":scratch})
    r.update(status="timeout" if r["timeout"] else "failed",method="",reason="")
    if not r["exit"]:
        data = json.loads(report.read_text())
        code = module.read_text()
        a.require(data["certificate"]=="conditional callbacks + sparse state" and
                  data["flow"]["callbacks"] and "ELF SHA-256 "+x["sha256"] in code and
                  all("theorem "+t in code for t in ("checked","structured_sound","summary_correct","summary_frame")),
                  "incomplete conditional proof")
        r.update(status="conditional",instructions=len(data["sparse_selection"]["addresses"]),
                 callbacks=len(data["flow"]["callbacks"]),proof_sha256=sha256(module.read_bytes()).hexdigest())
    row = dict(project=x["project"],symbol=x["symbol"],tier="open",**r)
    path.with_suffix(".stats").write_text(json.dumps(row)+"\n")
    print(x["symbol"],r["status"],flush=True)
    return row


def key(x):
    return x["project"],x["symbol"]


def field_timeout():
    with (a.HERE/"memory.csv").open() as f:
        return {key(r) for r in csv.DictReader(f) if r["status"]=="timeout"}


def schedule():
    timed = field_timeout()
    for x,reason in cases():
        if key(x) in timed or reason=="checker timeout":
            tier = "extended"
        elif reason in ("unresolved JALR","non-ABI link"):
            tier = "callee"
        elif reason=="step cap":
            tier = "wide"
        else:
            tier = "deep"
        yield x,tier


def deep_cases():
    return {key(x) for x,tier in schedule() if tier=="deep"}


def followup(r):
    if r["tier"]=="deep":
        if r["status"]=="timeout":
            return "extended"
        if r["reason"]=="no accepting layout in budget screen":
            return "latch"
    if r["tier"]=="callee" and not score(r):
        return "open"
    return None


COLUMNS = "project symbol tier status method exit wall_ms cpu_ms rss_kib reason instructions blocked steps fields callbacks proof_sha256".split()
LEDGER = a.HERE/"frontier.csv"


def validate(rows):
    expected = list(schedule())
    a.require(len(expected)==len(set(key(x) for x,_ in expected))==72,"wrong development cohort")
    from history import read
    prior = a.read_ledger(a.HERE/"adaptive.csv")
    late = read("late")+read("memory")
    solved = set()
    for group in prior:
        k = key(group[0])
        attempts = group+[r for r in late if key(r)==k]
        if any(map(score,attempts)):
            a.require(adaptive_stage(attempts) is None,"unexpected retry on earlier success")
            solved.add(k)
    a.require(len(solved)==728 and solved.isdisjoint(key(x) for x,_ in expected),"prior wins")
    pending = iter(rows)
    totals = []
    for x,tier in expected:
        r = next(pending,None)
        a.require(r and key(r)==key(x) and r["tier"]==tier,"missing or misrouted attempt")
        retry = followup(r)
        if retry:
            r = next(pending,None)
            a.require(r and key(r)==key(x) and r["tier"]==retry,"missing followup")
        totals.append(r)
    a.require(next(pending,None) is None,"extra row")
    for r in rows:
        a.require(all(int(r[k])>0 for k in ("wall_ms","rss_kib")) and int(r["cpu_ms"])>=0,"resources")
        ok = r["status"] in ("conditional","total")
        a.require(r["status"] in ("total","conditional","timeout","failed","rejected","error"),"status")
        a.require(ok==(int(r["exit"])==0)==bool(r["proof_sha256"]),"invalid outcome")
        if not ok:
            a.require(not r["method"],"unverified method")
        if ok:
            a.require(re.fullmatch("[0-9a-f]{64}",r["proof_sha256"]) and int(r["instructions"])>0,"proof")
        if r["tier"]=="open":
            a.require(not r["method"] and (not ok or r["status"]=="conditional" and int(r["callbacks"])>0),"open")
        elif ok:
            a.require(r["status"]=="total" and int(r["steps"])>0 and int(r["fields"])>=0 and
                      r["method"].removeprefix("restricted-") in ("inputs","descriptors") and
                      (int(r["blocked"])>0)==r["method"].startswith("restricted-"),"scope")
    for tier in ("deep","latch","callee","wide","extended","open"):
        part = [r for r in rows if r["tier"]==tier]
        print(tier,len(part),"checked",sum(int(r["exit"])==0 for r in part),
              "wall sum ms",sum(int(r["wall_ms"]) for r in part),
              "CPU ms",sum(int(r["cpu_ms"]) for r in part),"peak KiB",max((int(r["rss_kib"]) for r in part),default=0))
    print("new",sum(score(r)==2 for r in totals),"without refusals",sum(score(r)==1 for r in totals),"restricted")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--check",action="store_true")
    action.add_argument("--run",action="store_true")
    action.add_argument("--collect",action="store_true",help="audit and collect saved attempts")
    args = parser.parse_args()
    if args.check:
        with LEDGER.open() as f:
            validate(list(csv.DictReader(f)))
        return
    rows = []
    for x,tier in schedule():
        elf = a.OUT/x["project"]/"images"/(x["symbol"]+".elf")
        a.require(sha256(elf.read_bytes()).hexdigest()==x["sha256"],"ELF drift")
        mode = tier
        while mode:
            if args.run:
                if mode=="open":
                    conditional(x)
                else:
                    run(x,mode,FRONTIER.get(mode,900))
            p = a.stem(x,mode)
            r = json.loads(p.with_suffix(".stats").read_text())
            if r["status"]=="error" and "exit status 137" in p.with_suffix(".log").read_text(errors="replace"):
                r["reason"] = "checker exited 137"
            if not r["exit"]:
                module = p.with_suffix(".lean").read_bytes()
                a.require(sha256(module).hexdigest()==r["proof_sha256"] and
                          not re.search(rb"\b(sorry|admit|axiom|native_decide)\b|#eval",module),"proof drift")
                if score(r):
                    n,_,cuts,steps,fields,_ = a.audit(p.parent,x,r["method"])
                    a.require([n,cuts,steps,fields]==[r[k] for k in ("instructions","blocked","steps","fields")],"metrics")
            rows.append({k:r.get(k,"") for k in COLUMNS})
            mode = followup(r)
    validate(rows)
    with LEDGER.open("w") as f:
        writer = csv.DictWriter(f,COLUMNS,lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__=="__main__":
    main()
