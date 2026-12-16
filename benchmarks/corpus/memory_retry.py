"""Replay and audit targeted stack and descriptor experiments on development cases."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
from hashlib import sha256
import json
import re

import adaptive as a
from budget import attempt, options, score
from diagnose import misses, HEADER

COLUMNS = ["project","symbol","tier","status","method","exit","wall_ms","cpu_ms","rss_kib",
           "reason","steps","fields","blocked","proof_sha256"]


def selected():
    with (a.HERE/"diagnosis.csv").open() as f:
        data = csv.DictReader(f)
        a.require(data.fieldnames==HEADER,"diagnosis format")
        for (x,reason),row in zip(misses(),data,strict=True):
            a.require(all(row[k]==x[k] for k in ("project","symbol")) and row["baseline"]==reason,
                      "incorrect baseline")
            if reason=="no returning sparse probe":
                counts = json.loads(row["stops"])
                if counts.get("field cap"):
                    yield x,"fields"
                elif set(counts)=={"stack bounds"}:
                    yield x,"stack"


def check_proof(x,mode,r):
    path = a.stem(x,mode)
    fields = dict(project=x["project"],symbol=x["symbol"],tier=mode,**r)
    if score(r):
        _,_,blocked,steps,n,_ = a.audit(path.parent,x,r["method"])
        code = path.with_suffix(".lean").read_bytes()
        a.require(not re.search(rb"#eval|\b(sorry|admit|axiom|native_decide)\b",code),"unchecked proof")
        if mode=="stack":
            a.require(b"| 2 => 1048320" in code,"missing stack space")
        fields.update(blocked=blocked,steps=steps,fields=n,proof_sha256=sha256(code).hexdigest())
    return fields


def run(pair):
    x,mode = pair
    path = a.stem(x,mode)
    path.parent.mkdir(parents=True,exist_ok=True)
    elf = a.OUT/x["project"]/"images"/(x["symbol"]+".elf")
    a.require(sha256(elf.read_bytes()).hexdigest()==x["sha256"],"ELF drift")
    selection = ["--address",str(x["address"]),"--size",str(x["bytes"])]
    result = attempt(elf,path.with_suffix(".lean"),selection,*options(mode,[]))
    return check_proof(x,mode,result)


def write(rows):
    with (a.OUT/"memory.csv").open("w") as f:
        writer = csv.DictWriter(f,COLUMNS,extrasaction="ignore",lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def check(path):
    counts = Counter()
    with path.open() as f:
        data = csv.DictReader(f)
        a.require(data.fieldnames==COLUMNS,"bad columns")
        for (x,mode),r in zip(selected(),data,strict=True):
            a.require(r["tier"]==mode and all(x[k]==r[k] for k in ("project","symbol")),"case mismatch")
            a.require(int(r["wall_ms"])>0 and int(r["cpu_ms"])>=0 and int(r["rss_kib"])>0,"bad stats")
            a.require((int(r["exit"])==0)==bool(score(r)),"exit mismatch")
            if score(r):
                a.require(not r["reason"] and re.fullmatch("[a-f0-9]{64}",r["proof_sha256"]),"bad digest")
                a.require(0<int(r["steps"])<=65536 and 0<=int(r["fields"])<=(128 if mode=="fields" else 24),
                          "invalid witness")
                expected = ("restricted-" if int(r["blocked"]) else "")+("descriptors" if int(r["fields"]) else "inputs")
                a.require(r["method"]==expected,"wrong class")
            else:
                a.require(r["status"] in ("timeout","rejected","error") and r["reason"] and not r["method"]
                          and not any(r[k] for k in COLUMNS[-4:]),"invalid failure")
            counts[mode,r["status"]]+=1
    print(counts)


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--jobs",type=int,default=3)
    args = parser.parse_args()
    if args.check:
        check(a.HERE/"memory.csv")
    else:
        with ThreadPoolExecutor(args.jobs) as pool:
            write(pool.map(run,selected()))
        check(a.OUT/"memory.csv")
