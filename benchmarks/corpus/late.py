"""Replay the late stages on the unresolved rows of the archived adaptive run."""
import argparse
import csv
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import re
import adaptive as a
from budget import next_attempt, options, attempt, RESCUE, score

FIELDS = "project symbol tier status method exit wall_ms cpu_ms rss_kib reason proof_sha256".split()


def replay(pair):
    x,rows = pair
    results = []
    while (stage:=next_attempt(rows)):
        a.require(stage in RESCUE, "invalid late benchmark row")
        folder = a.BASE/stage
        folder.mkdir(parents=True,exist_ok=True)
        path = a.stem(x,stage)
        elf = a.OUT/x["project"]/"images"/(x["symbol"]+".elf")
        a.require(sha256(elf.read_bytes()).hexdigest()==x["sha256"],"ELF drift")
        select = ["--address",str(x["address"]),"--size",str(x["bytes"])]
        result = attempt(elf,path.with_suffix(".lean"),select,*options(stage,rows))
        row = dict(project=x["project"],symbol=x["symbol"],tier=stage,**result)
        if score(row):
            count,_,cuts,steps,*_ = a.audit(folder,x,row["method"])
            a.require(0<count<=4096 and 0<steps<=8192,"bad certificate size")
            proof = path.with_suffix(".lean").read_bytes()
            a.require(not re.search(rb"#eval|\b(sorry|admit|axiom|native_decide)\b",proof),"unchecked proof")
            row["proof_sha256"] = sha256(proof).hexdigest()
        rows.append(row)
        results.append(row)
        print(stage,row["symbol"],row["method"] or row["reason"],row["wall_ms"],flush=True)
    return results


def check(path):
    with path.open() as f:
        data = csv.DictReader(f)
        a.require(data.fieldnames==FIELDS, "invalid late benchmark row")
        counts = Counter()
        for group in a.read_ledger(a.HERE/"adaptive.csv"):
            while (stage:=next_attempt(group)):
                row = next(data)
                a.require(row["tier"]==stage and all(row[k]==group[0][k] for k in ("project","symbol")), "invalid late benchmark row")
                a.require(int(row["wall_ms"])>0 and int(row["rss_kib"])>0 and int(row["cpu_ms"])>=0, "invalid late benchmark row")
                a.require(row["status"] in ("total","rejected","error","timeout"), "invalid late benchmark row")
                a.require((int(row["exit"])==0)==bool(score(row)), "invalid late benchmark row")
                a.require(None not in row and None not in row.values(),"malformed attempt")
                if score(row):
                    a.require(not row["reason"],"unexpected success diagnostic")
                    a.require(re.fullmatch("[a-f0-9]{64}",row["proof_sha256"]), "invalid late benchmark row")
                    a.require(row["method"].removeprefix("restricted-") in ("inputs","descriptors"), "invalid late benchmark row")
                else:
                    a.require(row["reason"] and not row["proof_sha256"] and not row["method"], "invalid late benchmark row")
                group.append(row)
            counts[max(map(score,group))]+=1
        a.require(next(data,None) is None, "invalid late benchmark row")
        print(counts)


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs",type=int,default=4)
    parser.add_argument("--check",action="store_true")
    args = parser.parse_args()
    if args.check:
        check(a.HERE/"late.csv")
    else:
        from importlib.util import find_spec
        a.require(find_spec("z3") is not None,"late benchmark requires z3-solver")
        groups = a.read_ledger(a.HERE/"adaptive.csv")
        a.BASE.mkdir(parents=True,exist_ok=True)
        path = a.BASE/"late.csv"
        with ThreadPoolExecutor(args.jobs) as pool,path.open("w") as f:
            out = csv.DictWriter(f,FIELDS,extrasaction="ignore",lineterminator="\n")
            out.writeheader()
            for batch in pool.map(replay,zip(a.items(),groups,strict=True)):
                out.writerows(batch)
        check(path)
