"""Targeted replay on the 217 development cases with no prior total."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import argparse
import csv
import io
import json
import re

from elftools.elf.elffile import ELFFile
from check import HERE, manifests, require
from run import OUT, run_one
from evaluate import ROOT

FLAGS = ["--auto","--sparse","--require-summary","--search-steps","8192"]
HEADER = ["project","symbol","status","method","instructions","span","blocked","steps","fields","stores","diagnostic"]


def cases():
    manifests()
    with (HERE/"dev-domains.csv").open() as f:
        solved = {(r["project"],r["symbol"]) for r in csv.DictReader(f) if r["method"]}
    with (HERE/"dispatch.csv").open() as f:
        solved.update((r["project"],r["symbol"]) for r in csv.DictReader(f) if r["status"]=="total")
    items = [x for x in map(json.loads,(HERE/"dev.jsonl").read_text().splitlines())
             if (x["project"],x["symbol"]) not in solved]
    require(len(items)==217,"development baseline changed")
    return items


def audit(folder,x,kind):
    stem = folder/("Case"+x["sha256"][:16])
    code = stem.with_suffix(".lean").read_text()
    report = json.loads(stem.with_suffix(".json").read_text())
    require("ELF SHA-256 "+x["sha256"] in code and all("theorem "+n+" " in code for n in
            ("checked","correspondence","transform_correct","transform_frame","domain_inhabited","transform_loaded")),
            "missing theorem or digest")
    m = re.search(r"def image : Sparse.Code where\s+entry := (0x\w+)\s+locations := \[(.*?)\]\s+text := \[(.*?)\]",code,re.S)
    require(m is not None and int(m[1],0)==x["address"],"wrong entry")
    pcs = [int(t,0) for t in m[2].split(",")]
    raw = bytes(int(t,16) for t in re.findall(r"0x([a-f0-9]+)",m[3]))
    require(pcs==sorted(set(pcs)) and x["address"] in pcs and len(raw)==len(pcs)*4
            and list(map(hex,pcs))==report["sparse_selection"]["addresses"],"invalid address map")
    path = OUT/x["project"]/"images"/(x["symbol"]+".elf")
    elf = ELFFile(io.BytesIO(path.read_bytes()))
    seg, = [p for p in elf.iter_segments() if p["p_type"]=="PT_LOAD" and p["p_flags"]==5 and
            p["p_vaddr"]<=min(pcs) and max(pcs)+4<=p["p_vaddr"]+p["p_filesz"]]
    start, data = seg["p_vaddr"],seg.data()
    require(all(pc%4==0 and data[pc-start:pc-start+4]==raw[i*4:i*4+4]
                for i,pc in enumerate(pcs)),"selected bytes disagree with ELF")
    cuts = report["flow"]["blocked"]
    require(bool(cuts)==kind.startswith("restricted-")==("Flow.blocked " in code),"restriction mismatch")
    w = report["witness"]
    return [len(pcs),max(pcs)-min(pcs)+4,len(cuts),w["steps"],len(w["fields"]),w["stores"]]


def diagnostic(stem,status,detail):
    if status=="total":
        return ""
    if status=="rejected":
        return detail
    if status=="error":
        log = stem.with_suffix(".log").read_text()
        if "Tactic `decide` failed to reduce" in log and "@decide (accepts " in log:
            return "witness reduction failed"
    return detail


def measure(x):
    folder = OUT/"dev-sparse"
    folder.mkdir(exist_ok=True)
    key,(status,kind) = run_one(ROOT,folder,x,FLAGS)
    meta = audit(folder,x,kind) if status=="total" else [""]*6
    print(key,status,kind,*meta,flush=True)
    reason = diagnostic(folder/("Case"+x["sha256"][:16]),status,kind)
    return [x["project"],x["symbol"],status,kind if status=="total" else "",*meta,reason]


def diagnose(items):
    """Classify old discovery failures before changing the address budget."""
    from hashlib import sha256
    import sys
    sys.path.insert(0,str(ROOT/"tools"))
    from firmware import Symbols
    from discover import discover
    counts = Counter()
    for x in items:
        raw = (OUT/x["project"]/"images"/(x["symbol"]+".elf")).read_bytes()
        require(sha256(raw).hexdigest()==x["sha256"],"ELF drift")
        elf = ELFFile(io.BytesIO(raw))
        report = {}
        start = x["address"]
        discover(elf,start,x["bytes"],report,{},Symbols(elf))
        for label,reason in (("distance","callee outside span budget"),("indirect","unresolved JALR")):
            sites = [int(k,0) for k,v in report["refused"].items() if v==reason]
            counts[label] += bool(sites)
            counts[label+" in entry"] += any(start<=pc<start+x["bytes"] for pc in sites)
    print(len(items),"development misses",counts)


def check_ledger(items,path):
    with path.open() as f:
        reader = csv.DictReader(f)
        require(reader.fieldnames==HEADER,"unexpected columns")
        rows = list(reader)
    require(len(rows)==len(items),"missing or duplicate results")
    counts = Counter()
    for r,x in zip(rows,items):
        require(None not in r and r["project"]==x["project"] and r["symbol"]==x["symbol"],
                "wrong development function or order")
        status,method = r["status"],r["method"]
        if status=="total":
            require(r["diagnostic"]=="","unexpected failure reason")
            n,span,cuts,steps,fields,stores = (int(r[k]) for k in HEADER[4:-1])
            require(0<n<=512 and span>=4*n and span%4==0 and cuts>=0 and 0<steps<=8192
                    and 0<=fields<=24 and 0<=stores<=4*steps,"inconsistent metadata")
            require(method==("restricted-" if cuts else "")+("descriptors" if fields else "inputs"),
                    "incorrect certificate category")
            counts["over 2048 bytes"] += span>2048
        else:
            require(status in ("rejected","timeout","error") and r["diagnostic"] and
                    all(r[k]=="" for k in HEADER[3:-1]),
                    "invalid failure")
        counts[method or status] += 1
    print(counts)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs",type=int,default=4)
    parser.add_argument("--check",action="store_true",help="check the saved ledger without rebuilding")
    parser.add_argument("--diagnose",action="store_true",help="repeat distance analysis on original ELFs")
    args = parser.parse_args()
    items = cases()
    if args.check:
        return check_ledger(items,HERE/"recovery.csv")
    if args.diagnose:
        return diagnose(items)
    with ThreadPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(measure,items))
    with (OUT/"recovery.csv").open("w",newline="") as f:
        csv.writer(f,lineterminator="\n").writerows([HEADER,*rows])
    check_ledger(items,OUT/"recovery.csv")


if __name__=="__main__":
    main()
