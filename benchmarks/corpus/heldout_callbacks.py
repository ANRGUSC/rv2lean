"""Fixed-budget conditional callback pass on automatic closed-proof misses."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import hashlib
import io
import json
import os
import re
import sys
import threading
import time

from elftools.elf.elffile import ELFFile
import psutil
import heldout
from paired import ROOT, monitor
from artifacts import inspect

sys.path.insert(0, str(ROOT / "tools"))
from budget import measure

def audit(x,stem,sparse):
    report = json.loads(stem.with_suffix(".json").read_text())
    code = stem.with_suffix(".lean").read_text()
    assert report["sha256"] == x["sha256"]
    assert report["certificate"] == "conditional callbacks + " + ("sparse state" if sparse else "whole state")
    assert report["flow"]["callbacks"]
    assert all("theorem "+n+" " in code for n in
               ("correspondence","structured_sound","summary_correct","summary_frame"))
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b|#eval",code)
    if sparse:
        m = re.search(r"def image : Sparse.Code where\s+entry := (0x\w+)\s+locations := \[(.*?)\]\s+text := \[(.*?)\]",code,re.S)
        assert m and int(m[1],0)==x["address"]
        pcs = [int(t,0) for t in m[2].split(",")]
        raw = bytes(int(t,16) for t in re.findall(r"0x([a-f0-9]+)",m[3]))
        assert pcs==sorted(set(pcs)) and x["address"] in pcs and len(raw)==4*len(pcs)
        assert list(map(hex,pcs))==report["sparse_selection"]["addresses"]
        elf = ELFFile(io.BytesIO(open(x["elf"],"rb").read()))
        seg, = [s for s in elf.iter_segments() if s["p_type"]=="PT_LOAD" and s["p_flags"]==5
                and s["p_vaddr"]<=min(pcs) and max(pcs)+4<=s["p_vaddr"]+s["p_filesz"]]
        assert all(pc%4==0 and seg.data()[pc-seg["p_vaddr"]:pc-seg["p_vaddr"]+4]==raw[4*i:4*i+4]
                   for i,pc in enumerate(pcs))
    else:
        key = x["project"]+"/"+x["symbol"]
        inspect(x,[(stem.parent,{key:["guarded","callbacks"]},Counter())])
    return len(report["flow"]["callbacks"]), len(report["flow"]["blocked"])

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--blind",action="store_true")
    p.add_argument("ledgers",nargs="+")
    p.add_argument("--jobs",type=int,default=2)
    p.add_argument("--seconds",type=int,default=15)
    a=p.parse_args()
    rows=heldout.blind_inputs() if a.blind else heldout.inputs()
    label="blind-callbacks" if a.blind else "heldout-callbacks"
    won=set()
    covered=set()
    for path in a.ledgers:
        with open(path) as f:
            for r in csv.DictReader(f):
                key=r["project"],r["symbol"]
                covered.add(key)
                if r["winner"]=="1":
                    won.add(key)
    assert covered=={(x["project"],x["symbol"]) for x in rows}
    rows=[x for x in rows if (x["project"],x["symbol"]) not in won]
    out=heldout.build.OUT/label
    out.mkdir(exist_ok=False)
    def run(x):
        results=[]
        for sparse in (False,True):
            folder=out/("sparse" if sparse else "contiguous")
            folder.mkdir(exist_ok=True)
            stem=folder/("Case"+x["sha256"][:16])
            peak=0
            def sample(pid):
                nonlocal peak
                try:
                    proc=psutil.Process(pid)
                    rss=sum(p.memory_info().rss for p in [proc,*proc.children(recursive=True)] if p.is_running())
                    peak=max(peak,rss//1024)
                except psutil.Error:
                    pass
            flags=["--auto","--open-calls"]+(["--sparse","--expanded"] if sparse else [])
            cmd=[sys.executable,ROOT/"tools/lift.py",x["elf"],stem.with_suffix(".lean"),
                 "--report",stem.with_suffix(".json"),"--address",str(x["address"]),
                 "--size",str(x["bytes"]),*flags]
            stats=measure(cmd,stem.with_suffix(".log"),a.seconds,sample=sample)
            status="timeout" if stats["timeout"] else "error"
            reason=""
            count=cuts=0
            proof=0
            digest=""
            if not stats["exit"] and not stats["timeout"]:
                try:
                    count,cuts=audit(x,stem,sparse)
                    data=stem.with_suffix(".lean").read_bytes()
                    proof=len(data)
                    digest=hashlib.sha256(data).hexdigest()
                    status="conditional"
                except Exception as ex:
                    status="audit-error"
                    reason=repr(ex)
            else:
                lines=stem.with_suffix(".log").read_text(errors="replace").strip().splitlines()
                reason=lines[-1][:160] if lines else ""
                if not stats["timeout"] and reason.startswith("rv2lean: ") and "Command '" not in reason:
                    status="rejected"
            results.append(dict(project=x["project"],symbol=x["symbol"],sparse=int(sparse),status=status,
                                **stats,tree_kib=peak,callbacks=count,cuts=cuts,proof_bytes=proof,
                                digest=digest,reason=reason))
            if status=="conditional":
                break
        print(x["project"],x["symbol"],results[-1]["status"],flush=True)
        return results
    stop=threading.Event()
    stats=dict(pool_peak_kib=0,pool_kib_s=0.)
    th=threading.Thread(target=monitor,args=(stop,stats),daemon=True)
    start=time.monotonic()
    th.start()
    try:
        with ThreadPoolExecutor(a.jobs) as pool:
            results=[r for group in pool.map(run,rows) for r in group]
    finally:
        stop.set()
        th.join()
    stats.update(elapsed=time.monotonic()-start,cases=len(rows),jobs=a.jobs,seconds_per_attempt=a.seconds)
    (heldout.build.HERE/(label+"-pool.json")).write_text(json.dumps(stats,indent=2)+"\n")
    with (heldout.build.HERE/(label+".csv")).open("w") as f:
        w=csv.DictWriter(f,results[0].keys(),lineterminator="\n")
        w.writeheader()
        w.writerows(results)

if __name__=="__main__":
    main()
