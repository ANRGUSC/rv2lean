"""Replay only development misses. Probe observations are not impossibility proofs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from collections import Counter
import csv
from hashlib import sha256
import io
import json
from elftools.elf.elffile import ELFFile
import adaptive as a
from budget import score
from firmware import Symbols
from discover import discover
from sparse import search_graph
from lift import decode_words
import probe


def misses():
    with (a.HERE/"late.csv").open() as f:
        wins = {(r["project"],r["symbol"]) for r in csv.DictReader(f) if score(r)}
    for x,rows in zip(a.items(),a.read_ledger(a.HERE/"adaptive.csv"),strict=True):
        if not any(map(score,rows)) and (x["project"],x["symbol"]) not in wins:
            yield x,rows[-1]["reason"]


def graph(x):
    raw = (a.OUT/x["project"]/"images"/(x["symbol"]+".elf")).read_bytes()
    a.require(sha256(raw).hexdigest()==x["sha256"],"ELF drift")
    elf = ELFFile(io.BytesIO(raw))
    report = dict(refine=True,expanded=True,focus=True,sparse=True)
    discover(elf,x["address"],x["bytes"],report,{},Symbols(elf),limit=2**32,sparse=True)
    seg, = [s for s in elf.iter_segments() if s["p_type"]=="PT_LOAD" and s["p_flags"]==5]
    targets = {int(k,0):tuple(int(v,0) for v in ([vs] if isinstance(vs,str) else vs))
               for k,vs in report["indirect"].items()}
    refused = {int(k,0):v for k,v in report["refused"].items()}
    selection = seg["p_vaddr"],x["address"],None,seg.data()
    return search_graph(selection,report,targets,refused,decode_words),report


HEADER = ["project","symbol","baseline","diagnosis","pc","instruction","returns","stops","checks"]


def instrument(root):
    """Build a separate diagnostic checker. Never emit a proof from this copy."""
    for name in ("RV2Lean","vendor","tools","bin"):
        shutil.copytree(a.ROOT/name,root/name)
    for name in ("lakefile.toml","lake-manifest.json","lean-toolchain","RV2Lean.lean"):
        shutil.copyfile(a.ROOT/name,root/name)

    def edit(file,old,new):
        path = root/file
        text = path.read_text()
        a.require(text.count(old)==1,"diagnostic hook changed: "+file)
        path.write_text(text.replace(old,new))

    edit("RV2Lean/Explore.lean","check _ := none",
         'check _ := dbgTrace s!"STOP blocked {pc}" (fun _ => none)')
    edit("RV2Lean/Contracts.lean","| _, _ => (both (fun v => cond (v.get a) (v.get b)) yes no).check s",
         '| _, _ => dbgTrace s!"UNKNOWN {a.val} {b.val}" (fun _ => (both (fun v => cond (v.get a) (v.get b)) yes no).check s)')
    known = "some (s.set d (cell s p), false)\n      else none\n    | _ => "
    edit("RV2Lean/Layout.lean",known+"none",known+'dbgTrace s!"STOP load {a.val}" (fun _ => none)')
    edit("tools/budget.py","    results = probe.stdout.splitlines()",
         '''    print("CUTS",json.dumps(report["flow"]["blocked"]))
    print(probe.stdout,probe.stderr)
    raise ValueError("diagnostic only")''')
    subprocess.run(["lake","build","RV2Lean.Indexed"],cwd=root,check=True)


def layout(root,x):
    elf = a.OUT/x["project"]/"images"/(x["symbol"]+".elf")
    cmd = [root/"bin/rv2lean",elf,root/("Diag"+x["sha256"][:12]+".lean"),
           "--address",str(x["address"]),"--size",str(x["bytes"]),"--auto","--require-summary",
           "--sparse","--expanded","--focus","--refine"]
    p = subprocess.run(cmd,cwd=root,capture_output=True,text=True,timeout=180)
    a.require("diagnostic only" in p.stderr,p.stderr[-500:])
    cuts = json.loads(re.search(r"^CUTS (.*)$",p.stdout,re.M)[1])
    reasons = []
    for part in p.stdout.split("false")[:-1]:
        stop = re.search(r"STOP (blocked|load) (\d+)",part)
        a.require(stop is not None,"unclassified rejection "+x["symbol"])
        if stop[1]=="load":
            reasons.append(("unknown load base",None))
        else:
            pc = int(stop[2])
            cause = cuts[hex(pc)]
            if cause=="outside sparse selection" and "UNKNOWN " in part:
                cause = "unknown branch reaches omitted edge"
            reasons.append((cause,pc))
    a.require(reasons and "true" not in p.stdout,"unexpected screen outcome")
    return reasons


def analyze(root,pair):
    x,baseline = pair
    g,r = graph(x)
    stops = Counter()
    plans = probe.proposals(g,r,65536,record=True,stops=stops)
    counts = Counter()
    for (why,_),n in stops.items():
        counts[why] += n
    checks = []
    if baseline=="deadline":
        why,pc = "checker timeout",None
    elif baseline=="no accepting layout in budget screen":
        a.require(plans,"missing return")
        checks = layout(root,x)
        why,pc = checks[0]
    else:
        a.require(not plans and stops,"probe drift")
        why = "field cap" if counts["field cap"] else counts.most_common(1)[0][0]
        pc = max((p for reason,p in stops if reason==why),key=lambda p:stops[why,p])
    ins = g.ops[g.index[pc]] if pc in g.index else None
    return [x["project"],x["symbol"],baseline,why,hex(pc) if pc else "",
            ins.pretty() if ins else "",len(plans),json.dumps(counts,sort_keys=True),
            json.dumps(Counter(k for k,_ in checks),sort_keys=True)]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs",type=int,default=3)
    args = parser.parse_args()
    pairs = list(misses())
    a.require(len(pairs)==84,"baseline changed")
    with tempfile.TemporaryDirectory(dir=a.OUT) as tmp:
        root = Path(tmp)
        instrument(root)
        with ThreadPoolExecutor(args.jobs) as pool, (a.OUT/"diagnosis.csv").open("w") as f:
            writer = csv.writer(f,lineterminator="\n")
            writer.writerow(HEADER)
            for row in pool.map(lambda pair:analyze(root,pair),pairs):
                print(*row[:5],flush=True)
                writer.writerow(row)


if __name__=="__main__":
    main()
