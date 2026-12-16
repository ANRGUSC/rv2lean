"""Separate strict generality experiment on successful paired-run certificates."""
from hashlib import sha256
import csv
import argparse
import json
from pathlib import Path
import sys

from paired import HERE, ROOT, inputs
sys.path.insert(0,str(ROOT/"tools"))
from budget import measure
from fast import prepare
from widen import variants, extension


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("label")
    p.add_argument("--limit",type=int)
    p.add_argument("--restricted",action="store_true")
    args = p.parse_args()
    import os
    folder = HERE/"build"/"paired"/args.label
    out = folder/"widen"
    out.mkdir(exist_ok=True)
    lean,path = prepare(ROOT)
    rows = []
    for x in inputs():
        name = "Case"+x["sha256"][:16]
        report = json.loads((folder/(name+".json")).read_text())
        method = report.get("certificate","").split()[1:2]
        if method!=["restricted-descriptors"] and (args.restricted or method!=["descriptors"]):
            continue
        plans = list(variants(Path(x["elf"]).read_bytes(),x,report))
        if not plans:
            continue
        old = (folder/(name+".lean")).read_text()
        if "ELF SHA-256 "+x["sha256"] not in old:
            raise ValueError("wrong source")
        base = old.replace("import RV2Lean.","import RV2Lean.Widen\nimport RV2Lean.",1)
        for i,plan in enumerate(plans):
            proof = out/(name+f"_{i}.lean")
            src = base+extension(name,plan,"sparse_selection" in report)
            proof.write_text(src)
            stats = measure([lean,"-DwarningAsError=true","-j1",proof],proof.with_suffix(".log"),
                            90,env={**os.environ,"LEAN_PATH":path})
            ok = stats["exit"]==0
            rows.append(dict(project=x["project"],symbol=x["symbol"],method=method[0],variant=i,
                             strict=int(ok),**stats,proof_bytes=len(src.encode()),
                             digest=sha256(src.encode()).hexdigest() if ok else ""))
            print(x["symbol"],i,ok,stats["wall_ms"],flush=True)
            if ok:
                break
        if args.limit and len(rows)>=args.limit:
            break
    if rows and not args.limit:
        with (HERE/(args.label+"-wider.csv")).open("w") as stream:
            w = csv.DictWriter(stream,rows[0].keys(),lineterminator="\n")
            w.writeheader()
            w.writerows(rows)


if __name__=="__main__":
    main()
