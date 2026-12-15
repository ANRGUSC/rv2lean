"""Run the public CLI on a locked split. All function-level failures stay in the denominator."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from collections import Counter
from check import manifests
from hashlib import sha256
from pathlib import Path
import argparse
import json
import os
import signal
import subprocess as sp

HERE = Path(__file__).resolve().parent
OUT = HERE / "build"


def run_one(root, directory, item, options):
    key = item["project"] + "/" + item["symbol"]
    elf = OUT/item["project"]/"images"/(item["symbol"]+".elf")
    if sha256(elf.read_bytes()).hexdigest() != item["sha256"]:
        raise ValueError(f"ELF drift for {key}")
    stem = directory/("Case"+item["sha256"][:16])
    report = stem.with_suffix(".json")
    module = stem.with_suffix(".lean")
    report.unlink(missing_ok=True)
    module.unlink(missing_ok=True)
    cmd = [root/"bin/rv2lean",elf,module,"--report",report,"--address",str(item["address"]),
           "--size",str(item["bytes"]),*options]
    p = sp.Popen(cmd,cwd=root,stdout=sp.PIPE,stderr=sp.STDOUT,text=True,start_new_session=True)
    try:
        log = p.communicate(timeout=90)[0]
    except sp.TimeoutExpired:
        os.killpg(p.pid,signal.SIGKILL)
        log = p.communicate()[0]
        stem.with_suffix(".log").write_text(log)
        return key,["timeout","90s"]
    stem.with_suffix(".log").write_text(log)
    if p.returncode:
        reason = log.strip().splitlines()[-1] if log.strip() else ""
        if p.returncode == 1 and reason.startswith("rv2lean: ") and "Command '" not in reason:
            return key,["rejected",reason[9:]]
        return key,["error","Lean or generator failure"]
    info = json.loads(report.read_text())
    code = module.read_text()
    if (info["sha256"] != item["sha256"] or int(info["selection"]["entry"],16)!=item["address"]
            or "theorem correspondence " not in code):
        raise ValueError(f"Certificate mismatch for {key}")
    if "--sparse" in options:
        if not info["certificate"].endswith(" + sparse state") or "theorem transform_loaded " not in code:
            raise ValueError("Missing sparse transfer proof "+key)
        cert = info["certificate"].removesuffix(" + sparse state")
    else:
        cert = info["certificate"].removesuffix(" + whole state")
    if cert == "whole state only":
        return key,["state",""]
    if cert == "conditional callbacks":
        if not info["flow"]["callbacks"] or not all("theorem " + n + " " in code
                for n in ("structured_sound","summary_correct","summary_frame")):
            raise ValueError("Missing conditional proof for "+key)
        return key,["guarded","callbacks"]
    if cert == "guarded structured":
        return key,["guarded",""]
    if cert.removeprefix("total ").removeprefix("restricted-") in ("inputs","fields","descriptors") and not all("theorem " + n + " " in code
                                        for n in ("domain_inhabited", "transform_correct")):
        raise ValueError(f"Missing domain proof for {key}")
    if cert.startswith("total "):
        return key,["total",cert[6:]]
    raise ValueError(cert)


def main():
    a = argparse.ArgumentParser()
    a.add_argument("split",choices=["dev","test"])
    a.add_argument("label")
    a.add_argument("--root",type=Path,default=HERE.parents[1])
    a.add_argument("--jobs",type=int,default=3)
    a.add_argument("--auto",action="store_true",help="use the candidate's automatic inference")
    args = a.parse_args()
    manifests()
    root = args.root.resolve()
    sp.run(["lake","build","RV2Lean.Fields" if args.auto else "RV2Lean.Layout"],cwd=root,check=True)
    directory = OUT/(args.split+"-"+args.label)
    directory.mkdir(parents=True,exist_ok=True)
    items = [json.loads(s) for s in (HERE/(args.split+".jsonl")).read_text().splitlines()]
    results = {}
    with ThreadPoolExecutor(args.jobs) as pool:
        tasks = [pool.submit(run_one,root,directory,r,['--auto'] if args.auto else []) for r in items]
        for task in as_completed(tasks):
            key,row = task.result()
            results[key] = row
            print(key,*row,flush=True)
    print(Counter(r[0] for r in results.values()))
    (directory/"scores.json").write_text(json.dumps(results,sort_keys=True)+"\n")


if __name__ == "__main__":
    main()
