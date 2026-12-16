"""Repeat the paired deadline losses in isolation without replacing the reported run."""
from compare_speed import read, key, save
import os
import json
import sys
from paired import ROOT, HERE, inputs, worker, audit


def main():
    sys.path.insert(0,str(ROOT/"tools"))
    from fast import prepare
    before,after = [{key(r) for r in read(tag) if int(r["winner"])} for tag in ("before","after")]
    os.environ["RV2LEAN_BENCH_PREPARED"] = json.dumps(prepare(ROOT))
    folder = HERE/"build"/"paired"/"losses"
    folder.mkdir(exist_ok=True)
    rows = []
    for x in inputs():
        if key(x) not in before-after:
            continue
        worker(ROOT,folder,15,x)
        group = json.loads((folder/("Case"+x["sha256"][:16]+".rows")).read_text())
        audit(x,folder,group)
        rows.extend(group)
    if rows:
        save("retry",rows)


if __name__=="__main__":
    main()
