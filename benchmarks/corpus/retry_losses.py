"""Repeat the paired deadline losses in isolation without replacing the reported run."""
from compare_speed import read, key, save
import argparse
import os
import json
import sys
from paired import dev_hints, ROOT, HERE, inputs, worker, audit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--final",action="store_true",help="repeat final losses with the same frozen strategy hints")
    parser.add_argument("--ordinary-misses",action="store_true",
                        help="disable hints on cases still missing after --final")
    args = parser.parse_args()
    if args.ordinary_misses and not args.final:
        parser.error("--ordinary-misses requires --final")
    arm = "final" if args.final else "after"
    hints = dev_hints() if args.final else {}
    sys.path.insert(0,str(ROOT/"tools"))
    from fast import prepare
    before,after = [{key(r) for r in read(tag) if int(r["winner"])} for tag in ("before",arm)]
    if args.ordinary_misses:
        after |= {key(r) for r in read("final-retry") if int(r["winner"])}
        hints = {}
    os.environ["RV2LEAN_BENCH_PREPARED"] = json.dumps(prepare(ROOT))
    folder = HERE/"build"/"paired"/("final-losses" if args.final else "losses")
    if args.ordinary_misses:
        folder = folder.with_name("ordinary-losses")
    folder.mkdir(exist_ok=True,parents=True)
    rows = []
    for x in inputs():
        if key(x) not in before-after:
            continue
        if args.final:
            x["preferred"] = hints.get(key(x))
        worker(ROOT,folder,15,x)
        group = json.loads((folder/("Case"+x["sha256"][:16]+".rows")).read_text())
        audit(x,folder,group)
        rows.extend(group)
    if rows:
        label = "final-retry" if args.final else "retry"
        save("ordinary-retry" if args.ordinary_misses else label,rows)


if __name__=="__main__":
    main()
