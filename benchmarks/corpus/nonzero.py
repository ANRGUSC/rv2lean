"""Additional kernel probes for public-field summaries. Does not change scores."""
import csv
import json
import subprocess as sp

from check import HERE, require

ROOT = HERE.parents[1]
FOLDER = HERE / "build/dev-contracts"
OUT = HERE / "build/nonzero"


def check(stem):
    template = (HERE / "Nonzero.lean.in").read_text()
    enriched = stem.with_suffix(".lean").read_text() + template.replace("MODULE",stem.name)
    path = OUT / (stem.name+".lean")
    path.write_text(enriched)
    try:
        p = sp.run(["lake","env","lean","-M1024","-DwarningAsError=true",str(path)],cwd=ROOT,
                   stdout=sp.PIPE,stderr=sp.STDOUT,text=True,timeout=60)
    except sp.TimeoutExpired:
        return "timeout"
    path.with_suffix(".log").write_text(p.stdout)
    flags = [line.strip() for line in p.stdout.splitlines() if line.strip() in ("true","false")]
    if p.returncode or len(flags) != 1 or "sorryAx" in p.stdout:
        return "error"
    return "accepted" if flags[0] == "true" else "excluded"


def main():
    OUT.mkdir(exist_ok=True)
    scores = json.loads((FOLDER / "scores.json").read_text())
    rows = []
    for line in (HERE / "dev.jsonl").read_text().splitlines():
        item = json.loads(line)
        key = item["project"] + "/" + item["symbol"]
        if scores[key] != ["total","fields"]:
            continue
        stem = FOLDER / ("Case"+item["sha256"][:16])
        report = json.loads(stem.with_suffix(".json").read_text())
        require(report["sha256"]==item["sha256"] and report["public_words"],key)
        result = check(stem)
        print(key,result,flush=True)
        rows.append((item["project"],item["symbol"],result))
    with (OUT/"probes.csv").open("w",newline="") as f:
        csv.writer(f,lineterminator="\n").writerows([["project","symbol","nonzero"],*rows])


if __name__=="__main__":
    main()
