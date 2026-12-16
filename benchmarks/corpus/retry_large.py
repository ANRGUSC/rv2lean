"""Keep post-campaign long retries separate from the main paired results."""
import argparse
import csv
from remaining import a, cohort, prepare, ROOT, run, session, COLUMNS


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--label",choices=["large","forward"],default="large")
    label = parser.parse_args().label
    a.BASE = a.OUT/label
    session.set(prepare(ROOT))
    rows = []
    for x,tier in cohort():
        if tier!="extended":
            continue
        r = run(x,tier,900)
        r.pop("timeout",None)
        r.pop("widen",None)
        if r["status"]=="total":
            r["proof_bytes"] = a.stem(x,tier).with_suffix(".lean").stat().st_size
        rows.append(r)
    with (a.HERE/("speed-"+label+".csv")).open("w") as f:
        writer = csv.DictWriter(f,COLUMNS+["proof_bytes"],lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__=="__main__":
    main()
