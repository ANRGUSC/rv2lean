#!/usr/bin/env python3
"""Compute every number and pass mark of R2-PROTOCOL.md from the two score tables.

    python3 benchmarks/corpus/r2_report.py --read FOLDER/   # FOLDER/baseline.csv and FOLDER/candidate.csv
    python3 benchmarks/corpus/r2_report.py --read benchmarks/corpus/wide-r2-

The marks are fixed here and in the protocol. Status 0 means that the tables are
complete, whether or not a mark is met.
"""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path
import random

HERE = Path(__file__).resolve().parent
PRIMARY, SECOND = 10, 11
MARKS = dict(P1=.80,P2=.93,P3=.70,P4=.90)
INCOMPLETE = .10
DRAWS = 10000


def join(baseline, candidate, seed):
    """One record per function. Coverage is over decided inputs, and zero without a certificate."""
    old = {(r["project"],r["symbol"]):r for r in baseline if int(r["seed"]) == seed}
    new = {(r["project"],r["symbol"]):r for r in candidate if int(r["seed"]) == seed}
    if set(old) != set(new): raise ValueError(f"seed {seed}: the arms list different functions")
    rows = []
    for key,b in old.items():
        c = new[key]
        if (b["evaluated"],b["clean"]) != (c["evaluated"],c["clean"]): raise ValueError(f"{key}: the arms saw different inputs")
        n, clean = int(b["evaluated"]), int(b["clean"])
        share = lambda r, total: int(r["admitted"])/total if total and r["scope"] != "none" else 0.
        rows.append(dict(project=key[0],symbol=key[1],measured=n > 0,both=n > 0 and "none" not in (b["scope"],c["scope"]),
                         before=share(b,n),after=share(c,n),strict=share(c,clean),scopes=(b["scope"],c["scope"]),
                         paths=tuple(float(r["path_rate"] or 0) for r in (b,c)),status=c["status"],reason=c["reason"],undecided=clean-n,
                         controls=(int(b["controls_admitted"]),int(c["controls_admitted"])),controls_undecided=int(c["controls_undecided"]),
                         lost=int(c["lost"] or 0),loop=bool(int(c["loop_may_not_repeat"] or 0))))
    return rows


def removed(rows):
    """Share of the uncovered part of the baseline that the candidate covers."""
    left = sum(1-r["before"] for r in rows)
    return sum(r["after"]-r["before"] for r in rows)/left if left else None


def mean(rows, value):
    return sum(value(r) for r in rows)/len(rows) if rows else None


MEASURES = dict(
    P1=lambda rows: removed([r for r in rows if r["both"]]),
    P2=lambda rows: mean(rows,lambda r: r["scopes"][1] != "none"),
    P3=lambda rows: mean(rows,lambda r: r["scopes"][1] == "unrestricted"),
    P4=lambda rows: mean([r for r in rows if r["measured"]],lambda r: r["after"]))
NAMES = dict(P1="uncovered share removed",P2="closed",P3="closed without refusals",P4="inputs covered, no certificate counted as zero")


def interval(rows, measure, by_project=False, draws=DRAWS):
    """Percentile interval over resampled functions, or over resampled projects."""
    groups = {}
    for i,r in enumerate(rows): groups.setdefault(r["project"] if by_project else i,[]).append(r)
    groups, pick, found = list(groups.values()), random.Random(0), []
    for _ in range(draws):
        value = measure([r for g in pick.choices(groups,k=len(groups)) for r in g])
        if value is not None: found.append(value)
    found.sort()
    return (found[len(found)//40],found[-len(found)//40-1]) if found else None


def worse(r):
    order = ("none","restricted","unrestricted")
    said = []
    if r["lost"]: said.append(f"{r['lost']} inputs lost")
    if r["measured"] and r["after"] < r["before"]: said.append(f"coverage {r['before']:.3f} to {r['after']:.3f}")
    if r["measured"] and r["paths"][1] < r["paths"][0]: said.append(f"by path {r['paths'][0]:.3f} to {r['paths'][1]:.3f}")
    if order.index(r["scopes"][1]) < order.index(r["scopes"][0]): said.append(f"{r['scopes'][0]} to {r['scopes'][1]}")
    return ", ".join(said)


def verdicts(rows):
    """Each mark as met, missed or incomplete."""
    unmeasured = sum(not r["measured"] for r in rows)
    out = {}
    for key,mark in MARKS.items():
        value = MEASURES[key](rows)
        out[key] = ("incomplete" if key in ("P1","P4") and unmeasured > INCOMPLETE*len(rows) or value is None else
                    "met" if value >= mark else "missed")
    out["P5"] = "missed" if any(sum(r["controls"])+r["lost"] for r in rows) else "met"
    return out


def percent(x):
    return "undefined" if x is None else f"{100*x:.1f}%"


def section(rows, draws=DRAWS):
    lines, found = [], verdicts(rows)
    for key,measure in MEASURES.items():
        lines.append(f"  {key} {NAMES[key]}: {percent(measure(rows))} (mark {100*MARKS[key]:.0f}%): {found[key]}")
        for title,flag in (("functions",False),("projects",True)):
            limits = interval(rows,measure,flag,draws)
            lines.append(f"     95% interval, resampled {title}: "+(" to ".join(map(percent,limits)) if limits else "undefined"))
    lines.append(f"  P5 faulting or null-transfer states admitted: {sum(r['controls'][1] for r in rows)} (baseline {sum(r['controls'][0] for r in rows)}); "
                 f"inputs lost: {sum(r['lost'] for r in rows)}: {found['P5']}. States not decided: {sum(r['controls_undecided'] for r in rows)}")
    for i,arm in enumerate(("baseline","candidate")):
        kinds = Counter(r["scopes"][i] for r in rows)
        lines.append(f"  {arm}: closed {kinds['restricted']+kinds['unrestricted']} of {len(rows)}; without refusals {kinds['unrestricted']}; "
                     f"restricted {kinds['restricted']}; conditional 0; none {kinds['none']}")
    lines.append(f"  without refusals, but a loop may not repeat (candidate): {sum(r['loop'] and r['scopes'][1] == 'unrestricted' for r in rows)}")
    both, measured = ([r for r in rows if r[k]] for k in ("both","measured"))
    for title,part in (("decided in both arms",both),("all measurable, no certificate as zero",measured)):
        lines.append(f"  inputs covered, {title}: {len(part)} functions, {percent(mean(part,lambda r: r['before']))} to {percent(mean(part,lambda r: r['after']))}; "
                     f"by path {percent(mean(part,lambda r: r['paths'][0]))} to {percent(mean(part,lambda r: r['paths'][1]))}; "
                     f"uncovered share removed {percent(removed(part))}")
    clean = [r for r in rows if r["measured"] or r["undecided"]]
    lines.append(f"  inputs covered if every undecided input counts as uncovered: {len(clean)} functions, {percent(mean(clean,lambda r: r['strict']))}")
    for project in sorted({r["project"] for r in rows}):
        own = [r for r in rows if r["project"] == project]
        part = [r for r in own if r["measured"]]
        lines.append(f"    {project}: closed {sum(r['scopes'][1] != 'none' for r in own)} of {len(own)}; measured {len(part)}; "
                     f"covered {percent(mean(part,lambda r: r['before']))} to {percent(mean(part,lambda r: r['after']))}")
    missing = [r for r in rows if not r["measured"]]
    lines.append(f"  unmeasured: {len(missing)} of {len(rows)} ("+", ".join(f"{s} {n}" for s,n in Counter(r["status"] for r in missing).most_common())+")")
    lines += [f"    {r['project']} {r['symbol']}: {r['status']}"+(f" ({r['reason']})" if r["reason"] else "") for r in missing]
    partial = [r for r in measured if r["undecided"]]
    lines.append(f"  partly decided: {len(partial)}")
    lines += [f"    {r['project']} {r['symbol']}: {r['undecided']} inputs not decided" for r in partial]
    bad = [(r,worse(r)) for r in rows if worse(r)]
    lines.append(f"  got worse: {len(bad)}")
    lines += [f"    {r['project']} {r['symbol']}: {text}" for r,text in bad]
    return lines, found


def report(baseline, candidate, draws=DRAWS):
    text = []
    for seed in (PRIMARY,SECOND):
        lines, found = section(join(baseline,candidate,seed),draws)
        text += [f"Seed {seed}"+(", primary" if seed == PRIMARY else ""),*lines]
        if seed == PRIMARY: result = found
    passed = all(v == "met" for v in result.values())
    text.append("Result on seed 10: "+("PASSED" if passed else "NOT PASSED")+". "+", ".join(f"{k} {v}" for k,v in result.items()))
    return "\n".join(text), result


def main():
    p = argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--read",required=True,metavar="PREFIX",help="text before baseline.csv and candidate.csv")
    a = p.parse_args()
    both = [list(csv.DictReader(Path(f"{a.read}{arm}.csv").read_text().splitlines())) for arm in ("baseline","candidate")]
    wanted = sorted((r["project"],r["symbol"],s) for r in map(json.loads,(HERE/"r2.jsonl").read_text().splitlines()) for s in (PRIMARY,SECOND))
    for table in both:
        if sorted((r["project"],r["symbol"],int(r["seed"])) for r in table) != wanted: raise SystemExit("r2_report: a table does not list the frozen set")
    print(report(*both)[0])


if __name__ == "__main__":
    main()
