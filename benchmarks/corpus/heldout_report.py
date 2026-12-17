"""Compute paper tables from complete, independently checked test ledgers."""
import csv
import json
from collections import Counter, defaultdict
from pathlib import Path
import statistics

from check import HERE, manifests

def read(name):
    with (HERE/name).open() as f:
        return list(csv.DictReader(f))

def main():
    cohort=set(manifests()["test"])
    previous={(r["project"],r["symbol"]):r for r in read("test-results.csv")}
    groups={}
    total_arms=["heldout-15","heldout-90","heldout-600"]
    for arm in total_arms:
        if not (HERE/(arm+".csv")).exists():
            continue
        g=defaultdict(list)
        for r in read(arm+".csv"):
            g[r["project"],r["symbol"]].append(r)
        expected=cohort if not groups else cohort-{k for k,v in groups.items() if any(r["winner"]=="1" for r in v)}
        if set(g)!=expected:
            raise ValueError("incomplete or unexpected cohort in "+arm)
        for k,v in g.items():
            if sum(r["winner"]=="1" for r in v)>1:
                raise ValueError("multiple winners")
            groups.setdefault(k,[]).extend(v)
        print("\n",arm)
        print(json.loads((HERE/(arm+"-pool.json")).read_text()))
        rr=[r for vv in g.values() for r in vv]
        wins=[r for r in rr if r["winner"]=="1"]
        print("cases",len(g),"closed",len(wins),"restricted",sum(r["method"].startswith("restricted-") for r in wins))
        print("miss end statuses",Counter(v[-1]["status"] for v in g.values() if not any(r["winner"]=="1" for r in v)))
        print("CPU seconds",sum(int(r["cpu_ms"] or 0) for r in rr)/1000)
        print("case seconds",sum(int(v[0]["case_ms"] or 0) for v in g.values())/1000)
        print("peak child KiB",max(int(r["rss_kib"] or 0) for r in rr))
        print("peak attempt tree KiB",max(int(r["tree_kib"] or 0) for r in rr))
        print("winning Lean source bytes",sum(int(r["proof_bytes"]) for r in wins))
    if set(groups)!=cohort:
        raise ValueError("missing initial evaluation")
    wins={k:next(r for r in v if r["winner"]=="1") for k,v in groups.items() if any(r["winner"]=="1" for r in v)}
    conditions={}
    if (HERE/"heldout-callbacks.csv").exists():
        cb=read("heldout-callbacks.csv")
        if not {(r["project"],r["symbol"]) for r in cb} <= cohort:
            raise ValueError("incorrect conditional cohort")
        conditions={(r["project"],r["symbol"]):r for r in cb if r["status"]=="conditional" and (r["project"],r["symbol"]) not in wins}
        print("\ncallback pool",json.loads((HERE/"heldout-callbacks-pool.json").read_text()))
        print("callback attempts",Counter(r["status"] for r in cb))
        print("callback CPU seconds",sum(int(r["cpu_ms"]) for r in cb)/1000)
    print("\nProject | N | Original baseline | Original candidate | Closed no refusal | Closed restricted | Conditional | Other")
    for project in sorted({k[0] for k in cohort})+["All"]:
        subset={k for k in cohort if project=="All" or k[0]==project}
        print(project, len(subset), sum(previous[k]["baseline"]=="total" for k in subset),
              sum(previous[k]["candidate"]=="total" for k in subset),
              sum(not wins[k]["method"].startswith("restricted-") for k in subset & wins.keys()),
              sum(wins[k]["method"].startswith("restricted-") for k in subset & wins.keys()),
              len(subset & conditions.keys()),len(subset-wins.keys()-conditions.keys()))
    print("old candidate retained/gained/lost",Counter((previous[k]["candidate"]=="total", k in wins) for k in cohort))
    print("winner methods",Counter(v["method"] for v in wins.values()))
    if (HERE/"heldout-inhabitation.csv").exists():
        raw=read("heldout-inhabitation.csv")
        audit={(r["project"],r["symbol"]):r for r in raw}
        ordinary={k for k,r in wins.items() if r["method"]=="transform"}
        if len(raw)!=len(audit) or set(audit)!=ordinary:
            raise ValueError("incorrect ordinary domain audit cohort")
        checked={k for k,r in audit.items() if r["status"]=="inhabited"}
        pending=ordinary-checked
        replacements={}
        if (HERE/"heldout-witness-retry.csv").exists():
            retry=read("heldout-witness-retry.csv")
            if {(r["project"],r["symbol"]) for r in retry}!=pending:
                raise ValueError("incorrect witness retry cohort")
            replacements={(r["project"],r["symbol"]):r for r in retry if r["status"]=="inhabited"}
        verified=(wins.keys()-ordinary)|checked|replacements.keys()
        methods={k:replacements.get(k,wins[k])["method"] for k in verified}
        restricted=sum(m.startswith("restricted-") for m in methods.values())
        print("Uniform domain audit",len(checked),"of",len(ordinary),"replacements",len(replacements))
        print("Closed with nonvacuity evidence",len(verified),"no explicit refusals",len(verified)-restricted,
              "restricted",restricted,"conditional only",len(conditions),
              "other",len(cohort-verified-conditions.keys()))
        print("Domain audit CPU s",sum(int(r["cpu_ms"]) for r in raw)/1000,
              "summed wall s",sum(int(r["wall_ms"]) for r in raw)/1000)
        if replacements:
            print("Witness retry pool",json.loads((HERE/"heldout-witness-retry-pool.json").read_text()))

if __name__=="__main__":
    main()
