"""Analyze the monitored, historically guided 800-case run as a distinct experiment."""
from collections import Counter
import json

from cluster_speed import aggregate, sensitivity
from compare_speed import HERE, campaign, group, key, paired, read, save
from paired import dev_hints


def compare(before,after,keys):
    common = [k for k in keys if "miss" not in (before[k]["scope"],after[k]["scope"])]
    equal = [k for k in common if before[k]["method"]==after[k]["method"]]
    expensive = sorted(common,key=lambda k:-before[k]["case_ms"])[:(len(common)+9)//10]
    return dict(all=paired(before,after,keys),shared=paired(before,after,common),
                same_method=paired(before,after,equal),slow_shared=paired(before,after,expensive),
                transitions=dict(Counter(before[k]["scope"]+" -> "+after[k]["scope"] for k in keys)))


def main():
    cases = [json.loads(line) for line in (HERE/"dev.jsonl").read_text().splitlines()]
    keys = list(map(key,cases))
    if len(set(keys))!=800 or len(keys)!=800:
        raise ValueError("development manifest mismatch")
    a,_ = campaign("before",keys)
    b,_ = campaign("after",keys)
    c,stages = campaign("final",keys)
    hints = dev_hints()
    ledger = group(read("final"),key)
    pairs = []
    for k in keys:
        attempts = ledger[k]
        hint = hints.get(k,"")
        if any(row["preferred"]!=hint for row in attempts):
            raise ValueError("history drift")
        if len(set(r["tier"] for r in attempts))!=len(attempts):
            raise ValueError("duplicate attempt")
        pairs.append(dict(project=k[0],symbol=k[1],preferred=hint,first=attempts[0]["tier"],
                          **{"before_"+name:v for name,v in a[k].items()},
                          **{"after_"+name:v for name,v in c[k].items()},
                          speedup=round(a[k]["case_ms"]/c[k]["case_ms"],4)))
    save("final-stages",stages)
    save("final-pairs",pairs)
    projects = [dict(project=p,**aggregate(rows))
                for p,rows in sorted(group(pairs,lambda r:r["project"]).items())]
    save("final-projects",projects)
    result = dict(vs_baseline=compare(a,c,keys),vs_first=compare(b,c,keys),
                  clusters=sensitivity(projects),
                  hints=len(hints),changed_first=sum(r["first"]!="standard" for r in pairs),
                  first_success=sum(v[0]["status"]=="total" for v in ledger.values()),
                  pool=json.loads((HERE/"speed-final-pool.json").read_text()))
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
