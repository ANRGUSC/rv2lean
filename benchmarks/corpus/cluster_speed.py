"""Sensitivity of paired speed and coverage to the nine development projects."""
from collections import Counter
from random import Random
import json

from compare_speed import HERE, group, key, read, save


def aggregate(rows):
    result = dict(n=len(rows))
    for arm in ("before","after"):
        count = Counter(x[arm+"_scope"] for x in rows)
        if count.keys()-{"no_refusals","restricted","miss"}:
            raise ValueError("unknown result class")
        result[arm+"_total"] = len(rows)-count["miss"]
        result[arm+"_no_refusals"] = count["no_refusals"]
        result[arm+"_restricted"] = count["restricted"]
        for field in ("case_ms","cpu_ms","proof_bytes"):
            result[arm+"_"+field] = sum(int(r[arm+"_"+field]) for r in rows)
        for field in ("rss_kib","tree_kib"):
            result[arm+"_"+field] = max(int(r[arm+"_"+field]) for r in rows)
    return result


def statistics(blocks):
    def total(k):
        return sum(d[k] for d in blocks)
    return (total("before_case_ms")/total("after_case_ms"),
            100*(total("after_total")-total("before_total"))/total("n"))


def sensitivity(blocks):
    # Each draw repeats whole projects with their original function counts.
    # Never pair a baseline function with a different optimized function.
    rng = Random(20261216)
    n = len(blocks)
    if n<2:
        raise ValueError("need at least two clusters")
    resampled = [statistics(rng.choices(blocks,k=n)) for _ in range(10000)]
    omit = [statistics(blocks[:i]+blocks[i+1:]) for i in range(n)]
    result = dict(projects=n,functions=sum(r["n"] for r in blocks))
    for i,field in enumerate(("speedup","coverage_change_pp")):
        estimates = sorted(d[i] for d in resampled)
        jack = [d[i] for d in omit]
        result[field] = dict(estimate=round(statistics(blocks)[i],4),
                             bootstrap95=[round(estimates[j],4) for j in (249,9749)],
                             leave_one_out=[round(min(jack),4),round(max(jack),4)])
    return result


def main():
    pairs = read("pairs")
    expected = [key(json.loads(l)) for l in (HERE/"dev.jsonl").read_text().splitlines()]
    if len(set(expected))!=800 or list(map(key,pairs))!=expected:
        raise ValueError("expected a complete ordered development pairing")
    both = [r for r in pairs if "miss" not in (r["before_scope"],r["after_scope"])]
    result,table = {},[]
    for name,rows in (("all",pairs),("both",both)):
        blocks = []
        for project,subset in sorted(group(rows,lambda r:r["project"]).items()):
            block = aggregate(subset)
            blocks.append(block)
            table.append(dict(population=name,project=project,**block,
                              speedup=round(statistics([block])[0],4)))
        result[name] = sensitivity(blocks)
    save("projects",table)
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
