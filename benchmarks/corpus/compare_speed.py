"""Reconstruct paired and stage-level tables from audited, development-only CSVs."""
from collections import Counter,defaultdict
import csv
import json
from math import comb
from pathlib import Path
from random import Random
from statistics import median

HERE = Path(__file__).resolve().parent


def read(name):
    with (HERE/("speed-"+name+".csv")).open() as f:
        return list(csv.DictReader(f))


def save(name,rows):
    with (HERE/("speed-"+name+".csv")).open("w") as f:
        w = csv.DictWriter(f,rows[0].keys(),lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def key(x):
    return x["project"],x["symbol"]


def group(rows,by):
    data = defaultdict(list)
    for r in rows:
        data[by(r)].append(r)
    return data


def metrics(rows):
    return dict(wall_ms=sum(int(r["wall_ms"]) for r in rows),
                cpu_ms=sum(int(r["cpu_ms"]) for r in rows),
                rss_kib=max(int(r["rss_kib"]) for r in rows),
                tree_kib=max(int(r["tree_kib"]) for r in rows),
                proof_bytes=sum(int(r["proof_bytes"]) for r in rows if int(r["winner"])))


def summarize(rows):
    best = [r for r in rows if int(r["winner"])]
    if len(best)>1 or any(r["status"]!="total" for r in best):
        raise ValueError("invalid winner")
    r = best[0] if best else rows[-1]
    scope = ("restricted" if r["method"].startswith("restricted-") else "no_refusals") if best else "miss"
    if best and bool(int(r["cuts"]))!=(scope=="restricted"):
        raise ValueError("restriction mismatch")
    return dict(scope=scope,tier=r["tier"],method=r["method"],cuts=r["cuts"],fields=r["fields"],
                attempts=len(rows),case_ms=int(r["case_ms"]),**metrics(rows),
                cause="" if best else r["reason"] or r["status"])


def campaign(name,keys):
    rows = read(name)
    by_case = group(rows,key)
    if set(by_case)!=set(keys):
        raise ValueError("different cohort")
    stages = []
    for tier,attempts in group(rows,lambda r:r["tier"]).items():
        statuses = Counter(r["status"] for r in attempts)
        stages.append(dict(run=name,tier=tier,attempts=len(attempts),
                       winners=sum(int(r["winner"]) for r in attempts),
                       successes=statuses["total"],timeouts=statuses["timeout"],
                       rejected=statuses["rejected"],errors=statuses["error"],**metrics(attempts)))
    return {k:summarize(by_case[k]) for k in keys},stages


def totals(data):
    scope = Counter(r["scope"] for r in data)
    return dict(checked=len(data)-scope["miss"],restricted=scope["restricted"],
                no_refusals=scope["no_refusals"],case_s=sum(r["case_ms"] for r in data)/1000,
                cpu_s=sum(r["cpu_ms"] for r in data)/1000,
                peak_kib=max(r["rss_kib"] for r in data),
                tree_kib=max(r["tree_kib"] for r in data),
                code_bytes=sum(r["proof_bytes"] for r in data),
                timeouts=sum(r["cause"]=="deadline" for r in data))


def paired(a,b,keys):
    left,right = [[d[k] for k in keys] for d in (a,b)]
    wins = sum(x["scope"]=="miss" and y["scope"]!="miss" for x,y in zip(left,right))
    losses = sum(y["scope"]=="miss" and x["scope"]!="miss" for x,y in zip(left,right))
    n = wins+losses
    p = min(1.,2*sum(comb(n,j) for j in range(min(wins,losses)+1))/2**n)
    times = [(x["case_ms"],y["case_ms"]) for x,y in zip(left,right)]
    def ratio(sample):
        x,y = zip(*sample)
        return sum(x)/sum(y)
    rng = Random(20261216)
    boot = sorted(ratio(rng.choices(times,k=len(times))) for _ in range(2000))
    return dict(n=len(keys),before=totals(left),after=totals(right),
                speedup=round(ratio(times),4),bootstrap95=[round(boot[i],4) for i in (49,1949)],
                median_ratio=round(median(x/y for x,y in times),4),
                over_5x=sum(x>=5*y for x,y in times),gains=wins,losses=losses,mcnemar_p=p)


def main():
    cohort = list(map(json.loads,(HERE/"dev.jsonl").read_text().splitlines()))
    keys = list(map(key,cohort))
    if len(set(keys))!=800:
        raise ValueError("expected 800 distinct development functions")
    ablation = [key(x) for x in sorted(cohort,key=lambda x:x["sha256"])[:64]]
    a,sa = campaign("before",keys)
    b,sb = campaign("after",keys)
    c,sc = campaign("cold",ablation)
    save("stages",sa+sb+sc)
    pairs = []
    for k in keys:
        pairs.append(dict(project=k[0],symbol=k[1],
                          **{"before_"+s:v for s,v in a[k].items()},
                          **{"after_"+s:v for s,v in b[k].items()},
                          speedup=round(a[k]["case_ms"]/b[k]["case_ms"],4)))
    save("pairs",pairs)
    common = [k for k in keys if a[k]["scope"]!="miss" and b[k]["scope"]!="miss"]
    slow = sorted(common,key=lambda k:-a[k]["case_ms"])[:(len(common)+9)//10]
    equal = [k for k in common if a[k]["method"]==b[k]["method"]]
    result = dict(all=paired(a,b,keys),common=paired(a,b,common),same_method=paired(a,b,equal),
                  slow_common=paired(a,b,slow),preparation=paired(c,b,ablation))
    result["transitions"] = dict(Counter(a[k]["scope"]+" -> "+b[k]["scope"] for k in keys))
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
