"""Reconstruct development milestones from checked-in results, without running Lean."""
from collections import Counter
import csv
from adaptive import HERE, read_ledger, score, require


def read(name):
    with (HERE/(name+".csv")).open() as f:
        return list(csv.DictReader(f))


def key(r):
    return r["project"],r["symbol"]


def report(name,values):
    counts = Counter(values.values())
    total = counts[1]+counts[2]
    print(f"{name:20} {counts[2]:3} {counts[1]:3} {total:3}/800 {total/8:.3f}%")


def main():
    groups = read_ledger(HERE/"adaptive.csv")
    keys = {key(g[0]) for g in groups}
    for file,field,label in [("dev-results","baseline","Baseline"),("dev-results","candidate","Automatic"),
                             ("contracts-results","status","Contracts")]:
        rows = read(file)
        require(len(rows)==800 and {key(r) for r in rows}==keys,"wrong cohort")
        report(label,{key(r):2 if r[field]=="total" else 0 for r in rows})
    values = dict.fromkeys(keys,0)
    for file in ("dev-domains","dispatch","recovery"):
        for r in read(file):
            if r["method"] and r.get("status","total")=="total":
                values[key(r)] = max(values[key(r)],1 if int(r["blocked"]) else 2)
        report(file,values)
    values = {key(g[0]):max(map(score,g)) for g in groups}
    report("Adaptive replay",values)
    late = read("late")+read("memory")+read("frontier")
    for tier in ("repair","regions","smt","joint","stack","fields","deep","latch","callee","wide","extended"):
        rows = [r for r in late if r["tier"]==tier]
        for r in rows:
            values[key(r)] = max(values[key(r)],score(r))
        report(tier,values)
        print("  attempts",len(rows),"CPU s",sum(int(r["cpu_ms"]) for r in rows)/1000,
              "wall sum s",sum(int(r["wall_ms"]) for r in rows)/1000,
              "peak KiB",max((int(r["rss_kib"]) for r in rows),default=0))

    for name in ("speed-after","speed-recovery","speed-large","speed-precision","speed-forward","speed-final"):
        for r in read(name):
            require(key(r) in keys,"unknown development function")
            if r.get("winner","1")=="1" and r["status"]=="total":
                require(bool(r.get("digest") or r.get("proof_sha256")),"missing proof digest")
                values[key(r)] = max(values[key(r)],score(r))
        report(name,values)


if __name__=="__main__":
    main()
