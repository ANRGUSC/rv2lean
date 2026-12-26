#!/usr/bin/env python3
"""Score the adaptive and the joined certificates on one frozen set of functions.

    python3 benchmarks/corpus/score_wide.py SET --output DIR [--shard I/N] [--jobs J]

SET names benchmarks/corpus/SET.jsonl. Its images must exist under
benchmarks/corpus/build and match the listed hashes. The baseline arm runs
`--adaptive --witnessed` from commit 054741e in a separate tree. The candidate
arm joins that certificate with guided arms from this checkout. Both are decided
on the same sampled states. Limits are fixed in this file. A frozen protocol may
name its own seeds with `--train` and `--seeds`. They are recorded in run.json.

Stop and repeat the command to resume. Shards write to separate files, so their
directories can be copied together before `--tables`. The tables hold one row for
every function and scoring seed in each arm. A function that failed, ran out of
time or was never run is named, and an incomplete set ends with status 1.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import hashlib
from importlib.metadata import PackageNotFoundError, version
import io
import json
import os
from pathlib import Path
import random
import re
import shutil
import signal
import subprocess
import sys
import time
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]

BASELINE = "054741e"
LIMITS = dict(adaptive_seconds=90,train=101,seed=[0,1],samples=200,seconds=90,total=300,arms=4,audit_seconds=120)
# Hard limits for a whole step, in case one part has no limit of its own.
HARD = dict(baseline=600,build=1200,score=900)
CODE = ("tools","RV2Lean","bin","benchmarks/corpus/joined.py","benchmarks/corpus/score_wide.py")
ARM = ("project","symbol","seed","status","certificate","scope","clean","evaluated","undecided","admitted","rate","paths","paths_admitted",
       "path_rate","fixed_lists","fixed_lists_path_rate","any_list","any_list_path_rate","controls","controls_undecided","controls_admitted",
       "seconds","elf_sha256","certificate_sha256","reason")
EXTRA = ("lost","arms","arms_without_refusals","loop_may_not_repeat","training_covered")
# A process that the machine ended, unlike a limit of this pipeline or a refusal.
KILLED = re.compile(r'died with <Signals|(?:Lean exit|^exit|"exit":) -\d|No space left on device|Cannot allocate memory|MemoryError',re.M)
STATUS = ("measured","no certificate","no clean run","evaluation limit","error")


def name(row):
    return "C"+row["sha256"][:12]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def limited(cmd, seconds, log, cwd=ROOT):
    """Run one step in its own process group. Return its exit status, or None at the limit."""
    with log.open("wb") as out:
        proc = subprocess.Popen(list(map(str,cmd)),cwd=cwd,stdout=out,stderr=subprocess.STDOUT,start_new_session=True)
        try:
            return proc.wait(seconds)
        except subprocess.TimeoutExpired:
            return None
        finally:
            # Also stops Lean processes left behind by a failed step.
            try: os.killpg(proc.pid,signal.SIGKILL)
            except ProcessLookupError: pass
            proc.wait()


def z3_version():
    """Both arms propose loop measures with Z3. Without it they would be weaker, and nothing would say so."""
    try: return version("z3-solver")
    except PackageNotFoundError: sys.exit("score_wide: install z3-solver first")


def scope(certificate):
    return "none" if certificate in ("","none") else "restricted" if certificate.startswith("restricted") else "unrestricted"


def arms(row, results):
    """One line per arm from the paired result of one function and one seed."""
    clean, n = int(results["evaluated"])+int(results["undecided"]), int(results["evaluated"])
    def line(certificate, admitted, path_rate, reached, fixed, any_list, fixed_rate, any_rate, **more):
        cert = "" if certificate in ("","none") else certificate
        status = ("error" if results["status"] == "error" else "no clean run" if not clean else "no certificate" if not cert else
                  "evaluation limit" if not n else "measured")
        return dict(project=row["project"],symbol=row["symbol"],seed=results["seed"],status=status,certificate=cert,scope=scope(cert),
                    clean=clean,evaluated=n,undecided=clean-n,admitted=admitted,rate=round(admitted/n,4) if n else "",paths=results["paths"],
                    paths_admitted=reached,path_rate=path_rate,fixed_lists=fixed,
                    fixed_lists_path_rate=fixed_rate,any_list=any_list,any_list_path_rate=any_rate,controls=results["controls"],
                    controls_undecided=results["controls_undecided"],elf_sha256=results["elf_sha256"],**more)
    r = {k:(int(v) if k in ("prior_admitted","prior_observable","published","admitted") else v) for k,v in results.items()}
    # The exported domain of an adaptive certificate has fixed lists, that of a joined one allows any list.
    base = line(r["prior"],r["prior_admitted"],r["prior_path_rate"],r["prior_paths"],r["prior_admitted"],r["prior_observable"],
                r["prior_path_rate"],r["observable_path_rate"],controls_admitted=r["prior_controls_admitted"],seconds=r["baseline_s"],
                certificate_sha256=r["prior_sha256"],reason=r["baseline_reason"] or (r["reason"] if r["status"] == "error" else ""))
    # Without a joined module the adaptive certificate still stands.
    wide = line(r["joined"] or r["prior"],r["admitted"],r["joined_path_rate"],r["joined_paths"],r["published"],r["admitted"],
                r["published_path_rate"],r["joined_path_rate"],controls_admitted=r["controls_admitted"],seconds=r["build_s"],
                certificate_sha256=r["joined_sha256"] or r["prior_sha256"],reason=r["reason"],lost=r["lost"],arms=r["arms"],
                arms_without_refusals=r["closed_arms"],loop_may_not_repeat=r["zero_measure"],training_covered=r["trained"])
    return base, wide


def blank(row, seed, reason, module):
    """A result for a function whose scoring failed. It is reported, not dropped."""
    import joined
    prior = joined.short(json.loads(module.with_suffix(".json").read_text())["certificate"]) if module.exists() else ""
    return {**dict.fromkeys(joined.COLUMNS,""),"project":row["project"],"symbol":row["symbol"],"status":"error","seed":seed,
            "prior":prior,**dict.fromkeys(("evaluated","undecided","prior_admitted","prior_observable","published","admitted","lost","paths","prior_paths",
                             "joined_paths","controls","controls_undecided",
                                           "prior_controls_admitted","controls_admitted"),0),"reason":reason}


def tail(log):
    lines = log.read_text(errors="replace").strip().splitlines() if log.exists() else []
    return lines[-1][-200:] if lines else ""


class Run:
    def __init__(self, a):
        self.a, self.out = a, a.output.resolve()
        self.manifest = HERE/(a.set+".jsonl")
        self.rows = [json.loads(x) for x in self.manifest.read_text().splitlines() if x.strip()]
        self.base, self.wide, self.logs = (self.out/x for x in ("baseline","candidate","logs"))
        self.tree = self.out/("tree-"+BASELINE)

    def settings(self):
        git = lambda *x: subprocess.check_output(["git",*x],cwd=ROOT,text=True).strip()
        return dict(set=self.a.set,manifest_sha256=digest(self.manifest),functions=len(self.rows),baseline=git("rev-parse",BASELINE+"^{commit}"),
                    candidate=git("rev-parse","HEAD"),changed=git("status","--porcelain","--",*CODE).splitlines(),
                    lean=(ROOT/"lean-toolchain").read_text().strip(),limits=LIMITS,hard=HARD,z3=z3_version(),
                    rebuilt=self.a.rebuilt,development=self.a.development)

    def prepare(self):
        for folder in (self.base,self.wide,self.logs): folder.mkdir(parents=True,exist_ok=True)
        now, saved = self.settings(), self.out/"run.json"
        if now["changed"] and not self.a.development:
            sys.exit("score_wide: commit these files first: "+", ".join(now["changed"]))
        if saved.exists():
            before = json.loads(saved.read_text())
            if before != now and not self.a.development:
                sys.exit("score_wide: this folder was started with other settings: "+
                         ", ".join(k for k in now if before.get(k) != now[k]))
        saved.write_text(json.dumps(now,indent=1)+"\n")
        wrong = self.wrong_images(self.a.shard)
        if wrong and not self.a.rebuilt:
            sys.exit(f"score_wide: {len(wrong)} images are missing or differ from the manifest: "+", ".join(wrong[:8]))
        if not (self.tree/"ready").exists():
            shutil.rmtree(self.tree,ignore_errors=True)
            self.tree.mkdir()
            pack = subprocess.run(["git","archive",BASELINE],cwd=ROOT,check=True,capture_output=True).stdout
            subprocess.run(["tar","x"],cwd=self.tree,input=pack,check=True)
            if (ROOT/".lake").exists():
                shutil.copytree(ROOT/".lake",self.tree/".lake",symlinks=True)  # Lake rebuilds what differs
            subprocess.run(["lake","build"],cwd=self.tree,check=True,stdout=subprocess.DEVNULL)
            (self.tree/"ready").touch()
        subprocess.run(["lake","build","RV2Lean","RV2Lean.Joined","RV2Lean.Counted","RV2Lean.Repeat"],cwd=ROOT,check=True,stdout=subprocess.DEVNULL)

    def wrong_images(self, shard):
        """Images of this shard that are missing or differ. A shard builds no others."""
        i, n = shard
        return [r["symbol"] for r in self.rows[i-1::n] if not self.elf(r).exists() or digest(self.elf(r)) != r["sha256"]]

    def elf(self, row):
        return HERE/"build"/row["project"]/"images"/(row["symbol"]+".elf")

    def baseline(self, row):
        """The adaptive certificate of the pinned commit, and how it ended."""
        n = name(row)
        saved = self.base/(n+".status.json")
        if saved.exists():
            return json.loads(saved.read_text())
        module, log, start = self.base/(n+".lean"), self.logs/(n+".baseline.log"), time.monotonic()
        module.unlink(missing_ok=True)
        code = limited([self.tree/"bin/rv2lean",self.elf(row),module,"--symbol",row["symbol"],"--adaptive","--witnessed",
                        "--adaptive-seconds",LIMITS["adaptive_seconds"],"--report",self.base/(n+".json")],HARD["baseline"],log,self.tree)
        if code != 0: module.unlink(missing_ok=True)
        result = dict(exit=code,seconds=round(time.monotonic()-start,1),
                      reason="" if code == 0 else "time limit" if code is None else tail(log) or f"exit {code}")
        if code == 0 and not module.exists(): result["reason"] = "no module written"
        saved.write_text(json.dumps(result)+"\n")
        return result

    def function(self, row):
        n = name(row)
        saved, report = self.wide/(n+".score.json"), self.wide/(n+".json")
        if saved.exists():
            if not (self.a.retry and any(r["status"] == "error" for r in json.loads(saved.read_text()))):
                return
            saved.unlink()
        start = time.monotonic()
        before = self.baseline(row)
        step = lambda what: limited([sys.executable,HERE/"score_wide.py",self.a.set,"--output",self.out,"--step",what,"--symbol",row["symbol"],
                                     "--project",row["project"],"--train",LIMITS["train"],"--seeds",",".join(map(str,LIMITS["seed"]))],HARD[what],self.logs/f"{n}.{what}.log")
        if not report.exists():
            code = step("build")
            if not report.exists():
                (self.wide/(n+"Wide.lean")).unlink(missing_ok=True)
                report.write_text(json.dumps(dict(error="time limit" if code is None else tail(self.logs/(n+".build.log")) or f"exit {code}",
                                                  build_s=round(time.monotonic()-start-before["seconds"],1)))+"\n")
        code = step("score")
        part = self.wide/(n+".part.json")
        if code == 0 and part.exists():
            results = json.loads(part.read_text())
        else:
            results = [blank(row,s,"time limit" if code is None else tail(self.logs/(n+".score.log")) or f"exit {code}",self.base/(n+".lean")) for s in LIMITS["seed"]]
        for r in results:
            r.update(baseline_s=before["seconds"],baseline_reason=before["reason"])
        saved.write_text(json.dumps(results)+"\n")
        part.unlink(missing_ok=True)
        print(row["project"],row["symbol"],results[0]["status"],results[0]["prior"] or "none","->",results[0]["joined"] or "unchanged",
              *(f"{r['prior_admitted']}->{r['admitted']}/{r['evaluated']}" for r in results),flush=True)

    def killed(self, row):
        """Whether the machine, and not a limit, ended some step of this function."""
        n = name(row)
        saved = (self.base/(n+".status.json"),self.wide/(n+".json"),self.wide/(n+".score.json"))
        return any(KILLED.search(p.read_text()) for p in saved if p.exists())

    def again(self, row):
        """Run such a function once more, keeping the first files. Limits are results and are not repeated."""
        n = name(row)
        first = self.out/"first"/n
        if first.exists() or not self.killed(row): return
        for folder in (self.base,self.wide,self.logs):
            (first/folder.name).mkdir(parents=True)
            for path in folder.glob(n+"*"): path.rename(first/folder.name/path.name)
        print("again:",row["project"],row["symbol"],flush=True)
        self.function(row)

    def step(self):
        """One function in its own process, so that a hard limit can end it."""
        import joined
        row = next(r for r in self.rows if (r["project"],r["symbol"]) == (self.a.project,self.a.symbol))
        a = SimpleNamespace(folder=self.base,output_folder=self.wide,**{k:v for k,v in LIMITS.items() if k != "adaptive_seconds"})
        if self.a.step == "build":
            joined.make(row,a)
        else:
            (self.wide/(name(row)+".part.json")).write_text(json.dumps(joined.case(row,a))+"\n")

    def tables(self):
        """Write one table per arm, name every function that is not measured, and check the totals."""
        both, missing = ([],[]), []
        for row in self.rows:
            saved = self.wide/(name(row)+".score.json")
            results = json.loads(saved.read_text()) if saved.exists() else []
            if [r["seed"] for r in results] != LIMITS["seed"]:
                missing.append(row)
                continue
            for r in results:
                for table,line in zip(both,arms(row,r)): table.append(line)
        for path,table,columns in zip(("baseline.csv","candidate.csv"),both,(ARM,ARM+EXTRA)):
            with (self.out/path).open("w",newline="") as f:
                w = csv.DictWriter(f,columns,lineterminator="\n")
                w.writeheader()
                w.writerows(table)
        text, problems = report(*both)
        problems = [f"not run: {r['project']} {r['symbol']}" for r in missing]+problems
        wanted = len(self.rows)*len(LIMITS["seed"])
        if not missing and any(len(t) != wanted for t in both): problems.append("a table has the wrong number of rows")
        if (self.a.rebuilt or self.a.development): text = "Development run: images or code may differ from the recorded ones.\n"+text
        print(text+f"\n\nSet {self.a.set}: {len(self.rows)} functions, {len(missing)} not run.")
        print("\n".join(["Problems:",*("  "+p for p in problems)]) if problems else "Every function has a result in both arms.")
        return not problems

    def main(self):
        if self.a.step:
            self.step()
            return True
        if not self.a.tables:
            self.prepare()
            i, n = self.a.shard
            mine = self.rows[i-1::n]
            print(f"{len(mine)} of {len(self.rows)} functions in shard {i}/{n}",flush=True)
            with ThreadPoolExecutor(self.a.jobs) as pool:
                list(pool.map(self.function,mine))
            if self.a.rerun_killed:
                for row in mine: self.again(row)
            if any(not (self.wide/(name(r)+".score.json")).exists() for r in self.rows):
                print(f"shard {i}/{n} is complete. Run the other shards, then --tables")
                return True
        return self.tables()


def spread(pairs, draws=10000):
    """Percentile interval for the share of the uncovered part that was removed, resampling functions."""
    r, found = random.Random(0), []
    for _ in range(draws):
        part = r.choices(pairs,k=len(pairs))
        left = sum(1-x for x,_ in part)
        if left: found.append(sum(y-x for x,y in part)/left)
    found.sort()
    return (found[len(found)//40],found[-len(found)//40-1]) if found else (0,0)


def report(baseline, candidate):
    """Totals for both arms, and every reason not to trust them."""
    lines, problems = [], []
    for seed in LIMITS["seed"]:
        b, c = ({(r["project"],r["symbol"]):r for r in t if int(r["seed"]) == seed} for t in (baseline,candidate))
        lines.append(f"\nSeed {seed}")
        for label,t in (("adaptive",b),("joined",c)):
            kinds = Counter(r["scope"] for r in t.values())
            loops = sum(bool(int(r.get("loop_may_not_repeat") or 0)) for r in t.values())
            # A joined theorem has no contract for an unknown callee, so nothing is conditional.
            lines.append(f"  {label}: closed {kinds['unrestricted']+kinds['restricted']} of {len(t)}; without refusals {kinds['unrestricted']}"
                         +(f" (in {loops} a loop may not repeat)" if loops else "")+
                         f"; restricted {kinds['restricted']}; conditional 0; none {kinds['none']}")
            lines.append("    status: "+", ".join(f"{s} {n}" for s,n in Counter(r["status"] for r in t.values()).most_common()))
        for title,keep in (("functions with an adaptive certificate",lambda k: b[k]["scope"] != "none"),("all functions with a clean run",lambda k: True)):
            keys = [k for k in b if int(b[k]["evaluated"]) and keep(k)]
            if not keys: continue
            mean = lambda t,f: 100*sum(float(f(t[k])) for k in keys)/len(keys)
            part = lambda column: lambda r: int(r[column])/int(r["evaluated"])
            pairs = [(part("admitted")(b[k]),part("admitted")(c[k])) for k in keys]
            left = sum(1-x for x,_ in pairs)
            removed = sum(y-x for x,y in pairs)/left if left else 0
            lo, hi = spread(pairs)
            lines += [f"  {title}: {len(keys)}",
                      f"    inputs covered {mean(b,part('admitted')):.1f}% -> {mean(c,part('admitted')):.1f}%; with fixed lists only {mean(c,part('fixed_lists')):.1f}%; "
                      f"adaptive with any list {mean(b,part('any_list')):.1f}%",
                      f"    uncovered share removed {100*removed:.1f}% (resampled functions: {100*lo:.0f}% to {100*hi:.0f}%)",
                      f"    by path {mean(b,lambda r:r['path_rate']):.1f}% -> {mean(c,lambda r:r['path_rate']):.1f}%",
                      f"    complete {sum(x == 1 for x,_ in pairs)} -> {sum(y == 1 for _,y in pairs)}; below half {sum(x < .5 for x,_ in pairs)} -> {sum(y < .5 for _,y in pairs)}"]
            if title.startswith("all"):
                for project in sorted({k[0] for k in keys}):
                    own = [k for k in keys if k[0] == project]
                    share = lambda t: 100*sum(part("admitted")(t[k]) for k in own)/len(own)
                    lines.append(f"      {project}: {len(own)} functions, {share(b):.1f}% -> {share(c):.1f}%")
        for k in c:
            if c[k]["status"] != "measured" or int(c[k]["undecided"]):
                lines.append(f"  not fully measured: {' '.join(k)}: {c[k]['status']}, {c[k]['evaluated']} of {c[k]['clean']} decided"+(f" ({c[k]['reason']})" if c[k]["reason"] else ""))
        for t in (b,c):
            for k,r in t.items():
                if int(r["controls_admitted"]): problems.append(f"seed {seed}: {' '.join(k)} admits a faulting or null-transfer state")
                if r["status"] == "error": problems.append(f"seed {seed}: {' '.join(k)} ended in an error: {r['reason']}")
        problems += [f"seed {seed}: {' '.join(k)} lost {r['lost']} states" for k,r in c.items() if int(r["lost"] or 0)]
        lines.append(f"  controls decided {sum(int(r['controls']) for r in c.values())}, not decided {sum(int(r['controls_undecided']) for r in c.values())}, "
                     f"admitted {sum(int(r['controls_admitted']) for r in c.values())}; states lost {sum(int(r['lost'] or 0) for r in c.values())}")
    # An error appears in both arms.
    return "\n".join(lines), list(dict.fromkeys(problems))


def shard(text):
    i, n = map(int,text.split("/"))
    if not 1 <= i <= n: raise argparse.ArgumentTypeError("expected I/N with 1 <= I <= N")
    return i, n


def seeds(text):
    found = [int(x) for x in text.split(",")]
    if len(set(found)) != len(found) or min(found) < 0: raise argparse.ArgumentTypeError("expected different numbers, like 0,1")
    return found


def main():
    p = argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("set",help="name of a manifest, without .jsonl")
    p.add_argument("--output",type=Path,help="folder for certificates, logs and tables")
    p.add_argument("--shard",type=shard,default=(1,1),metavar="I/N")
    p.add_argument("--jobs",type=int,default=2,help="allow about 4 GB for each")
    p.add_argument("--tables",action="store_true",help="only write and check the tables")
    p.add_argument("--read",type=Path,metavar="PREFIX",help="only recompute the totals from PREFIX-baseline.csv and PREFIX-candidate.csv")
    p.add_argument("--retry",action="store_true",help="score functions that ended in an error once more")
    p.add_argument("--rebuilt",action="store_true",help="allow images that differ from the manifest. For disclosed sets only")
    p.add_argument("--development",action="store_true",help="allow uncommitted code or a changed commit. For disclosed sets only")
    p.add_argument("--train",type=int,default=LIMITS["train"],help="training seed")
    p.add_argument("--seeds",type=seeds,default=LIMITS["seed"],metavar="A,B",help="scoring seeds, the primary one first")
    p.add_argument("--rerun-killed",action="store_true",help="run functions whose process was killed by the machine once more, alone. Time limits stand")
    for hidden in ("--step","--symbol","--project"): p.add_argument(hidden,help=argparse.SUPPRESS)
    sys.path.insert(0,str(HERE))
    a = p.parse_args()
    if a.train in a.seeds: p.error("training and scoring seeds must differ")
    LIMITS.update(train=a.train,seed=a.seeds)
    if a.read:
        both = [list(csv.DictReader(io.StringIO(Path(f"{a.read}-{arm}.csv").read_text()))) for arm in ("baseline","candidate")]
        text, problems = report(*both)
        print(text+"".join("\nproblem: "+x for x in problems))
        sys.exit(1 if problems else 0)
    if not a.output: p.error("--output is required")
    sys.exit(0 if Run(a).main() else 1)


if __name__ == "__main__":
    main()
