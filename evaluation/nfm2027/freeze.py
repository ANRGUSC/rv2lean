#!/usr/bin/env python3
"""Recompute every count of the NFM 2027 evaluation from committed records.

    freeze.py            write manifest.json for the current commit
    freeze.py --check    fail unless manifest.json matches the records and Git

Standard library only. No Lean, compiler or firmware is needed. Records are
read from the checkout and must equal the files at the source commit. Documents
and proof sources are read from that commit, so later edits cannot move the
freeze. REPRODUCE.md explains how to use and extend it.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import csv
from fnmatch import fnmatchcase
import hashlib
import io
import json
from math import fsum
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OWN = "evaluation/nfm2027/"
MANIFEST, STATEMENTS = OWN + "manifest.json", OWN + "statements.json"
FIRMWARE, AUDIT = OWN + "firmware-evidence.json", OWN + "proof-audit.json"
CORPUS = "benchmarks/corpus/"
TASMOTA = "benchmarks/firmware-c3/Tasmota.md"
RELEASE = "v0.3.0"
RELEASE_EVIDENCE = "benchmarks/firmware-c3/development-evidence.json"
UNSEEN_COMMIT = "362e0dc2bd951a7818cc9193ae0196e60e4d0ee1"
ROLES = {
    "development": "used to build or tune the tool, or tuned on after its results were seen",
    "held out at first run": "fixed before the tool's first run on it, and this is that first run",
    "disclosed later": "a later run on a cohort whose earlier results were already known",
    "unseen": "projects never used before, with a protocol and pass mark pushed before the run",
}
COLUMNS = {
    "closed": "RV2Lean closed summary: Lean checked a return for every input in a generated domain. "
              "It equals the next two columns together",
    "closed_without_refusals": "closed with no explicitly blocked path. Entry conditions still apply",
    "restricted": "closed, with at least one explicitly blocked path",
    "conditional": "proved only under an assumed callback contract. Never counted as closed",
    "unresolved": "everything else in the denominator, failures and timeouts included",
}


class Mismatch(ValueError):
    pass


def require(ok, why: str) -> None:
    if not ok:
        raise Mismatch(why)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


CACHE: dict = {}  # commits are immutable, so their files can be kept


class Source:
    """Files of one checkout, tied to one commit of its repository."""

    def __init__(self, root: Path, commit: str, repo: Path | None = None):
        self.root, self.repo = Path(root), Path(repo or root)
        self.commit = self.git("rev-parse", "--verify", "--quiet", commit + "^{commit}").decode().strip()
        self.records: dict[str, bytes] = {}
        self.blobs, self.trees = CACHE.setdefault(str(self.repo.resolve()), ({}, {}))
        if self.commit not in self.trees:
            self.load(self.commit)

    def git(self, *args: str) -> bytes:
        r = subprocess.run(["git", "-C", str(self.repo), *args], capture_output=True)
        if r.returncode:
            raise Mismatch(f"git {' '.join(args)} failed. The check needs a clone that holds the "
                           f"source commit, the {RELEASE} tag and {UNSEEN_COMMIT[:7]}. {r.stderr.decode().strip()}")
        return r.stdout

    def at(self, path: str, commit: str | None = None) -> bytes:
        commit = commit or self.commit
        if (commit, path) not in self.blobs:
            self.blobs[commit, path] = self.git("show", f"{commit}:{path}")
        return self.blobs[commit, path]

    def load(self, commit: str) -> None:
        """Read the whole commit at once. One process per file would take minutes in the tests."""
        paths = self.git("ls-tree", "-r", "-z", "--name-only", commit).decode().rstrip("\0").split("\0")
        r = subprocess.run(["git", "-C", str(self.repo), "cat-file", "--batch"], check=True, capture_output=True,
                           input="".join(f"{commit}:{p}\n" for p in paths).encode())
        data, at = r.stdout, 0
        for p in paths:
            end = data.index(b"\n", at)
            size = int(data[at:end].split()[2])
            self.blobs[commit, p] = data[end + 1:end + 1 + size]
            at = end + size + 2
        self.trees[commit] = paths

    def tree(self) -> list[str]:
        return self.trees[self.commit]

    def record(self, path: str) -> bytes:
        """A result file. The checkout must hold exactly the committed bytes."""
        if path not in self.records:
            file = self.root / path
            require(file.is_file(), f"missing record {path}")
            data = file.read_bytes()
            if not path.startswith(OWN):
                require(data == self.at(path), f"{path} differs from the source commit")
            self.records[path] = data
        return self.records[path]

    def table(self, name: str) -> list[dict]:
        return list(csv.DictReader(io.StringIO(self.record(CORPUS + name).decode())))

    def json(self, path: str):
        return json.loads(self.record(path))


def key(row: dict) -> tuple[str, str]:
    return row["project"], row["symbol"]


# Input lists

def input_list(s: Source, name: str) -> tuple[dict, dict]:
    path = CORPUS + name + ".jsonl"
    data = s.record(path)
    rows = [json.loads(line) for line in data.splitlines()]
    index = {key(r): r for r in rows}
    require(len(index) == len(rows), f"repeated function in {path}")
    return index, {"file": path, "sha256": digest(data), "denominator": len(rows),
                   "projects": dict(sorted(Counter(p for p, _ in index).items()))}


def separate(lists: dict[str, dict]) -> dict:
    """No project, symbol or code body may occur in two function cohorts."""
    names, checked = list(lists), 0
    for i, a in enumerate(names):
        for b in names[i + 1:]:
            for field in ("project", "symbol", "obj", "code", "sha256"):
                shared = {r[field] for r in lists[a].values()} & {r[field] for r in lists[b].values()}
                require(not shared, f"{a} and {b} share a {field}")
            checked += 1
    return {"pairs_checked": checked, "shared_projects_symbols_or_code": 0}


# Counts. A class is 2 without refusals, 1 with them, "conditional" otherwise.

def proof_class(row: dict) -> int:
    restricted = row["method"].startswith("restricted-")
    cuts = row.get("cuts") or row.get("blocked")
    if cuts:
        require(restricted == bool(int(cuts)), f"refusal count disagrees with method for {key(row)}")
    require(row["method"], f"closed result without a method for {key(row)}")
    return 1 if restricted else 2


def closed_rows(rows: list[dict]) -> dict:
    best: dict = {}
    for r in rows:
        if r["status"] == "total" and r.get("winner", "1") == "1":
            require(re.fullmatch("[0-9a-f]{64}", r.get("digest") or r.get("proof_sha256") or ""),
                    f"closed result without a proof hash for {key(r)}")
            best[key(r)] = max(best.get(key(r), 0), proof_class(r))
    return best


def counts(cohort, classes: dict, *, conditional: bool, why: str = "") -> dict:
    """Separate columns. None means not measured, which is never zero."""
    require(set(classes) <= set(cohort), "result outside the cohort")
    n = Counter(classes.values())
    require(set(n) <= {1, 2, "conditional"}, "unknown result class")
    require(conditional or not n["conditional"], "undeclared conditional result")
    result = {"closed": n[1] + n[2], "closed_without_refusals": n[2], "restricted": n[1],
              "conditional": n["conditional"] if conditional else None,
              "unresolved": len(cohort) - len(classes)}
    if not conditional:
        result["not_measured"] = {"conditional": why or "no callback pass in this run, so any such function is unresolved"}
    return result


def total_only(cohort, rows: list[dict], field: str) -> dict:
    require(len(rows) == len(cohort) and {key(r) for r in rows} == set(cohort), "wrong cohort in first-run table")
    closed = sum(r[field] == "total" for r in rows)
    why = "this run recorded total summaries only"
    return {"closed": closed, "closed_without_refusals": None, "restricted": None, "conditional": None,
            "unresolved": len(cohort) - closed,
            "not_measured": {k: why for k in ("closed_without_refusals", "restricted", "conditional")}}


def domains(s: Source, file: str, cohort) -> dict:
    rows = s.table(file)
    require(len(rows) == len(cohort) and {key(r) for r in rows} == set(cohort), f"wrong cohort in {file}")
    return {key(r): proof_class(r) for r in rows if r["method"]}


def staged(s: Source, cohort, arms: list[str], callbacks: str) -> tuple[dict, dict, str]:
    """Each arm must attempt exactly the misses of the arms before it."""
    classes, passes, revisions = {}, {}, set()
    for arm in arms:
        rows, pending = s.table(arm + ".csv"), set(cohort) - set(classes)
        require({key(r) for r in rows} == pending, f"{arm} did not attempt exactly the earlier misses")
        wins = Counter(key(r) for r in rows if r["winner"] == "1")
        new = closed_rows(rows)
        require(set(wins) == set(new) and set(wins.values()) <= {1}, f"inconsistent winners in {arm}")
        classes.update(new)
        pool = s.json(CORPUS + arm + "-pool.json")
        require(pool["cases"] == len(pending), f"wrong pool size for {arm}")
        revisions.add(pool["revision"])
        passes[arm] = {"attempted": len(pending), "new_closed": len(new), "seconds_per_function": pool["seconds"]}
    require(len(revisions) == 1, "the arms used different revisions")
    # A callback pass may also list a function that a later arm closed.
    rows = [r for r in s.table(callbacks + ".csv") if key(r) in set(cohort) - set(classes)]
    found = {key(r): "conditional" for r in rows if r["status"] == "conditional"}
    passes[callbacks] = {"attempted": len({key(r) for r in rows}), "new_conditional": len(found)}
    return {**classes, **found}, passes, revisions.pop()


def linked_callers(s: Source, file: str, expected: set) -> dict:
    rows = s.table(file)
    require({key(r) for r in rows} == expected and len(rows) == len(expected)
            and all(r["status"] == "linked" for r in rows), f"{file} does not cover the conditional callers")
    return {"file": CORPUS + file, "conditional_callers_with_a_checked_example_provider": len(rows)}


UNION = ("adaptive", "late", "memory", "frontier", "speed-after", "speed-recovery", "speed-large",
         "speed-precision", "speed-forward", "speed-final")


def development_union(s: Source, cohort) -> dict:
    classes: dict = {}
    for name in UNION:
        for k, v in closed_rows(s.table(name + ".csv")).items():
            classes[k] = max(classes.get(k, 0), v)
    rows = s.table("composition.csv")
    require({key(r) for r in rows} == set(cohort) - set(classes), "composition study has the wrong cohort")
    for r in rows:
        require(re.fullmatch("[0-9a-f]{64}", r["proof_sha256"]), "composition result without a proof hash")
        if r["status"] == "closed":
            classes[key(r)] = 1 if int(r["cuts"]) else 2
        elif r["status"] == "linked":
            classes[key(r)] = "conditional"
    return classes


# Input coverage

def quote(s: Source, file: str, text: str) -> dict:
    found = [i for i, line in enumerate(s.at(file).decode().splitlines(), 1) if text in line]
    require(len(found) == 1, f"{file} has {len(found)} lines with {text!r}")
    return {"file": file, "line": found[0], "quote": text}


def constant(s: Source, file: str, pattern: str) -> str:
    found = {m for m in re.findall(pattern, s.at(file).decode())}
    require(len(found) == 1, f"{file} does not fix one value for {pattern}")
    return found.pop()


def share(value: float) -> float:
    return round(value, 6)


def coverage(s: Source, cohort, label: str) -> tuple[dict, dict]:
    guided, seeds, classes = s.table(f"workload-{label}.csv"), {}, {}
    require({key(r) for r in guided} <= set(cohort), "guided result outside the cohort")
    for seed, file in (("0", f"admission-{label}.csv"), ("1", f"admission-{label}-seed1.csv")):
        audit = {key(r): r for r in s.table(file)}
        require(set(audit) == set(cohort) and len(s.table(file)) == len(cohort), f"wrong cohort in {file}")
        extra = {key(r): r for r in guided if r["seed"] == seed}
        rows = []
        for k, r in audit.items():
            if r["status"] != "measured":
                continue
            n = int(r["evaluated"])
            require(n > 0 and abs(int(r["admitted"]) / n - float(r["rate"])) <= 5.01e-5,
                    f"rate and counts disagree for {k} in {file}")  # rates are printed with four decimals
            before, path_before = int(r["admitted"]) / n, float(r["path_rate"])
            after, path_after = before, path_before
            if k in extra:
                x = extra[k]
                n = int(x["evaluated"])
                if not n:
                    continue
                before, after = int(x["prior_admitted"]) / n, int(x["either"]) / n
                path_before, path_after = float(x["prior_path_rate"]), float(x["either_path_rate"])
                require(before <= after <= 1, f"coverage fell for {k}")
            rows.append((k, r["certificate"].startswith("restricted-"), before, after, path_before, path_after))

        def part(selected: list) -> dict:
            n = len(selected)
            if not n:
                return {"functions": 0}
            a, b, c, d = (fsum(r[i] for r in selected) / n for i in (2, 3, 4, 5))
            return {"functions": n, "mean_inputs_covered": share(a), "with_guided_certificates": share(b),
                    "uncovered_share_removed": share((b - a) / (1 - a)) if a < 1 else None,
                    "path_weighted": share(c), "path_weighted_with_guided": share(d),
                    "fully_covered": [sum(r[2] == 1 for r in selected), sum(r[3] == 1 for r in selected)],
                    "below_half": [sum(r[2] < .5 for r in selected), sum(r[3] < .5 for r in selected)],
                    "none_covered": [sum(not r[2] for r in selected), sum(not r[3] for r in selected)]}

        controls = {"faulting_or_null_transfer_states": sum(int(r[c] or 0) for r in audit.values()
                                                          for c in ("fault_controls", "null_controls")),
                    "admitted": sum(int(r["controls_admitted"] or 0) for r in audit.values())}
        require(not controls["admitted"], f"a certificate admitted a faulting state in {file}")
        seeds[seed] = {"file": CORPUS + file, "all": part(rows),
                       "closed_without_refusals": part([r for r in rows if not r[1]]),
                       "restricted": part([r for r in rows if r[1]]),
                       "projects": {p: part([r for r in rows if r[0][0] == p]) for p in sorted({k[0] for k in cohort})},
                       "not_measured": dict(sorted(Counter(r["status"] for r in audit.values()
                                                           if r["status"] != "measured").items())),
                       "controls": controls}
        certificates = {k: 1 if r["certificate"].startswith("restricted-") else 2
                        for k, r in audit.items() if r["certificate"]}
        require(not classes or classes == certificates, "the two seeds used different certificates")
        classes = certificates
    built = {key(r) for r in guided if r["status"] == "checked"}
    tool = "tools/workload.py", "tools/admission.py"
    result = {"metric": "share of sampled clean inputs that the certificate's entry conditions admit, "
                        "averaged over measured functions",
              "samples_per_function": int(constant(s, tool[1], r"def audit\(.*samples=(\d+)")),
              "training_seed": int(constant(s, tool[0], r'"--seed",type=int,default=(\d+)')),
              "scoring_seeds": [int(k) for k in seeds], "guided_file": f"{CORPUS}workload-{label}.csv",
              "functions_with_a_guided_certificate": len(built),
              "of_these_without_an_adaptive_certificate": len(built - set(classes)), "seeds": seeds}
    return result, classes


MARKS = {"P1": ("uncovered share removed", .80), "P2": ("closed", .93), "P3": ("closed without refusals", .70),
         "P4": ("inputs covered, a missing certificate as zero", .90)}


def wide(s: Source, cohort, arm: str) -> dict:
    """One arm of the ten-project test. Both scoring seeds score the same certificates."""
    rows, seeds, classes = s.table(f"wide-r2-{arm}.csv"), {}, {}
    for seed in ("10", "11"):
        part = {key(r): r for r in rows if r["seed"] == seed}
        require(set(part) == set(cohort), f"wrong cohort in the {arm} table, seed {seed}")
        for k, r in part.items():
            require(r["scope"] in ("none", "restricted", "unrestricted"), f"unknown scope for {k}")
            require(r["scope"] == "none" or re.fullmatch("[0-9a-f]{64}", r["certificate_sha256"]),
                    f"closed result without a proof hash for {k}")
            require(not int(r["controls_admitted"] or 0) and not int(r.get("lost") or 0),
                    f"a certificate admitted a faulting state or lost an input for {k}")
        found = {k: 1 if r["scope"] == "restricted" else 2 for k, r in part.items() if r["scope"] != "none"}
        require(not classes or classes == found, "the two seeds used different certificates")
        classes, seeds[seed] = found, part
    require(len(rows) == 2 * len(cohort), f"extra rows in the {arm} table")
    return {"classes": classes, "seeds": seeds}


def ten_projects(s: Source, cohort) -> tuple[dict, dict, list]:
    """The marks as the frozen protocol defines them."""
    arms, marks = {a: wide(s, cohort, a) for a in ("baseline", "candidate")}, []
    old, new = arms["baseline"], arms["candidate"]
    require(all(new["classes"].get(k, 0) >= v for k, v in old["classes"].items()), "the candidate lost a function")
    seen, n = {}, len(cohort)
    for seed in ("10", "11"):
        a, b = old["seeds"][seed], new["seeds"][seed]
        rate = lambda r: int(r["admitted"]) / int(r["evaluated"]) if int(r["evaluated"]) else 0.0
        both = [k for k in cohort if a[k]["status"] == b[k]["status"] == "measured"]
        measurable = [k for k in cohort if int(b[k]["clean"]) and b[k]["status"] not in ("evaluation limit", "error")]
        before, after = (fsum(rate(t[k]) for k in both) / len(both) for t in (a, b))
        values = {"P1": (after - before) / (1 - before), "P2": len(new["classes"]) / n,
                  "P3": sum(v == 2 for v in new["classes"].values()) / n,
                  "P4": fsum(rate(b[k]) for k in measurable) / len(measurable)}
        incomplete = n - len(measurable) > .20 * n
        seen[seed] = {"functions_measured_with_a_certificate_in_both_arms": len(both), "mean_inputs_covered": [share(before), share(after)],
                      "measured_functions": len(measurable), "unmeasured_functions": n - len(measurable),
                      "states_not_decided": sum(int(r["controls_undecided"] or 0) for r in b.values())}
        for p, (what, mark) in MARKS.items():
            open_ = incomplete and p in ("P1", "P4")
            marks.append({"what": f"ten-project-300, {p} {what}, seed {seed}{', primary measure' if seed == '10' else ''}",
                          "measured": share(values[p]), "pass_mark": mark,
                          "source": quote(s, CORPUS + "R2-PROTOCOL.md", f"| **{p}** |"),
                          "met": None if open_ else values[p] >= mark,
                          **({"why_undecided": "more than 20% of the functions could not be measured"} if open_ else {})})
        marks.append({"what": f"ten-project-300, P5 unsafe states admitted or inputs lost, seed {seed}", "measured": 0,
                      "pass_mark": 0, "source": quote(s, CORPUS + "R2-PROTOCOL.md", "| **P5** |"), "met": True})  # wide() rejects anything else
    return arms, seen, marks


# Evaluations

def evaluation(name, role, record, outcome, *, coverage=None, **extra) -> dict:
    require(role in ROLES, "unknown role")
    return {"name": name, "role": role, "record": record, "counts": outcome, "input_coverage": coverage, **extra}


def function_cohorts(s: Source) -> tuple[list, dict, list]:
    names = {"development-800": "dev", "held-out-200": "test", "fresh-200": "fresh",
             "six-project-200": "blind", "unseen-200": "unseen", "ten-project-300": "r2"}
    keys, cohorts = {}, []
    lists = {}
    for name, file in names.items():
        keys[name], lists[name] = input_list(s, file)
    apart = separate(keys)

    def add(name, unit, evaluations):
        cohorts.append({"name": name, "unit": unit, "input_list": lists[name], "evaluations": evaluations})

    unit = "RV32IM C function in its own linked ELF"
    c = keys["development-800"]
    first, final = s.table("dev-results.csv"), s.table("speed-final.csv")
    seen, certificates = coverage(s, c, "dev")
    union = development_union(s, c)
    add("development-800", unit, [
        evaluation("first automatic version", "development", CORPUS + "RESULTS.md", total_only(c, first, "candidate"),
                   baseline_closed=total_only(c, first, "baseline")["closed"]),
        evaluation("adaptive budgets, one campaign", "development", CORPUS + "ADAPTIVE.md",
                   counts(c, closed_rows(s.table("adaptive.csv")), conditional=False)),
        evaluation("timed run with history hints", "development", CORPUS + "SPEED.md",
                   counts(c, closed_rows(final), conditional=False)),
        evaluation("best proof per function through the composition study", "development", CORPUS + "COMPOSITION.md",
                   counts(c, union, conditional=True), uses_supplied_layouts=True,
                   linked={"file": CORPUS + "composition.csv", "conditional_callers_with_a_checked_example_provider":
                           sum(r["status"] == "linked" for r in s.table("composition.csv"))}),
        evaluation("input coverage audit", "development", CORPUS + "ADMISSION.md",
                   counts(c, certificates, conditional=False), coverage=seen)])

    c = keys["held-out-200"]
    first = s.table("test-results.csv")
    replay, passes, revision = staged(s, c, ["heldout-15", "heldout-90", "heldout-600"], "heldout-callbacks")
    ordinary = {key(r) for arm in ("15", "90", "600") for r in s.table(f"heldout-{arm}.csv")
                if r["winner"] == "1" and r["method"] == "transform"}
    audit = {key(r): r["status"] == "inhabited" for r in s.table("heldout-inhabitation.csv")}
    retry = {key(r) for r in s.table("heldout-witness-retry.csv") if r["status"] == "inhabited"}
    require(set(audit) == ordinary, "the nonvacuity audit has the wrong cohort")
    empty = {k for k, ok in audit.items() if not ok} - retry
    add("held-out-200", unit, [
        evaluation("frozen first run", "held out at first run", CORPUS + "RESULTS.md",
                   total_only(c, first, "candidate"), baseline_closed=total_only(c, first, "baseline")["closed"]),
        evaluation("replay with the later tool", "disclosed later", CORPUS + "HELDOUT.md",
                   counts(c, replay, conditional=True), implementation=revision, passes=passes,
                   closed_with_nonvacuity_evidence=sum(v in (1, 2) and k not in empty for k, v in replay.items()),
                   linked=linked_callers(s, "replay-providers.csv", {k for k, v in replay.items() if v == "conditional"}))])

    c = keys["fresh-200"]
    add("fresh-200", unit, [evaluation("frozen two-stage run", "held out at first run", CORPUS + "DOMAINS.md",
                                      counts(c, domains(s, "fresh-domains.csv", c), conditional=False))])

    c = keys["six-project-200"]
    frozen, passes, revision = staged(s, c, ["blind-15", "blind-90", "blind-600"], "blind-callbacks")
    later = closed_rows(s.table("post-blind.csv"))
    require(set(later) <= set(c) - set(frozen), "later proofs overlap the frozen result")
    seen, certificates = coverage(s, c, "blind")
    add("six-project-200", unit, [
        evaluation("frozen prospective run", "held out at first run", CORPUS + "BLIND.md",
                   counts(c, frozen, conditional=True), implementation=revision, passes=passes,
                   unresolved_functions=["/".join(k) for k in sorted(set(c) - set(frozen))]),
        evaluation("with proofs found after disclosure", "development", CORPUS + "ADVANCES.md",
                   counts(c, {**frozen, **later}, conditional=True),
                   linked=linked_callers(s, "post-providers.csv", {k for k, v in frozen.items() if v == "conditional"})),
        evaluation("input coverage audit", "development", CORPUS + "ADMISSION.md",
                   counts(c, certificates, conditional=False), coverage=seen)])

    c = keys["unseen-200"]
    # The wide-unseen tables are a later development run, published after the test.
    for path in sorted(p for p in s.tree() if p.startswith(CORPUS) and "unseen" in p.lower() and "/wide-" not in p):
        require(s.at(path) == s.at(path, UNSEEN_COMMIT), f"{path} differs from the published test")
    seen, certificates = coverage(s, c, "unseen")
    add("unseen-200", unit, [
        evaluation("locked coverage test", "unseen", CORPUS + "UNSEEN-RESULTS.md",
                   counts(c, certificates, conditional=False), coverage=seen, records_first_published_at=UNSEEN_COMMIT,
                   note="Input coverage is the pre-set measure. The proof counts were not a pre-set measure.")])

    c = keys["ten-project-300"]
    arms, seen, marks = ten_projects(s, c)
    run = s.json(CORPUS + "wide-r2-run.json")
    require(run["manifest_sha256"] == lists["ten-project-300"]["sha256"] and not run["changed"],
            "the ten-project test used another input list or uncommitted code")
    for p in ("wide-r2-baseline.csv", "wide-r2-candidate.csv", "R2-PROTOCOL.md"):
        s.record(CORPUS + p)
    add("ten-project-300", unit, [
        evaluation("frozen test, earlier method as baseline", "unseen", CORPUS + "R2-RESULTS.md",
                   counts(c, arms["baseline"]["classes"], conditional=False), implementation=run["baseline"]),
        evaluation("frozen test, joined certificates", "unseen", CORPUS + "R2-RESULTS.md",
                   counts(c, arms["candidate"]["classes"], conditional=False), implementation=run["candidate"],
                   coverage={"metric": "share of sampled clean inputs that the entry conditions admit, averaged over functions",
                             "seeds": seen},
                   note="The only run that scored a function. An earlier start stopped before scoring.")])
    return cohorts, apart, marks


def status_cohorts(s: Source) -> list:
    """Two small suites without a refusal split. Layout use is its own column."""
    def table(path: str, statuses: Counter, layouts=None) -> dict:
        require(set(statuses) <= {"total", "guarded", "state-only", "rejected"}, f"unknown status in {path}")
        result = {"closed": statuses["total"], "closed_without_refusals": None, "restricted": None,
                  "conditional": None, "unresolved": statuses.total() - statuses["total"],
                  "not_measured": {k: "not recorded by this suite" for k in
                                   ("closed_without_refusals", "restricted", "conditional")},
                  "unresolved_by_outcome": {k: v for k, v in sorted(statuses.items()) if k != "total"}}
        if layouts is not None:
            result["closed_with_a_supplied_layout"] = layouts
        return result

    now, before = s.json("benchmarks/results.json"), s.json("benchmarks/baseline.json")
    require({k: v["sha256"] for k, v in now.items()} == {k: v["sha256"] for k, v in before.items()},
            "the probe runs used different images")
    probes = {"name": "compiler-probes-51", "unit": "one function per compiler (Clang, GCC, rustc)",
              "input_list": {"file": "benchmarks/results.json", "sha256": digest(s.record("benchmarks/results.json")),
                             "denominator": len(now)},
              "evaluations": [evaluation(name, "development", "benchmarks/README.md",
                                         table(path, Counter(v["status"] for v in data.values())))
                              for name, path, data in (("baseline", "benchmarks/baseline.json", before),
                                                       ("current", "benchmarks/results.json", now))]}
    files = ["benchmarks/esp32/results.json", "benchmarks/esp32/results-O2.json"]
    builds = [f for path in files for compiler in s.json(path).values() for f in compiler["functions"].values()]
    esp = {"name": "espressif-builds-60", "unit": "one function per compiler and optimization level",
           "input_list": {"files": {f: digest(s.record(f)) for f in files}, "denominator": len(builds)},
           "evaluations": [evaluation("current", "development", "benchmarks/esp32/README.md",
                                      table(files[0], Counter(f["status"] for f in builds),
                                            sum(bool(f.get("layout")) for f in builds)))]}
    return [probes, esp]


# Bundled proofs and firmware

def bundled(s: Source, audit: dict) -> dict:
    images = {}
    for folder in ("artifacts/", "artifacts/imc/"):
        for line in s.at(folder + "SHA256SUMS").decode().splitlines():
            sha, name = line.split()
            require(digest(s.at(folder + name)) == sha, f"{folder + name} does not match its checksum list")
            images[sha] = folder + name
    proved = {}
    for path in s.tree():
        if fnmatchcase(path, "Generated/*.lean"):
            text = s.at(path).decode()
            sha = re.search(r"ELF SHA-256 ([0-9a-f]{64})", text)[1]
            kinds = re.findall(r"^theorem (scalar_correct|array_correct|call_correct)\b", text, re.M)
            require(sha in images and len(kinds) == 1, f"{path} has no bundled image or no single result theorem")
            require(sha not in proved, "two modules for one image")
            proved[sha] = {"image": images[sha], "sha256": sha, "module": path, "result_theorem": kinds[0]}
    require(set(proved) == set(images), "a bundled image has no proof module")
    return {"images": len(images), "images_with_a_result_theorem": len(proved),
            "result_theorems": dict(sorted(Counter(v["result_theorem"] for v in proved.values()).items())),
            "library_theorems_audited": audit["library"]["theorems"],
            "library_audit_roots": "Audit.lean", "axioms": audit["library"]["axioms"],
            "note": "The theorem count includes declarations that Lean generates. It measures audit size, not coverage.",
            "modules": sorted(proved.values(), key=lambda v: v["module"])}


FIRMWARE_FILES = ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "requirements.txt", "vendor/SHA256SUMS",
                  "RV2Lean.lean", "tools/TasmotaOffProposer.lean", "tests/EmonBinary32Probe.lean",
                  "benchmarks/firmware-c3/FIRST_TOUCH.md", "benchmarks/firmware-c3/candidates.json",
                  "benchmarks/firmware-c3/config/emonwifi-energy-adapter.yaml")
FIRMWARE_GLOBS = ("RV2Lean/*.lean", "vendor/*.lean", "tools/*.py", "benchmarks/firmware-c3/*.lean",
                  "tests/test_firmware_*.py")


def firmware(s: Source, audit: dict) -> dict:
    record, old = s.json(FIRMWARE), json.loads(s.at(RELEASE_EVIDENCE, RELEASE))
    require(digest(s.at(RELEASE_EVIDENCE, RELEASE)) == digest(s.record(RELEASE_EVIDENCE)),
            f"the {RELEASE} firmware record was changed")
    expected = {p for p in s.tree() if p in FIRMWARE_FILES or any(fnmatchcase(p, g) for g in FIRMWARE_GLOBS)}
    require(set(record["sources"]) == expected, "the firmware record lists other sources than the source commit has")
    for path, sha in record["sources"].items():
        require(digest(s.at(path)) == sha, f"the firmware record was made with another {path}")
    require(audit["firmware"]["evidence_sha256"] == digest(s.record(FIRMWARE)),
            "the proof audit belongs to another firmware record")
    require(audit["firmware"]["modules"] == len(record["modules"]), "the audit and the record cover different modules")
    images = {n: {"elf_sha256": i["preflight"]["elf_sha256"], "app_sha256": i["preflight"]["app_sha256"]}
              for n, i in sorted(record["images"].items())}
    same = images == {n: {k: i["preflight"][k] for k in ("elf_sha256", "app_sha256")}
                      for n, i in sorted(old["images"].items())}
    require(same, f"the firmware images are not the ones used for {RELEASE}")
    claims = {k: {"verdict": v["status"], "scope": v["scope"], "theorems": v["theorems"]}
              for k, v in sorted(record["assessments"].items())}
    require(record["development"] == {k: v["verdict"] for k, v in claims.items()}, "the record contradicts itself")
    verdicts = Counter(v["verdict"] for v in claims.values())
    require(record["application_guarantees_closed"] == verdicts["closed"], "wrong number of closed guarantees")
    return {
        "protocol": "benchmarks/firmware-c3/FIRST_TOUCH.md",
        "record": {"file": FIRMWARE, "sha256": digest(s.record(FIRMWARE)), "sources": len(expected),
                   "modules": len(record["modules"]), "theorems_audited": audit["firmware"]["theorems"],
                   "tests_run": audit["firmware"]["tests"]},
        "images": images,
        "development": {"role": "development", "denominator": len(claims), "closed": verdicts["closed"],
                        "verdicts": dict(sorted(verdicts.items())), "claims": claims},
        "held_out": {"role": "held out", "denominator": len(record["held_out"]), "closed": 0,
                     "recorded_verdicts": dict(sorted(Counter(record["held_out"].values()).items())),
                     "recorded_verdicts_note": "The evaluator prints a fixed value here. The first touch below is not in it.",
                     "unopened_images": ["GW-H", "EM-H"],
                     "first_touch": {
                         "image": "TS-H", "checker": "TS-OFF only", "outcome": "rejected, no certificate transferred",
                         "source": quote(s, TASMOTA, "TS-H was compared once, on 2026-12-25, in [run 51691752540]"),
                         "unresolved": quote(s, TASMOTA, "TS-OFF and TS-PERSIST are both unresolved on TS-H.")}},
        "release_baseline": {"tag": RELEASE, "commit": s.git("rev-parse", RELEASE + "^{commit}").decode().strip(),
                             "file": RELEASE_EVIDENCE, "sha256": digest(s.record(RELEASE_EVIDENCE)),
                             "same_images": same, "sources": len(old["sources"]), "modules": len(old["modules"]),
                             "verdicts_changed_since": sorted(k for k in claims
                                                              if old["development"][k] != claims[k]["verdict"])}}


def misses(cohorts: list, fw: dict, marks: list, s: Source) -> list:
    by = {(c["name"], e["name"]): e for c in cohorts for e in c["evaluations"]}
    test = by["unseen-200", "locked coverage test"]["input_coverage"]["seeds"]
    mark = {"pass_mark": 0.5, "source": quote(s, CORPUS + "UNSEEN-PROTOCOL.md",
                                              "guided certificates remove at least half of the uncovered share.")}
    result = [{"what": f"unseen-200 coverage test, seed {k}{', primary measure' if k == '0' else ''}",
               "measured": v["all"]["uncovered_share_removed"], **mark,
               "met": v["all"]["uncovered_share_removed"] >= mark["pass_mark"]} for k, v in test.items()]
    result += marks
    frozen = by["six-project-200", "frozen prospective run"]
    probes = by["compiler-probes-51", "current"]["counts"]
    fresh = by["fresh-200", "frozen two-stage run"]["counts"]
    zero = {p: v["none_covered"][1] for p, v in test["0"]["projects"].items() if v.get("none_covered", [0, 0])[1]}
    dev = fw["development"]
    result += [
        {"what": "unseen-200 functions with no sampled input covered, seed 0, by project", "measured": zero},
        {"what": "six-project-200 functions unresolved at the frozen run", "measured": frozen["unresolved_functions"]},
        {"what": "fresh-200 functions without a closed summary", "measured": fresh["unresolved"]},
        {"what": "compiler probes not closed", "measured": probes["unresolved_by_outcome"]},
        {"what": "whole-application firmware guarantees closed", "measured": dev["closed"], "target": dev["denominator"],
         "source": quote(s, fw["protocol"], "A release qualification report requires 6/6 in each partition under the"),
         "met": dev["closed"] == dev["denominator"]},
        {"what": "firmware claims disproved in the model",
         "measured": [k for k, v in dev["claims"].items() if v["verdict"] == "disproved-in-model"]},
        {"what": "held-out firmware claims closed", "measured": fw["held_out"]["closed"],
         "target": fw["held_out"]["denominator"], "met": False},
        {"what": "held-out image TS-H, first touch by the frozen TS-OFF checker",
         "measured": fw["held_out"]["first_touch"]["outcome"], "source": fw["held_out"]["first_touch"]["source"]}]
    return result


def build(root: Path, commit: str, repo: Path | None = None) -> dict:
    s = Source(root, commit, repo)
    said, audit = s.json(STATEMENTS), s.json(AUDIT)
    cohorts, apart, marks = function_cohorts(s)
    cohorts += status_cohorts(s)
    fw = firmware(s, audit)
    tools = [{"name": t["name"], "role": t["role"], "version": constant(s, t["file"], t["pattern"]), "file": t["file"]}
             for t in said["tools"]]
    lean = next(t["version"] for t in tools if t["name"] == "lean")
    require(audit["lean"] == lean, "the proofs were audited with another Lean version")
    result = {
        "schema": 1, "venue": "NASA Formal Methods 2027",
        "source": {"commit": s.commit, "lean_toolchain": s.at("lean-toolchain").decode().strip()},
        "tools": tools, "roles": ROLES, "columns": COLUMNS,
        "rules": ["Cohorts, and evaluations of one cohort, are never added or averaged together.",
                  "null means not measured. It is not zero.",
                  "These are RV2Lean's own measures. They fill no measure of the CC2Lean scorecard."],
        "cohorts": cohorts, "cohort_separation": apart, "bundled_proofs": bundled(s, audit), "firmware": fw,
        "assumptions": [{"id": a["id"], "applies_to": a["applies_to"], "statement": a["statement"],
                         **quote(s, a["file"], a["quote"])} for a in said["assumptions"]],
        "known_misses": misses(cohorts, fw, marks, s),
        "quoted_figures": {"note": "Published figures that the committed records cannot recompute.",
                           "items": [{"about": q["about"], **quote(s, q["file"], q["quote"])}
                                     for q in said["quoted_figures"]]}}
    result["records"] = {p: digest(d) for p, d in sorted(s.records.items())}
    return result


def text(manifest: dict) -> str:
    return json.dumps(manifest, indent=1, ensure_ascii=False) + "\n"


def differences(a, b, where="manifest") -> list[str]:
    if isinstance(a, dict) and isinstance(b, dict):
        return [d for k in sorted(a.keys() | b.keys()) for d in
                (differences(a[k], b[k], f"{where}.{k}") if k in a and k in b else [f"{where}.{k} is only on one side"])]
    if isinstance(a, list) and isinstance(b, list) and len(a) == len(b):
        return [d for i, (x, y) in enumerate(zip(a, b)) for d in differences(x, y, f"{where}[{i}]")]
    return [] if type(a) is type(b) and a == b else [f"{where}: recorded {a!r}, recomputed {b!r}"]


def check(root: Path, repo: Path | None = None) -> dict:
    raw = (Path(root) / MANIFEST).read_text()
    recorded = json.loads(raw)
    actual = build(root, recorded["source"]["commit"], repo)
    found = differences(recorded, actual)
    require(not found, "\n".join(found[:20]))
    require(raw == text(actual), "manifest.json is not in the form that freeze.py writes")
    return actual


def drift(root: Path) -> list[str]:
    """Firmware sources in the checkout that changed since the record was made."""
    recorded = json.loads((Path(root) / FIRMWARE).read_text())["sources"]
    now = {str(p.relative_to(root)) for f in FIRMWARE_FILES for p in [Path(root) / f] if p.is_file()}
    for g in FIRMWARE_GLOBS:
        folder, name = g.rsplit("/", 1)
        files = (Path(root) / folder).glob(name) if folder == "tests" else (Path(root) / folder).rglob(name)
        now |= {str(p.relative_to(root)) for p in files}
    return sorted(p for p in now | recorded.keys()
                  if p not in now or p not in recorded or digest((Path(root) / p).read_bytes()) != recorded[p])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--check", action="store_true", help="recompute and compare, write nothing")
    parser.add_argument("--current", action="store_true",
                        help="also fail if firmware sources changed after the frozen commit")
    parser.add_argument("--commit", default="HEAD", help="source commit to record when writing (default HEAD)")
    a = parser.parse_args()
    try:
        if a.check:
            manifest = check(ROOT)
            print(f"manifest matches {len(manifest['records'])} records at {manifest['source']['commit']}")
        else:
            manifest = build(ROOT, a.commit)
            (ROOT / MANIFEST).write_text(text(manifest))
            print(f"wrote {MANIFEST} for {manifest['source']['commit']}")
        changed = drift(ROOT)
        print(f"firmware sources changed since the record: {len(changed)}")
        require(not (a.current and changed), "regenerate the firmware record for " + ", ".join(changed[:10]))
    except (Mismatch, OSError, KeyError, TypeError, ValueError) as error:
        sys.exit(f"freeze rejected: {error!r}" if not isinstance(error, Mismatch) else f"freeze rejected: {error}")


if __name__ == "__main__":
    main()
