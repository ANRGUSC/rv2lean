"""Mutation controls for the freeze, and agreement with the older report scripts.

    python3 -m unittest discover -s evaluation/nfm2027
"""
import csv
import importlib.util
import io
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import freeze
import regenerate

ROOT = freeze.ROOT
CORPUS = ROOT / freeze.CORPUS


class Mutations(unittest.TestCase):
    """Each test changes one thing in a copy and requires the check to fail."""

    @classmethod
    def setUpClass(cls):
        cls.manifest = json.loads((ROOT / freeze.MANIFEST).read_text())

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        for path in [*self.manifest["records"], freeze.MANIFEST]:
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / path, self.root / path)

    def check(self):
        return freeze.check(self.root, ROOT)

    def rejected(self, why):
        with self.assertRaisesRegex(freeze.Mismatch, why):
            self.check()

    def edit_manifest(self, change):
        data = json.loads((self.root / freeze.MANIFEST).read_text())
        change(data)
        (self.root / freeze.MANIFEST).write_text(freeze.text(data))

    def edit_cell(self, name, match, field, value):
        path = self.root / freeze.CORPUS / name
        rows = list(csv.DictReader(io.StringIO(path.read_text())))
        row = next(r for r in rows if match(r))
        self.assertNotEqual(row[field], value)
        row[field] = value
        with path.open("w", newline="") as f:
            writer = csv.DictWriter(f, rows[0], lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
        return path

    def without_git_comparison(self):
        """Let changed records through, so that only the recomputation can object."""
        def record(source, path):
            return source.records.setdefault(path, (source.root / path).read_bytes())
        return mock.patch.object(freeze.Source, "record", record)

    def test_unchanged_copy_passes(self):
        self.assertEqual(self.check(), self.manifest)
        with self.without_git_comparison():
            self.assertEqual(self.check(), self.manifest)

    def test_changed_csv_cell(self):
        self.edit_cell("fresh-domains.csv", lambda r: r["method"] == "transform", "method", "")
        self.rejected("fresh-domains.csv differs from the source commit")

    def test_changed_csv_cell_with_its_hash_updated(self):
        path = self.edit_cell("fresh-domains.csv", lambda r: r["method"] == "transform", "method", "")
        name = freeze.CORPUS + "fresh-domains.csv"
        self.edit_manifest(lambda m: m["records"].update({name: freeze.digest(path.read_bytes())}))
        self.rejected("differs from the source commit")
        with self.without_git_comparison():
            self.rejected(r"counts\.closed: recorded 162, recomputed 161")

    def test_changed_refusal_count(self):
        self.edit_cell("blind-15.csv", lambda r: r["winner"] == "1" and r["cuts"] == "0", "cuts", "1")
        with self.without_git_comparison():
            self.rejected("refusal count disagrees")

    def test_changed_coverage(self):
        self.edit_cell("workload-unseen.csv", lambda r: r["seed"] == "0" and 0 < int(r["either"]) < 200 == int(r["evaluated"]),
                       "either", "200")
        with self.without_git_comparison():
            self.rejected("uncovered_share_removed")

    def test_changed_ten_project_result(self):
        self.edit_cell("wide-r2-candidate.csv", lambda r: r["seed"] == "10" and r["scope"] == "unrestricted", "scope", "restricted")
        with self.without_git_comparison():
            self.rejected("different certificates")

    def test_ten_project_marks_equal_the_published_report(self):
        report = (CORPUS / "wide-r2-report.txt").read_text()
        for part in re.split(r"(?m)^(?=Seed )", report)[1:]:
            seed = re.match(r"Seed (\d+)", part)[1]
            for p, value, mark, verdict in re.findall(r"  (P[1-4]) [^:]*: ([\d.]+)% \(mark (\d+)%\): (\w+)", part):
                mine = next(m for m in self.manifest["known_misses"] if f", {p} " in m["what"] and f"seed {seed}" in m["what"])
                self.assertEqual((f"{100 * mine['measured']:.1f}", 100 * mine["pass_mark"], mine["met"]),
                                 (value, float(mark), {"missed": False, "met": True, "incomplete": None}[verdict]))

    def test_removed_row(self):
        path = self.root / freeze.CORPUS / "test-results.csv"
        path.write_text("".join(path.read_text().splitlines(True)[:-1]))
        with self.without_git_comparison():
            self.rejected("wrong cohort")

    def test_changed_input_list(self):
        path = self.root / freeze.CORPUS / "unseen.jsonl"
        path.write_text("".join(path.read_text().splitlines(True)[:-1]))
        with self.without_git_comparison():
            self.rejected("wrong cohort|outside the cohort")

    def test_missing_record(self):
        (self.root / freeze.CORPUS / "late.csv").unlink()
        self.rejected("missing record")

    def test_every_recorded_hash_is_checked(self):
        for path in self.manifest["records"]:
            with self.subTest(path):
                changed = json.loads(json.dumps(self.manifest))
                changed["records"][path] = "0" * 64
                self.assertTrue(freeze.differences(changed, self.manifest))
        self.edit_manifest(lambda m: m["records"].update({freeze.AUDIT: "0" * 64}))
        self.rejected("proof-audit.json: recorded '0000")

    def test_changed_image_hash(self):
        self.edit_manifest(lambda m: m["firmware"]["images"]["tasmota"].update(elf_sha256="0" * 64))
        self.rejected("tasmota.elf_sha256")

    def test_every_count_is_checked(self):
        """Raise each number in the manifest by one. All of them must be noticed."""
        actual, seen = self.check(), 0

        def numbers(node, where=()):
            for k, v in node.items() if isinstance(node, dict) else enumerate(node) if isinstance(node, list) else ():
                if type(v) in (int, float):
                    yield (*where, k)
                yield from numbers(v, (*where, k))

        for *where, last in list(numbers(self.manifest)):
            node = self.manifest
            for k in where:
                node = node[k]
            old, node[last] = node[last], node[last] + 1
            self.assertTrue(freeze.differences(self.manifest, actual), (*where, last))
            node[last], seen = old, seen + 1
        self.assertGreater(seen, 300)
        self.assertEqual(self.manifest, actual)
        self.edit_manifest(lambda m: m["cohorts"][3]["evaluations"][0]["counts"].update(closed=187))
        self.rejected(r"cohorts\[3\].*counts\.closed: recorded 187, recomputed 186")

    def test_added_claim(self):
        self.edit_manifest(lambda m: m.update(overall_percentage=95))
        self.rejected("only on one side")

    def test_changed_assumption(self):
        self.edit_manifest(lambda m: m["assumptions"].pop())
        self.rejected("assumptions")

    def edit_firmware(self, change):
        path = self.root / freeze.FIRMWARE
        data = json.loads(path.read_text())
        change(data)
        path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")
        audit = json.loads((self.root / freeze.AUDIT).read_text())
        audit["firmware"]["evidence_sha256"] = freeze.digest(path.read_bytes())
        (self.root / freeze.AUDIT).write_text(json.dumps(audit, indent=1) + "\n")

    def test_changed_verdict(self):
        def close(d):
            d["development"]["GW-ORDER"] = d["assessments"]["GW-ORDER"]["status"] = "closed"
            d["application_guarantees_closed"] = 1
        self.edit_firmware(close)
        self.rejected("GW-ORDER.verdict")

    def test_changed_firmware_source(self):
        self.edit_firmware(lambda d: d["sources"].update({"lean-toolchain": "0" * 64}))
        self.rejected("made with another lean-toolchain")

    def test_unlisted_firmware_source(self):
        self.edit_firmware(lambda d: d["sources"].pop("lean-toolchain"))
        self.rejected("lists other sources")

    def test_firmware_record_without_its_audit(self):
        path = self.root / freeze.FIRMWARE
        path.write_bytes(path.read_bytes() + b"\n")
        self.rejected("belongs to another firmware record")

    def test_changed_release_baseline(self):
        path = self.root / freeze.RELEASE_EVIDENCE
        path.write_bytes(path.read_bytes() + b"\n")
        with self.without_git_comparison():
            self.rejected("v0.3.0 firmware record was changed")


class Agreement(unittest.TestCase):
    """The report scripts that published the results are a second implementation."""

    @classmethod
    def setUpClass(cls):
        manifest = json.loads((ROOT / freeze.MANIFEST).read_text())
        cls.runs = {(c["name"], e["name"]): e for c in manifest["cohorts"] for e in c["evaluations"]}

    def output(self, *args):
        return subprocess.check_output([sys.executable, *map(str, args)], cwd=ROOT, text=True)

    def split(self, *name):
        counts = self.runs[name]["counts"]
        return [counts[k] for k in ("closed_without_refusals", "restricted", "conditional", "unresolved")]

    def test_held_out_replay(self):
        row = re.search(r"^All (.*)$", self.output(CORPUS / "heldout_report.py"), re.M)[1].split()
        first = self.runs["held-out-200", "frozen first run"]
        self.assertEqual(list(map(int, row)), [200, first["baseline_closed"], first["counts"]["closed"],
                                               *self.split("held-out-200", "replay with the later tool")])

    def test_six_projects(self):
        line = re.search(r"^blind-callbacks .*?(\{.*?\})", self.output(CORPUS / "blind_report.py"), re.M)[1]
        found = {k: int(v) for k, v in re.findall(r"'([\w-]+)': (\d+)", line)}
        self.assertEqual([found[k] for k in ("no-refusals", "restricted", "conditional")],
                         self.split("six-project-200", "frozen prospective run")[:3])

    def test_coverage(self):
        for name, cohort in (("blind", "six-project-200"), ("dev", "development-800")):
            text = self.output(CORPUS / "workload_report.py", name)
            for seed, block in re.findall(r"^seed (\d).*?\n(.*?)(?=^seed|\Z)", text, re.M | re.S):
                record = self.runs[cohort, "input coverage audit"]["input_coverage"]["seeds"][seed]
                for label, part in (("all", "all"), ("no refusals", "closed_without_refusals"), ("restricted",) * 2):
                    n, a, b, c, d, f, g, h, i = re.search(
                        rf"  {label}: n (\d+), inputs (\S+)% -> (\S+)%, path-weighted (\S+)% -> (\S+)%.*"
                        r"full (\d+) -> (\d+), below half (\d+) -> (\d+)", block).groups()
                    p = record[part]
                    self.assertEqual([int(n), a, b, c, d], [p["functions"], *(f"{100*p[k]:.1f}" for k in (
                        "mean_inputs_covered", "with_guided_certificates", "path_weighted", "path_weighted_with_guided"))])
                    self.assertEqual([[int(f), int(g)], [int(h), int(i)]], [p["fully_covered"], p["below_half"]])

    @unittest.skipUnless(importlib.util.find_spec("elftools"), "history.py needs pyelftools")
    def test_development_history(self):
        text = self.output(CORPUS / "history.py")
        for label, run in (("Adaptive replay", "adaptive budgets, one campaign"),
                           ("Original \\+ new", "best proof per function through the composition study")):
            found = re.search(rf"^{label} +(\d+) +(\d+) +(\d+)/800", text, re.M)
            counts = self.runs["development-800", run]["counts"]
            self.assertEqual(list(map(int, found.groups())),
                             [counts[k] for k in ("closed_without_refusals", "restricted", "closed")])


class Logs(unittest.TestCase):
    LOG = ("x.lean:1:0: Checked transitive dependencies of 12 theorems in 3 modules\n"
           "----\nRan 7 tests in 1.0s\n\nOK\n")

    def test_complete_log(self):
        self.assertEqual(regenerate.firmware_audit(b"{}", self.LOG),
                         {"evidence_sha256": freeze.digest(b"{}"), "theorems": 12, "modules": 3, "tests": 7})

    def test_incomplete_logs(self):
        for bad in (self.LOG.replace("OK", "OK (skipped=2)"), self.LOG.replace("Checked", "Saw"), self.LOG * 2, ""):
            with self.subTest(bad), self.assertRaises(freeze.Mismatch):
                regenerate.firmware_audit(b"{}", bad)


if __name__ == "__main__":
    unittest.main()
