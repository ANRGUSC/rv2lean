"""Check the held-out sample, its pass marks and the seed options without Lean or images."""
import csv
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT/"benchmarks/corpus"
sys.path[:0] = [str(CORPUS)]
import r2_build
import r2_report as r2
import score_wide as w


def tables(functions):
    """Both arms, from (baseline scope, admitted, candidate scope, admitted, extra) of each function."""
    old, new = [], []
    for i,(b,x,c,y,more) in enumerate(functions):
        for seed in (10,11):
            row = dict(project=f"p{i%2}",symbol=f"f{i}",seed=str(seed),status="measured",clean="4",evaluated="4",path_rate="1.0",controls_admitted="0",
                       controls_undecided="0",reason="",lost="0",loop_may_not_repeat="0")
            old.append({**row,"scope":b,"admitted":str(x)})
            new.append({**row,"scope":c,"admitted":str(y),**more})
            for k in ("evaluated","clean"): old[-1][k] = new[-1][k]
    return old, new


class Sample(unittest.TestCase):
    def test_manifest_is_new_balanced_and_in_range(self):
        rows = [json.loads(x) for x in r2_build.MANIFEST.read_text().splitlines()]
        projects = json.loads(r2_build.CHOICE.read_text())["chosen"]
        self.assertEqual((len(rows),len(projects)),(300,10))
        self.assertEqual({p:sum(r["project"] == p for r in rows) for p in projects},dict.fromkeys(projects,30))
        seen = r2_build.earlier()
        self.assertTrue(all(r2_build.fits(r,seen) for r in rows))
        self.assertTrue(all(16 <= r["bytes"] <= 256 and r["bytes"]%4 == 0 for r in rows))
        self.assertEqual(rows,sorted(rows,key=r2_build.rank))
        r2_build.overlap(projects.values())

    def test_an_earlier_project_is_refused(self):
        for repo in ("xiph/opus","ARendst/tasmota","kmackay/micro-ecc"):
            with self.assertRaises(ValueError): r2_build.overlap([dict(repo=repo)])

    def test_choice_follows_the_hash_order(self):
        data, choice = json.loads(r2_build.CANDIDATES.read_text()), json.loads(r2_build.CHOICE.read_text())
        order = lambda k: hashlib.sha256(("rv2lean-r2-v1/"+data["candidates"][k]["repo"].lower()).encode()).hexdigest()
        skipped = {s["project"] for s in choice["skipped"]}
        for domain in data["domains"]:
            keys = sorted((k for k,c in data["candidates"].items() if c["domain"] == domain),key=order)
            self.assertEqual(len(keys),3)
            first = next((k for k in keys if k in choice["chosen"]),None)
            self.assertTrue(set(keys[:keys.index(first)] if first else keys) <= skipped)
        for key,p in choice["chosen"].items():
            self.assertEqual(p["revision"],data["candidates"][key]["revision"])


class Marks(unittest.TestCase):
    def test_all_met(self):
        text, found = r2.report(*tables([("restricted",1,"unrestricted",4,{})]*10),draws=50)
        self.assertEqual(set(found.values()),{"met"})
        self.assertIn("Result on seed 10: PASSED",text)

    def test_missing_certificate_is_zero_and_costs_closure(self):
        rows = r2.join(*tables([("restricted",0,"unrestricted",4,{})]*8+[("none",0,"none",0,{"status":"no certificate"})]*2),10)
        self.assertEqual(r2.MEASURES["P1"](rows),1)
        self.assertEqual(r2.MEASURES["P4"](rows),.8)
        self.assertEqual({k:r2.verdicts(rows)[k] for k in ("P1","P2","P4")},dict(P1="met",P2="missed",P4="missed"))

    def test_more_than_a_fifth_unmeasured_is_incomplete(self):
        none = ("restricted",0,"unrestricted",0,dict(status="no clean run",clean="0",evaluated="0"))
        good = ("restricted",0,"unrestricted",4,{})
        self.assertEqual(r2.verdicts(r2.join(*tables([good]*8+[none]*2),10))["P1"],"met")
        found = r2.verdicts(r2.join(*tables([good]*7+[none]*3),10))
        self.assertEqual((found["P1"],found["P4"],found["P2"]),("incomplete","incomplete","met"))
        self.assertIn("NOT PASSED",r2.report(*tables([good]*7+[none]*3),draws=5)[0])

    def test_one_admitted_control_or_lost_input_misses(self):
        for more in (dict(controls_admitted="1"),dict(lost="1")):
            self.assertEqual(r2.verdicts(r2.join(*tables([("restricted",1,"unrestricted",4,more)]),10))["P5"],"missed")

    def test_worse_functions_are_named(self):
        text, _ = r2.report(*tables([("unrestricted",3,"restricted",2,{})]),draws=5)
        self.assertIn("got worse: 1",text)
        self.assertIn("p0 f0: coverage 0.750 to 0.500, unrestricted to restricted",text)

    def test_disclosed_tables_agree_with_the_earlier_report(self):
        both = [list(csv.DictReader((CORPUS/f"wide-unseen-{arm}.csv").read_text().splitlines())) for arm in ("baseline","candidate")]
        rows = r2.join(*both,0)
        self.assertEqual((sum(r["both"] for r in rows),round(100*r2.MEASURES["P1"](rows),1)),(173,99.5))
        self.assertEqual([sum(r["scopes"][1] == s for r in rows) for s in ("unrestricted","restricted","none")],[129,56,15])


class Seeds(unittest.TestCase):
    def setUp(self):
        saved = dict(w.LIMITS)
        self.addCleanup(lambda: w.LIMITS.update(saved))

    def run_main(self, *args):
        seen = {}
        def main(run):
            seen.update(w.LIMITS)
            return True
        with mock.patch.object(sys,"argv",["score_wide.py","r2","--output","unused",*args]), mock.patch.object(w.Run,"main",main):
            with self.assertRaises(SystemExit) as stop: w.main()
        return stop.exception.code, seen

    def test_options_and_defaults(self):
        code, seen = self.run_main("--train","301","--seeds","10,11")
        self.assertEqual((code,seen["train"],seen["seed"]),(0,301,[10,11]))
        w.LIMITS.update(train=101,seed=[0,1])
        code, seen = self.run_main()
        self.assertEqual((code,seen["train"],seen["seed"]),(0,101,[0,1]))

    def test_overlapping_or_repeated_seeds_are_refused(self):
        for args in (("--train","10","--seeds","10,11"),("--seeds","10,10")):
            self.assertEqual(self.run_main(*args)[0],2)

    def test_every_step_gets_the_seeds(self):
        w.LIMITS.update(train=301,seed=[10,11])
        with tempfile.TemporaryDirectory() as folder:
            run, sent = object.__new__(w.Run), []
            run.a, run.out = SimpleNamespace(set="r2",retry=False), Path(folder)
            run.base, run.wide, run.logs = (run.out/x for x in ("baseline","candidate","logs"))
            for d in (run.base,run.wide,run.logs): d.mkdir()
            row = dict(project="p",symbol="f",sha256="a"*64)
            (run.base/(w.name(row)+".status.json")).write_text(json.dumps(dict(exit=1,seconds=1,reason="refused")))
            with mock.patch.object(w,"limited",lambda cmd,*_: sent.append(list(map(str,cmd))) or 1): run.function(row)
            self.assertEqual(len(sent),2)
            for cmd in sent: self.assertEqual(cmd[-4:],["--train","301","--seeds","10,11"])
            self.assertEqual([r["seed"] for r in json.loads((run.wide/(w.name(row)+".score.json")).read_text())],[10,11])

    def test_only_killed_functions_run_again_and_only_once(self):
        with tempfile.TemporaryDirectory() as folder:
            run, calls = object.__new__(w.Run), []
            run.out = Path(folder)
            run.base, run.wide, run.logs = (run.out/x for x in ("baseline","candidate","logs"))
            for d in (run.base,run.wide,run.logs): d.mkdir()
            row = dict(project="p",symbol="f",sha256="a"*64)
            state = run.wide/(w.name(row)+".json")
            def again(text):
                state.write_text(text)
                run.again(row)
            run.function = lambda r: calls.append(state.exists())
            for text in ('{"error": "time limit"}','{"error": "1 paths: Lean timeout"}','{"error": "excessive memory consumption"}','{"error": "1 paths: Lean exit 1"}'):
                again(text)
            self.assertEqual(calls,[])
            again('{"error": "Command x died with <Signals.SIGKILL: 9>."}')
            again('{"error": "Command x died with <Signals.SIGKILL: 9>."}')
            self.assertEqual(calls,[False])
            self.assertTrue((run.out/"first"/w.name(row)/"candidate"/state.name).exists())


if __name__ == "__main__":
    unittest.main()
