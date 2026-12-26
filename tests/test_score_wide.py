"""Exercise the two-arm scoring runner without Lean or images."""
from contextlib import redirect_stdout
import csv
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from types import SimpleNamespace
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/"benchmarks/corpus")]
import score_wide as w


def result(seed, **more):
    base = dict(project="p",symbol="f",seed=seed,status="checked",prior="restricted-fields",joined="fields",evaluated=4,undecided=0,
                prior_admitted=1,prior_observable=2,published=3,admitted=4,lost=0,paths=2,prior_paths=1,observable_paths=1,joined_paths=2,
                prior_path_rate=.25,observable_path_rate=.5,published_path_rate=.75,joined_path_rate=1.,controls=5,controls_undecided=0,
                prior_controls_admitted=0,controls_admitted=0,arms=2,closed_arms=1,zero_measure=0,trained="6/6",build_s=3,baseline_s=2,
                baseline_reason="",elf_sha256="e",prior_sha256="a",joined_sha256="b",reason="")
    return {**base,**more}


class Tables(unittest.TestCase):
    def setUp(self):
        self.folder = tempfile.TemporaryDirectory()
        self.addCleanup(self.folder.cleanup)
        self.out = Path(self.folder.name)
        (self.out/"candidate").mkdir()

    def tables(self, results):
        """Run the audit on three functions, given the results of some of them."""
        run = object.__new__(w.Run)
        run.a = SimpleNamespace(set="toy",rebuilt=False,development=False)
        run.out, run.wide = self.out, self.out/"candidate"
        run.rows = [dict(project="p",symbol=s,sha256=s*64) for s in "abc"]
        for symbol,rows in results.items():
            (run.wide/("C"+symbol*12+".score.json")).write_text(json.dumps([{**r,"symbol":symbol} for r in rows]))
        text = io.StringIO()
        with redirect_stdout(text), mock.patch.object(w,"spread",lambda pairs: (0,1)):
            ok = run.tables()
        read = lambda name: list(csv.DictReader(io.StringIO((self.out/name).read_text())))
        return ok, text.getvalue(), read("baseline.csv"), read("candidate.csv")

    def test_arms_and_missing_function(self):
        ok, text, old, new = self.tables({"a":[result(0),result(1)],"b":[result(0),result(1)]})
        self.assertFalse(ok)
        self.assertIn("not run: p c",text)
        self.assertEqual([(r["certificate"],r["scope"],r["admitted"],r["path_rate"]) for r in old[:1]],[("restricted-fields","restricted","1","0.25")])
        self.assertEqual([(r["certificate"],r["scope"],r["admitted"],r["fixed_lists"],r["path_rate"]) for r in new[:1]],[("fields","unrestricted","4","3","1.0")])

    def test_complete_set_passes(self):
        everything = {s:[result(0),result(1)] for s in "abc"}
        ok, text, old, new = self.tables(everything)
        self.assertTrue(ok,text)
        self.assertEqual((len(old),len(new)),(6,6))
        self.assertIn("inputs covered 25.0% -> 100.0%",text)
        # The committed tables give the same totals.
        with mock.patch.object(w,"spread",lambda pairs: (0,1)):
            self.assertIn(w.report(old,new)[0],text)

    def test_one_missing_seed_is_a_missing_function(self):
        ok, text, *_ = self.tables({"a":[result(0),result(1)],"b":[result(0)],"c":[result(0),result(1)]})
        self.assertFalse(ok)
        self.assertIn("not run: p b",text)

    def test_every_kind_of_failure_is_named(self):
        for more,words in ((dict(lost=1),"lost 1 states"),(dict(controls_admitted=1),"faulting or null-transfer"),
                           (dict(status="error",evaluated=0,reason="boom"),"ended in an error: boom")):
            ok, text, *_ = self.tables({"a":[result(0),result(1,**more)],"b":[result(0),result(1)],"c":[result(0),result(1)]})
            self.assertFalse(ok)
            self.assertIn(words,text.split("Problems:")[1])

    def test_unmeasured_functions_keep_their_rows(self):
        none = dict(prior="none",joined="",evaluated=0,undecided=0,prior_admitted=0,prior_observable=0,published=0,admitted=0)
        slow = dict(evaluated=0,undecided=4,prior_admitted=0,prior_observable=0,published=0,admitted=0)
        ok, text, old, new = self.tables({"a":[result(s,**none) for s in (0,1)],"b":[result(s,**slow) for s in (0,1)],
                                          "c":[result(0,joined="",prior="none",admitted=0,published=0),result(1)]})
        self.assertTrue(ok,text)
        self.assertEqual([r["status"] for r in new],["no clean run"]*2+["evaluation limit"]*2+["no certificate","measured"])
        self.assertIn("not fully measured: p b: evaluation limit, 0 of 4 decided",text)


class Steps(unittest.TestCase):
    def test_hard_limit_ends_the_whole_group(self):
        with tempfile.TemporaryDirectory() as folder:
            mark = Path(folder)/"survived"
            self.assertIsNone(w.limited(["sh","-c",'(sleep 2; : > "$1") & wait',"sh",mark],.5,Path(folder)/"log"))
            time.sleep(2.5)
            self.assertFalse(mark.exists())

    def test_shards_cover_the_set_once(self):
        rows = list(range(17))
        self.assertEqual(sorted(x for i in (1,2,3) for x in rows[i-1::3]),rows)
        self.assertEqual(w.shard("2/3"),(2,3))
        for bad in ("0/3","4/3"):
            with self.assertRaises(Exception): w.shard(bad)

    def test_a_shard_needs_only_its_own_images(self):
        with tempfile.TemporaryDirectory() as folder:
            image = Path(folder)/"own.elf"
            image.write_bytes(b"image")
            rows = [dict(project="p",symbol=s,sha256=w.digest(image)) for s in "abcd"]
            run = w.Run.__new__(w.Run)
            run.rows = rows
            run.elf = lambda r: image if r["symbol"] in "bd" else Path(folder)/"missing.elf"
            self.assertEqual(run.wrong_images((2,2)),[])
            self.assertEqual(run.wrong_images((1,2)),["a","c"])
            self.assertEqual(run.wrong_images((1,1)),["a","c"])
            rows[1]["sha256"] = "0"*64
            self.assertEqual(run.wrong_images((2,2)),["b"])

    def test_scoring_seeds_differ_from_training(self):
        self.assertNotIn(w.LIMITS["train"],w.LIMITS["seed"])

    def test_unknown_set_is_refused(self):
        r = subprocess.run([sys.executable,ROOT/"benchmarks/corpus/score_wide.py","no-such-set","--output","/nonexistent"],capture_output=True)
        self.assertNotEqual(r.returncode,0)


if __name__ == "__main__":
    unittest.main()
