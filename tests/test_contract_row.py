"""The row logic of benchmarks/contracts/run.py: proof, search and refutation share one limit, in an order that follows from what is known.

Every stage is replaced by a stand-in that takes a given time on a clock of its own. No compiler, no Lean and no
reference emulator runs, and Unicorn need not be installed."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "benchmarks/contracts"), str(ROOT / "tools")]
try:
    import unicorn
except ImportError:
    # run.py imports the reference emulator through machine.py. Every stage here is a stand-in, so where Unicorn isn't
    # installed, empty modules with the names that machine.py imports are enough. Nothing of them is ever called.
    import types
    names = {"unicorn": ("Uc", "UcError", "UC_ARCH_RISCV", "UC_MODE_RISCV32", "UC_PROT_ALL", "UC_PROT_READ", "UC_PROT_EXEC"),
             "unicorn.riscv_const": ("UC_RISCV_REG_X0", "UC_RISCV_REG_PC")}
    for module, attributes in names.items():
        sys.modules[module] = types.ModuleType(module)
        for attribute in attributes:
            setattr(sys.modules[module], attribute, None)
import run

EVIDENCE = {"scalars": [1], "regions": ["00"], "exit": "return", "a0": 0, "a1": 0}


class Clock:
    def __init__(self):
        self.now, self.calls = 1000.0, []

    def take(self, what, seconds, result, limit=None):
        """A stage that needs `seconds`, or is stopped at its limit."""
        self.calls.append((what, limit))
        if limit is not None and seconds > limit:
            self.now += limit
            return None
        self.now += seconds
        return result


def row(sample=None, given=None, prove=(5, "inconclusive"), search=(40, None), refute=(20, True), judge=None):
    """One function. `sample` and `given` say whether a sample or the given input breaks the contract."""
    c = Clock()

    class Runs:
        def __init__(self, *a): pass
        def compare(self, samples): return 200, {}, sample
        def given(self, x): return c.take("given", 1, given)
        def search(self, samples, kinds, limit=run.SEARCH): return c.take("search", search[0], (search[1], 7), limit) or (None, 7)

    def proved(d, path, out, limit, memory, **k):
        label = c.take("prove", prove[0], prove[1], limit)
        return {"label": label or "inconclusive", "cause": "" if label in run.PROVED else "proof: time limit" if label is None else "proof: open",
                "module_sha256": "m"}

    def refuted(d, path, out, given, limit, memory, **k):
        ok = c.take("refute", refute[0], refute[1], limit)
        return {"refuted": bool(ok), "cause": "" if ok else "refutation: time limit" if ok is None else "refutation: unsolved goals", "theorem": "t", "module_sha256": "r"}

    def judged(d, path, out, limit, memory, cpus, refuted=False):
        return "", {"frame": 4096 if refuted else 16, "class": judge or prove[1], "elf_sha256": "h", **({"refuted": True} if refuted else {})}

    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        (tmp / "c").mkdir()
        (tmp / "c/contract.json").write_text(json.dumps({"id": "f", "params": [{"name": "x", "kind": "u32"}], "returns": "u32"}))
        (tmp / "inputs.json").write_text(json.dumps({"f": {"scalars": [1], "regions": []}} if given is not None else {}))
        cohort = type("Cohort", (), {"dirs": {"f": tmp / "c"}, "root": tmp})()
        tools = type("Tools", (), {"build": lambda self, name, out: (out / "image.elf", [])})()
        elf = type("Elf", (), {"__init__": lambda self, p: setattr(self, "raw", b"")})
        with patch.object(run.time, "time", lambda: c.now), patch.object(run, "Runs", Runs), patch.object(run, "Elf", elf), \
                patch.object(run, "sha", lambda x: "h"), patch.object(run, "bring_in", lambda *a: None), patch.object(run, "judge", judged), \
                patch.object(run, "admitted", lambda *a: 200), patch.object(run.prover, "prove", proved), patch.object(run.prover, "refute", refuted), \
                patch.object(run.prover, "compile_contract", lambda *a: ""), patch.object(run.prover, "read_samples", lambda *a: []), \
                patch.dict(run.os.environ, {"CC2LEAN_COUNTEREXAMPLES": str(tmp / "inputs.json")}):
            r = run.one(cohort, tools, "f", tmp / "out", None)
    return r, c.calls


class Order(unittest.TestCase):
    def test_a_proof_keeps_the_whole_limit(self):
        r, calls = row(prove=(299, "unconditional"))
        self.assertEqual((r["label"], r["admitted"], calls), ("unconditional", 200, [("prove", run.LIMIT)]))
        self.assertNotIn("lean_refuted", r)

    def test_a_broken_sample_goes_to_the_refutation_first(self):
        r, calls = row(sample=EVIDENCE)
        self.assertEqual((r["label"], r["lean_refuted"], r["frame"], r["input"], calls), ("contradicted", True, 4096, "sample", [("refute", run.LIMIT)]))

    def test_a_given_input_is_tested_and_then_refuted(self):
        r, calls = row(given=EVIDENCE, refute=(250, True))
        self.assertEqual((r["label"], r["lean_refuted"], r["input"]), ("contradicted", True, "given"))
        self.assertEqual(calls, [("given", None), ("refute", run.LIMIT - 1)])
        self.assertLessEqual(r["seconds"]["together"], run.LIMIT)

    def test_a_given_input_that_does_not_break_the_contract_changes_nothing_but_the_time(self):
        r, calls = row(given=False, prove=(100, "unconditional"))
        self.assertEqual((r["label"], calls), ("unconditional", [("given", None), ("prove", run.LIMIT - 1)]))

    def test_the_search_and_the_refutation_get_what_the_proof_attempt_left(self):
        r, calls = row(prove=(250, "inconclusive"), search=(30, EVIDENCE), refute=(15, True))
        self.assertEqual(calls, [("prove", run.LIMIT), ("search", 50), ("refute", 20)])
        self.assertEqual((r["label"], r["lean_refuted"], r["input"], r["seconds"]["together"]), ("contradicted", True, "searched", 295.0))

    def test_a_refutation_that_runs_out_of_time_leaves_the_label_and_says_so(self):
        r, calls = row(prove=(250, "inconclusive"), search=(30, EVIDENCE), refute=(60, True))
        self.assertEqual((r["label"], r["lean_refuted"], r["refute_cause"]), ("contradicted", False, "refute: time limit"))
        self.assertLessEqual(r["seconds"]["together"], run.LIMIT)

    def test_a_proof_attempt_at_the_limit_leaves_no_time_for_a_search(self):
        r, calls = row(prove=(400, "unconditional"), search=(1, EVIDENCE))
        self.assertEqual((r["label"], r["searched"], calls), ("inconclusive", "search: time limit", [("prove", run.LIMIT)]))
        self.assertLessEqual(r["seconds"]["together"], run.LIMIT)

    def test_a_proof_of_a_broken_contract_is_a_fault_of_the_tool(self):
        r, calls = row(sample=EVIDENCE, refute=(20, False), prove=(10, "unconditional"))
        self.assertEqual(calls, [("refute", run.LIMIT), ("prove", run.LIMIT - 20)])
        self.assertEqual(r["label"], "inconclusive")
        self.assertIn("FAULT IN THE TOOL", r["cause"])
        self.assertNotIn("lean_refuted", r)
        self.assertNotIn("input", r)

    def test_a_broken_sample_without_a_refutation_stays_contradicted(self):
        r, calls = row(sample=EVIDENCE, refute=(20, False), prove=(10, "inconclusive"))
        self.assertEqual((r["label"], r["lean_refuted"], r["refute_cause"]), ("contradicted", False, "refute: this stage failed"))

    def test_each_class_of_a_proof_counts_apart(self):
        for label, field in run.PROVED.items():
            r, _ = row(prove=(5, label))
            self.assertEqual((r["label"], r[field]), (label, 200))
            for other in set(run.PROVED.values()) - {field}:
                self.assertFalse(r.get(other))

    def test_the_judge_must_give_the_same_class(self):
        for label in run.PROVED:
            for judge in run.PROVED:
                r, _ = row(prove=(5, label), judge=judge)
                self.assertEqual(r["label"], label if judge == label else "inconclusive")


class StartClass(unittest.TestCase):
    """The class of a list of data parts, before Lean decides it again: one writable segment from 16 to 48 with two sections, constants at 64."""

    def klass(self, *held, sections=((16, 4), (24, 24)), why=""):
        g = lambda p: (*p, b"")
        image = type("Image", (), {"writable": {16}, "data": [g((16, 32)), g((64, 8))], "start": [g(p) for p in sections], "no_start": why})()
        return run.prover.start_class(image, [(g(p), True, True) for p in held])

    def test_exactly_the_sections(self):
        self.assertEqual(self.klass(), ("unconditional", ""))
        self.assertEqual(self.klass((64, 8))[0], "unconditional")               # a constant is no start value of writable data
        self.assertEqual(self.klass((16, 4), (24, 24), (64, 8))[0], "start-data")
        for held in ([(16, 4)], [(16, 32)], [(16, 3), (24, 24)], [(20, 4)], [(16, 32), (24, 24)]):
            self.assertEqual(self.klass(*held)[0], "conditional", held)

    def test_a_file_whose_sections_do_not_say_it(self):
        label, why = self.klass((16, 32), sections=(), why="writable sections overlap")
        self.assertEqual(label, "conditional")
        self.assertIn("writable sections overlap", why)


if __name__ == "__main__":
    unittest.main()
