"""No Lean installation needed. tests/install.sh checks the real proof in a wheel."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import adoption

ELF = ROOT / "artifacts/c_bigger.elf"


class Adoption(unittest.TestCase):
    def test_inventory(self):
        self.assertEqual(adoption.inventory(ELF.read_bytes()), [
            dict(name="bigger", address="0x80010000", size=12, status="candidate")])

    def test_multi_symbol(self):
        rows = adoption.inventory((ROOT / "artifacts/c_caller.elf").read_bytes())
        self.assertEqual([r["name"] for r in rows], ["caller", "square"])
        self.assertTrue(all(r["status"] == "candidate" for r in rows))

    def test_source_examples(self):
        for suffix in ["c", "rs"]:
            source = (ROOT / f"examples/contracts/bigger.{suffix}").read_text()
            self.assertEqual(adoption.annotation(source, "bigger"), adoption.EXAMPLE)

    def test_grammar(self):
        self.assertEqual(adoption.predicate("result == max(a0, a1)"),
                         "(result = (max (mask x) (mask y)))")
        self.assertEqual(adoption.predicate("result > 5 && result <= a2"),
                         "(result > 5) ∧ (result ≤ (mask z))")
        for expr in ["", "result == 4294967296", "result == a0 --", "result == a0\naxiom bad",
                     "result == a3", "result == a0 || True", "result == foo(a0, a1)"]:
            with self.assertRaises(ValueError, msg=expr):
                adoption.predicate(expr)

    def test_annotation(self):
        line = "//@ rv2lean bigger: result == max(a0, a1)\n"
        self.assertEqual(adoption.annotation(line, "bigger"), adoption.EXAMPLE)
        for text in ["", line * 2, line + "//@ rv2lean malformed", line.replace("bigger", "other")]:
            with self.assertRaises(ValueError):
                adoption.annotation(text, "bigger")

    def test_diagnostic(self):
        with tempfile.TemporaryDirectory() as d:
            report = Path(d) / "report.json"
            report.write_text('{"status":"verified"}')
            proc = subprocess.run([sys.executable, str(ROOT / "tools/lift.py"), "verify", str(ELF),
                                   "--symbol", "no_such_function", "--contract", adoption.EXAMPLE,
                                   "--report", str(report)], capture_output=True, text=True)
            self.assertEqual(proc.returncode, 2)
            self.assertEqual(json.loads(report.read_text())["status"], "error")
            self.assertIn("unstripped", proc.stdout)

    def test_failed_replay(self):
        with tempfile.TemporaryDirectory() as d:
            work = Path(d)

            def mock_run(command):
                if command[0] == "lake":
                    raise RuntimeError("declined")
                (work / "ContractCheck.lean").write_text("theorem scalar_correct (x y z : Nat)")

            with patch.object(adoption, "invoke", mock_run):
                with self.assertRaisesRegex(RuntimeError, "declined"):
                    adoption.check(ELF, "bigger", work, adoption.predicate(adoption.EXAMPLE))

    def test_alias(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / "output"
            out.symlink_to(ELF)
            proc = subprocess.run([sys.executable, str(ROOT / "tools/lift.py"), "scan",
                                   str(ELF), "--report", str(out)], capture_output=True, text=True)
            self.assertEqual(proc.returncode, 2)
            self.assertIn("distinct", proc.stderr)


if __name__ == "__main__":
    unittest.main()
