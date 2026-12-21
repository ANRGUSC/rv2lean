import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from firmware_evaluation import CASES, compare, evaluate, manifest


class DevelopmentEvaluation(unittest.TestCase):
    def test_inputs_include_specification_and_all_sources(self):
        files = manifest()
        for path in ("benchmarks/firmware-c3/FIRST_TOUCH.md", "benchmarks/firmware-c3/GatewayFIFO.lean",
                     "tools/firmware_evaluation.py", "RV2Lean/ESP32C3.lean", "lean-toolchain"):
            self.assertIn(path, files)
        self.assertEqual(6, len({k for keys in CASES.values() for k in keys}))

    def test_changed_specification_rejected_before_execution(self):
        prior = manifest()
        prior["benchmarks/firmware-c3/FIRST_TOUCH.md"] = "old"
        with patch("firmware_evaluation.modules", return_value=["GatewayFIFO"]), \
                patch("firmware_evaluation.subprocess.run") as runner:
            with self.assertRaisesRegex(ValueError, "stale"):
                evaluate(Path("."), {"sources": prior})
            runner.assert_not_called()

    def test_missing_pair_cannot_pass(self):
        with tempfile.TemporaryDirectory() as tmp, \
                patch("firmware_evaluation.modules", return_value=["GatewayFIFO"]):
            with self.assertRaisesRegex(ValueError, "missing paired input"):
                evaluate(Path(tmp), None)

    def test_no_silent_verdict_or_type_change(self):
        for changed in [False, 1, "0", None]:
            with self.subTest(changed=changed), self.assertRaisesRegex(ValueError, "stale"):
                compare({"closed": 0}, {"closed": changed})
