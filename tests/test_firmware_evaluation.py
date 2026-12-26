import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from check_firmware import lean_environment, modules, replay_batches
from firmware_evaluation import ASSESSMENTS, CASES, compare, evaluate, manifest, reviewed_claims


class DevelopmentEvaluation(unittest.TestCase):
    def test_inputs_include_specification_and_all_sources(self):
        files = manifest()
        for path in ("benchmarks/firmware-c3/FIRST_TOUCH.md", "benchmarks/firmware-c3/GatewayFIFO.lean",
                     "tools/firmware_evaluation.py", "RV2Lean/ESP32C3.lean", "lean-toolchain",
                     "tests/test_firmware_stream.py", "tools/TasmotaOffProposer.lean"):
            self.assertIn(path, files)
        self.assertEqual(6, len({k for keys in CASES.values() for k in keys}))

    def test_lean_memory_defaults(self):
        with patch.dict(os.environ, {"LEAN_NUM_THREADS": "8"}, clear=True):
            env = lean_environment()
            self.assertEqual(env["MALLOC_ARENA_MAX"], "1")
            self.assertEqual(env["LEAN_NUM_THREADS"], "1")
            self.assertNotIn("MALLOC_ARENA_MAX", os.environ)
            os.environ["MALLOC_ARENA_MAX"] = "2"
            self.assertEqual(lean_environment()["MALLOC_ARENA_MAX"], "2")

    def test_kernel_batches_cover_each_source_exactly_once(self):
        names = modules()
        batches = replay_batches(names)
        self.assertEqual(sorted(n for batch in batches for n in batch), names)
        self.assertEqual(len(names), len(set(names)))
        self.assertIn(["TasmotaMatrix"], batches)
        self.assertIn(["TasmotaOffCheckpoints"], batches)
        self.assertIn(["EmonStreamRoute"], batches)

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

    def test_scope_decisions_have_audited_targets(self):
        records = reviewed_claims()
        self.assertEqual(set(records), {key for group in CASES.values() for key in group})
        self.assertIn("TasmotaPersist.latestRefuted", records["TS-PERSIST"]["theorems"])
        self.assertIn("EmonTimer.compiledRefresh", records["EM-RESTART"]["theorems"])
        for claim, theorem in (("TS-OFF", "TasmotaOff.Complete.executeCommand_off_complete"),
                               ("TS-PERSIST", "TasmotaPersist.Heap.fragmentedRefuted"),
                               ("EM-RESTART", "EmonLoopReentry.acrossCalls")):
            self.assertIn(theorem, records[claim]["theorems"])
        self.assertEqual({"GW-ORDER": "conditional", "GW-ACCOUNT": "conditional",
                          "TS-OFF": "path-restricted", "TS-PERSIST": "disproved-in-model",
                          "EM-CHANNEL": "path-restricted", "EM-RESTART": "conditional"},
                         {claim: row["status"] for claim, row in records.items()})
        for claim, row in records.items():
            if claim != "TS-PERSIST":
                self.assertIn(row["status"], ("conditional", "path-restricted"))
            self.assertTrue(row["scope"])

    def test_disproof_needs_a_listed_claim_and_its_refutations(self):
        status, proofs, scope = ASSESSMENTS["TS-PERSIST"]
        with patch.dict(ASSESSMENTS, {"TS-OFF": (status, proofs, scope)}):
            with self.assertRaisesRegex(ValueError, "unreviewed verdict"):
                reviewed_claims()
        for theorem in ("TasmotaPersist.latestRefuted", "TasmotaPersist.OpenFailure.mountedRefuted"):
            fewer = [name for name in proofs if name != theorem]
            with self.subTest(theorem=theorem), \
                    patch.dict(ASSESSMENTS, {"TS-PERSIST": (status, fewer, scope)}):
                with self.assertRaisesRegex(ValueError, "without its refutation"):
                    reviewed_claims()

    def test_rejects_missing_unaudited_and_promoted_claims(self):
        with patch.dict(ASSESSMENTS):
            del ASSESSMENTS["GW-ORDER"]
            with self.assertRaisesRegex(ValueError, "exactly one"):
                reviewed_claims()
        for status, proofs, scope in (
                ("conditional", ["Proof.absent"], "unregistered"),
                ("closed", ["GatewayAdmissionSchedule.everyPrefix"], "no review"),
                ("conditional", ["GatewayAdmissionSchedule.everyPrefix"], "")):
            with patch.dict(ASSESSMENTS, {"GW-ORDER": (status, proofs, scope)}):
                with self.assertRaises(ValueError):
                    reviewed_claims()
