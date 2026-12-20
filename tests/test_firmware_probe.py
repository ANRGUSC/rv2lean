"""Classification controls; simulated tool responses are not Lean evidence."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from unittest import TestCase, main
from unittest.mock import patch

from test_firmware_preflight import fixture_bin, fixture_elf

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from firmware_probe import measure


class Probe(TestCase):
    def setUp(self):
        self.elf = fixture_elf()
        self.app = fixture_bin(self.elf)

    def report(self, args, **overrides):
        module, report = Path(args[3]), Path(args[-1])
        module.write_text("-- synthetic unit test response, not a theorem\n")
        report.write_text(json.dumps({"sha256": sha256(self.elf).hexdigest(),
                                      "idf": {"sha256": sha256(self.app).hexdigest()},
                                      "certificate": "whole state only", **overrides}))
        return subprocess.CompletedProcess(args, 0, "", "")

    def test_checked_probe_never_closes_application_guarantee(self):
        with patch("firmware_probe.select_names", return_value=[("foo", ["foo"])]):
            result = measure(self.elf, self.app, ["foo"], 1, run=lambda args, **_: self.report(args))
        self.assertEqual(result["attempts"][0]["status"], "checked_state_only")
        self.assertEqual(result["application_guarantees_closed"], 0)

    def test_wrong_elf_report_is_not_verified(self):
        with patch("firmware_probe.select_names", return_value=[("foo", ["foo"])]):
            result = measure(self.elf, self.app, ["foo"], 1,
                             run=lambda args, **_: self.report(args, sha256="0"*64))
        self.assertEqual(result["attempts"][0]["status"], "invalid_report")

    def test_missing_and_ambiguous_do_not_execute(self):
        with patch("firmware_probe.select_names", return_value=[("x", []), ("~f", ["f", "ff"])]):
            result = measure(self.elf, self.app, ["x", "~f"], 1, run=lambda *a, **k: self.fail("ran"))
        self.assertEqual([a["status"] for a in result["attempts"]],
                         ["symbol_not_found", "ambiguous_symbol"])

    def test_timeout_is_retained_in_report(self):
        def timeout(args, **kwargs):
            raise subprocess.TimeoutExpired(args, timeout=kwargs["timeout"])

        with patch("firmware_probe.select_names", return_value=[("foo", ["foo"])]):
            result = measure(self.elf, self.app, ["foo"], 1, run=timeout)
        self.assertEqual(result["attempts"][0]["status"], "timeout")
        self.assertEqual(result["application_guarantees_closed"], 0)


if __name__ == "__main__":
    main()
