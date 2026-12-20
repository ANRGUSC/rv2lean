"""Schema and handoff controls. Actual semantic checking is run in candidate CI."""
from hashlib import sha256
from pathlib import Path
import sys
from unittest import TestCase
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from firmware_edge import direct_edge_fields, lean_text, replay
from firmware_handoff import compose_text


class HandoffRecord(TestCase):
    def test_shared_schema_builds_handoff(self):
        jump = bytes.fromhex("ef004000")
        fields = direct_edge_fields(0x1000, jump)
        self.assertEqual(fields, {"pc": "0x1000", "instruction_hex": "ef004000",
                                  "destination": "0x1004", "width": 4, "link_register": 1})
        proof = lean_text(jump, 0x1000, jump, 0x1000, 1, 4)
        source = compose_text(proof, fields, bytes.fromhex("0100"))
        self.assertIn("theorem next_instruction_is_in_the_linked_callee", source)

    def test_replay_compares_all_composition_fields(self):
        proof = "-- Lean module stand-in: host record validation only"
        valid = {"schema": 2, "elf_sha256": "e", "app_sha256": "b", "caller_symbol": "f",
                 "lean_sha256": sha256(proof.encode()).hexdigest(), "selected_function_sha256": "s",
                 **direct_edge_fields(0x1000, bytes.fromhex("ef004000"))}
        with patch("firmware_edge.derive", return_value=(valid, proof, None, None)), patch("firmware_edge.run_lean") as run:
            for key, changed in (("width", 2), ("link_register", 0), ("instruction_hex", "0000")):
                with self.subTest(key=key), self.assertRaisesRegex(ValueError, "regenerated selection"):
                    replay(b"", b"", {**valid, key: changed}, proof, None)
            run.assert_not_called()
            replay(b"", b"", valid, proof, None)
            run.assert_called_once()
