"""Host-side tests for the conservative direct-edge certificate producer."""
import sys
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from firmware_edge import changed_pair, direct_jump, lean_text, packet_at
from firmware_preflight import preflight
from test_firmware_preflight import fixture_bin, fixture_elf


class Edge(unittest.TestCase):
    def test_mixed_width_direct_jumps(self):
        data = bytes.fromhex("0120eff0dfff")
        self.assertEqual(direct_jump(data[:2]), (1, 0))
        self.assertEqual(direct_jump(data[2:]), (1, -4))
        self.assertEqual(packet_at(0x1000, data, 0x1002), data[2:])
        with self.assertRaisesRegex(ValueError, "not a complete instruction"):
            packet_at(0x1000, data, 0x1004)
        self.assertIn("kernel_selected", lean_text(data, 0x1000, data[2:], 0x1002, 1, -4))

    def test_rebound_image_has_valid_new_pair_and_fails_old_digest(self):
        elf = fixture_elf()
        app = fixture_bin(elf)
        prior = preflight(elf, app)
        pc = int(prior["entry"], 16)
        offset = prior["executable_sections"][0]["elf_offset"]
        new_elf, new_app = changed_pair(elf, app, prior, pc, offset, 4)
        new = preflight(new_elf, new_app)
        self.assertNotEqual(new["elf_sha256"], prior["elf_sha256"])
        self.assertNotEqual(new["app_sha256"], prior["app_sha256"])
        with self.assertRaisesRegex(ValueError, "differs from the recorded build"):
            preflight(new_elf, new_app, prior["elf_sha256"], prior["app_sha256"])


if __name__ == "__main__":
    unittest.main()
