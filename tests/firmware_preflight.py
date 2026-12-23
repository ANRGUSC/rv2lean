"""Executable-section identity controls on CI's bootable ESP-IDF fixture."""
from functools import reduce
from hashlib import sha256
from operator import xor
from pathlib import Path
from struct import unpack_from
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from firmware_preflight import preflight


class Preflight(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = Path(__file__).resolve().parents[1] / "build" / "idf"
        cls.elf = (root / "rv2lean_c3.elf").read_bytes()
        cls.app = (root / "rv2lean_c3.bin").read_bytes()

    def test_pair_and_frozen_digests(self):
        eh, ah = [sha256(s).hexdigest() for s in (self.elf, self.app)]
        result = preflight(self.elf, self.app, eh, ah)
        self.assertEqual(result["proof_status"], "not_attempted")
        self.assertEqual(result["app_sha256"], ah)
        self.assertEqual(result["elf_sha256"], eh)
        self.assertTrue(result["executable_sections"])

    def test_refuse_changed_elf(self):
        with self.assertRaisesRegex(ValueError, "descriptor"):
            preflight(self.elf + b" ", self.app)
        with self.assertRaisesRegex(ValueError, "recorded build"):
            preflight(self.elf + b" ", self.app, sha256(self.elf).hexdigest())

    def test_refuse_rehashed_changed_app_code(self):
        result = preflight(self.elf, self.app)
        offsets = result["executable_sections"]
        # Prefer changing a section not used to find the boot entry.
        entry = int(result["entry"], 16)
        section = next((s for s in offsets if not (
            int(s["address"], 16) <= entry < int(s["address"], 16) + s["size"]
        )), offsets[-1])
        bad = bytearray(self.app)
        bad[section["app_parts"][-1]["app_offset"]] ^= 1
        pos, checksum = 24, 0xef
        for _ in range(bad[1]):
            _, size = unpack_from("<II", bad, pos)
            pos += 8
            checksum = reduce(xor, bad[pos:pos+size], checksum)
            pos += size
        bad[-33] = checksum
        bad[-32:] = sha256(bad[:-32]).digest()
        with self.assertRaisesRegex(ValueError, "code differs|bytes differ"):
            preflight(self.elf, bytes(bad))


if __name__ == "__main__":
    unittest.main()
