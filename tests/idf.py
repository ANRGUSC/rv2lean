"""Negative cases on a real IDF image, including a rehashed code change."""
from hashlib import sha256
import json
from pathlib import Path
import sys
from types import SimpleNamespace
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from firmware import select


class ImageTest(unittest.TestCase):
    def test_binding(self):
        folder = Path("build/idf")
        elf = (folder / "rv2lean_c3.elf").read_bytes()
        app = (folder / "rv2lean_c3.bin").read_bytes()
        report = json.loads((folder / "IdFMerge.json").read_text())
        data = report["idf"]
        self.assertEqual(sha256(app).hexdigest(), data["sha256"])
        self.assertTrue({"iram", "irom", "dram", "drom"} <= {s["kind"] for s in data["segments"]})
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "trial.bin"
            args = SimpleNamespace(symbol="merge_component", include=[], esp32_c3=True,
                                   idf_app=path, size=None, address=None)
            path.write_bytes(app)
            with self.assertRaisesRegex(ValueError, "descriptor"):
                select(elf+b" ", args, {})
            with self.assertRaisesRegex(ValueError, "DROM"):
                select(elf, SimpleNamespace(**{**vars(args), "idf_app": None}), {})
            bad = bytearray(app)
            bad[data["selected_offset"]] ^= 1
            path.write_bytes(bad)
            with self.assertRaisesRegex(ValueError, "digest"):
                select(elf, args, {})
            bad[-33] ^= 1
            bad[-32:] = sha256(bad[:-32]).digest()
            path.write_bytes(bad)
            with self.assertRaisesRegex(ValueError, "selected code differs"):
                select(elf, args, {})


if __name__ == "__main__":
    unittest.main()
