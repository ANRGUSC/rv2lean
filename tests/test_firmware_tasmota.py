import re
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from firmware_tasmota import DROM, IMAGE, WINDOWS, check, check_drom, image_source, packets


class TasmotaTest(unittest.TestCase):
    def test_mixed_width_bounds(self):
        code = bytes.fromhex("aa87034111008280")
        self.assertEqual(packets(0x1000, code, 0x1002, 0x1008),
                         [(0x1002, code[2:6]), (0x1006, code[6:])])
        for lo, hi in [(2, 4), (4, 8), (1, 8), (0, 9), (2, 2), (-2, 8)]:
            with self.subTest(lo=lo, hi=hi), self.assertRaises(ValueError):
                packets(0x1000, code, 0x1000 + lo, 0x1000 + hi)

    def test_read_only_data(self):
        regions = [(addr, len(v), False, v) for addr, v in DROM.items()]
        check_drom(regions)
        for i, (addr, size, _, buf) in enumerate(regions):
            changed = bytes([buf[0] ^ 1]) + buf[1:]
            for replacement in [(addr, size, False, changed), (addr, size, True, buf)]:
                with self.subTest(addr=hex(addr)), self.assertRaisesRegex(ValueError, hex(addr)):
                    check_drom(regions[:i] + [replacement] + regions[i+1:])
        with self.assertRaises(ValueError):
            check_drom(regions + [regions[0]])

    def test_all_committed_ranges_regenerate(self):
        # Structural round trip, independent of availability of the paired build.
        # The CLI additionally re-derives these bytes from the original ELF/app.
        source = IMAGE.read_text()
        rows = re.findall(r"^      \.(?:half|full) (.+), -- (0x[0-9a-f]+)$", source, re.M)
        code = {int(pc, 16): bytes(int(b, 16) for b in re.findall(r"0x[0-9a-f]{2}", row))
                for row, pc in rows}
        self.assertEqual(len(rows), len(code))
        chunks = []
        for name, ranges in WINDOWS.items():
            for lo, hi in ranges:
                buf = b"".join(code[pc] for pc in sorted(code) if lo <= pc < hi)
                chunks.append((lo, hi, name, packets(lo, buf, lo, hi)))
        chunks.sort()
        self.assertEqual(image_source(chunks), source)
        with self.assertRaisesRegex(ValueError, "overlapping"):
            image_source([chunks[0]] + chunks)
        for lo, _, _, seq in chunks:
            pc, original = seq[0]
            seq[0] = pc, original[:-1] + bytes([original[-1] ^ 1])
            with self.subTest(pc=hex(lo)):
                self.assertNotEqual(image_source(chunks), source)
            seq[0] = pc, original

    def test_reject_wrong_pair_by_default(self):
        with self.assertRaisesRegex(ValueError, "ELF SHA-256"):
            check(b"other ELF", b"other BIN", IMAGE.read_bytes())
