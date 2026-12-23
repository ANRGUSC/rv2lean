"""TS-D persistence packet, assumption and full-record controls."""
import os
from pathlib import Path
import re
import struct
import sys
import unittest
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from firmware_persist import DATA, TABLE, WINDOWS, check, literals, locations, packets, render


class PersistTest(unittest.TestCase):
    def test_original_pair_required(self):
        with self.assertRaisesRegex(ValueError, "ELF SHA-256"):
            check(b"changed ELF", b"changed app", TABLE.read_bytes())

    def test_all_persistence_literals(self):
        regions = [(addr, len(buf), False, buf) for addr, buf in DATA.items()]
        literals(regions)
        for i, (addr, size, _, buf) in enumerate(regions):
            with self.subTest(addr=hex(addr)), self.assertRaisesRegex(ValueError, hex(addr)):
                changed = bytes([buf[0] ^ 1]) + buf[1:]
                literals(regions[:i] + [(addr, size, False, changed)] + regions[i + 1:])

    def test_packet_coverage_and_mutations(self):
        rows = re.findall(r"^\s+\.(?:half|full) (.+), -- (0x[0-9a-f]+)$", TABLE.read_text(), re.M)
        code = {int(pc, 16): bytes(int(b, 16) for b in re.findall(r"0x[0-9a-f]{2}", row))
                for row, pc in rows}
        self.assertEqual(len(rows), len(code))
        chunks = []
        for name, ranges in WINDOWS.items():
            for lo, hi in ranges:
                raw = b"".join(code[pc] for pc in sorted(code) if lo <= pc < hi)
                chunks.append((lo, hi, name, packets(lo, raw, lo, hi)))
        source = TABLE.read_text()
        self.assertEqual(render(chunks), source)
        for lo, _, _, seq in chunks:
            pc, original = seq[0]
            seq[0] = pc, original[:-1] + bytes([original[-1] ^ 1])
            with self.subTest(pc=hex(lo)):
                self.assertNotEqual(render(chunks), source)
            seq[0] = pc, original

    def test_location_and_dirty_check(self):
        loc = bytes.fromhex("00800c00" * 2)
        locations([(0x3fc8cc04, 8, True, loc)])
        for i in range(8):
            with self.assertRaisesRegex(ValueError, "settings locations"):
                locations([(0x3fc8cc04, 8, True, loc[:i] + bytes([loc[i] ^ 1]) + loc[i+1:])])
        src = TABLE.with_name("TasmotaPersist.lean").read_text()
        block = src.split("def beforeSaveCRC ", 1)[1].split("def crc ", 1)[0]
        table = [int(v, 16) for v in re.findall(r"0x[0-9a-f]+", block)]
        self.assertEqual(len(table), 14)
        buf = bytearray(4092)
        struct.pack_into("<HHII", buf, 0, 0x1209, 4096, 0, 0x0f060000)
        struct.pack_into("<I", buf, 4088, 0x65000000)
        for policy in range(6):
            buf[0x398] = policy
            self.assertEqual(zlib.crc32(buf, 0xffffffff), table[policy])
        struct.pack_into("<I", buf, 4, 1)
        struct.pack_into("<I", buf, 4088, 0x65000001)
        for old in range(6):
            buf[0x398] = old
            struct.pack_into("<H", buf, 14, 0x168 + 0x399*old)
            prior = zlib.crc32(buf, 0xffffffff)
            for policy in range(6):
                buf[0x398] = policy
                self.assertEqual(zlib.crc32(buf, 0xffffffff), prior ^ table[6 + (old ^ policy)])

    def test_crc_fixture_table(self):
        # Independent check for both generations and all policy values.
        src = TABLE.with_name("TasmotaPersist.lean").read_text()
        block = src.split("def crc ", 1)[1].split("def prepare", 1)[0]
        actual = [int(v, 16) for v in re.findall(r"0x[0-9a-f]{8}", block)]
        expected = []
        for generation in (1, 2):
            for policy in range(6):
                buf = bytearray(4096)
                struct.pack_into("<HHII", buf, 0, 0x1209, len(buf), generation, 0x0f060000)
                struct.pack_into("<I", buf, 4088, 0x65000000 + generation)
                buf[0x398] = policy
                checksum = sum((i+1) * v for i, v in enumerate(buf[:3584]) if i not in (14, 15))
                self.assertEqual(checksum, 0x163 + 5*generation + 0x399*policy)
                struct.pack_into("<H", buf, 14, checksum)
                expected.append(zlib.crc32(buf[:4092], 0xffffffff))
        self.assertEqual(actual, expected)

    @unittest.skipUnless(os.getenv("RV2LEAN_TASMOTA_PAIR"), "original TS-D pair unavailable")
    def test_pair_and_changed_table(self):
        root = Path(os.environ["RV2LEAN_TASMOTA_PAIR"])
        elf, app = [(root / f"firmware.{ext}").read_bytes() for ext in ("elf", "bin")]
        table = TABLE.read_bytes()
        report = check(elf, app, table)
        self.assertTrue(report["same_pair"])
        self.assertEqual(report["windows"], sum(map(len, WINDOWS.values())))
        self.assertEqual(report["application_guarantees_closed"], 0)
        with self.assertRaisesRegex(ValueError, "instruction mismatch"):
            check(elf, app, table.replace(b".half", b".full", 1))


if __name__ == "__main__":
    unittest.main()
