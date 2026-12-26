"""TS-D persistence packet, assumption and full-record controls."""
import os
from pathlib import Path
import re
import struct
import sys
import unittest
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from firmware_persist import (DATA, HEAP_BOUNDARIES, HEAP_EXPECTED, HEAP_RAM, HEAP_ROM, HEAP_TABLE, HEAP_WINDOWS,
                              TABLE, WINDOWS, check, constants, heap_render, literals, locations, packets, render)


def table_code(path):
    rows = re.findall(r"^\s+\.(?:half|full) (.+), -- (0x[0-9a-f]+)$", path.read_text(), re.M)
    code = {int(pc, 16): bytes(int(b, 16) for b in re.findall(r"0x[0-9a-f]{2}", row)) for row, pc in rows}
    if len(code) != len(rows):
        raise AssertionError("repeated instruction address")
    return code


def table_chunks(windows, code):
    chunks = []
    for name, ranges in windows.items():
        for lo, hi in ranges:
            raw = b"".join(code[pc] for pc in sorted(code) if lo <= pc < hi)
            chunks.append((lo, hi, name, packets(lo, raw, lo, hi)))
    return chunks


def table_constants(path):
    body = path.read_text().split("def flash ", 1)[1]
    return {int(addr, 16): bytes(int(b, 16) for b in re.findall(r"0x([0-9a-f]{2})\b", data))
            for addr, data in re.findall(r"\((0x[0-9a-f]{8}), \[([^\]]*)\]\)", body)}


def constant_regions(data):
    return [(addr, len(buf), addr in HEAP_RAM, buf) for addr, buf in data.items()]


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

    def test_open_path_packets_and_mutations(self):
        code = table_code(HEAP_TABLE)
        chunks = table_chunks(HEAP_WINDOWS, code)
        self.assertEqual(sum(len(c[3]) for c in chunks), len(code))
        data = table_constants(HEAP_TABLE)
        source = HEAP_TABLE.read_text()
        self.assertEqual(heap_render(chunks, data), source)
        for lo, _, name, seq in chunks:
            for index in (0, len(seq) // 2, len(seq) - 1):
                pc, original = seq[index]
                seq[index] = pc, original[:-1] + bytes([original[-1] ^ 1])
                with self.subTest(function=name, pc=hex(pc)):
                    self.assertNotEqual(heap_render(chunks, data), source)
                seq[index] = pc, original

    def test_open_path_constants_and_mutations(self):
        data = table_constants(HEAP_TABLE)
        self.assertEqual({a: len(b) for a, b in data.items()},
                         {a: n for a, (n, _) in {**HEAP_ROM, **HEAP_RAM}.items()})
        self.assertEqual(constants(constant_regions(data)), data)
        chunks = table_chunks(HEAP_WINDOWS, table_code(HEAP_TABLE))
        for addr, buf in data.items():
            for i in range(len(buf)):
                changed = {**data, addr: buf[:i] + bytes([buf[i] ^ 1]) + buf[i+1:]}
                with self.subTest(addr=hex(addr + i)):
                    self.assertNotEqual(heap_render(chunks, changed), HEAP_TABLE.read_text())
            # A constant that is absent, or in memory of the other kind, is no constant.
            for regions in (constant_regions({a: b for a, b in data.items() if a != addr}),
                            [(a, n, w != (a == addr), b) for a, n, w, b in constant_regions(data)]):
                with self.assertRaisesRegex(ValueError, hex(addr)):
                    constants(regions)
        for addr, value in HEAP_EXPECTED.items():
            base = max(a for a in data if a <= addr)
            i = addr - base
            changed = {**data, base: data[base][:i] + bytes([value[0] ^ 1]) + data[base][i+1:]}
            with self.assertRaisesRegex(ValueError, hex(addr)):
                constants(constant_regions(changed))

    def test_every_contract_is_a_bound_call_outside_the_table(self):
        source = HEAP_TABLE.with_name("TasmotaHeapFailure.lean").read_text()
        model = source.split("def reply ", 1)[1].split("def run ", 1)[0]
        used = {int(pc, 16) for pc in re.findall(r"cpu\.pc = (0x[0-9a-f]+)", model)}
        # lfs_file_opencfg is bound because the control theorem stops there.
        self.assertEqual(used, set(HEAP_BOUNDARIES.values()) - {HEAP_BOUNDARIES["lfs_file_opencfg"]})
        for name, addr in HEAP_BOUNDARIES.items():
            for ranges in HEAP_WINDOWS.values():
                for lo, hi in ranges:
                    self.assertFalse(lo <= addr < hi, name)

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
        heap = HEAP_TABLE.read_bytes()
        self.assertEqual(report["open_path"]["windows"], sum(map(len, HEAP_WINDOWS.values())))
        for old, new in ((b".half", b".full"), (b"0x3c1e4170, [0x20", b"0x3c1e4170, [0x21")):
            self.assertIn(old, heap)
            with self.assertRaisesRegex(ValueError, "open-path"):
                check(elf, app, table, heap.replace(old, new, 1))


if __name__ == "__main__":
    unittest.main()
