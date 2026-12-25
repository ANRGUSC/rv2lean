"""Mutation controls for the command entry, linked relay and read-only tokens."""
import os
from pathlib import Path
import re
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import firmware_off as off
from firmware_tasmota import WINDOWS


class CommandTest(unittest.TestCase):
    def test_gpio_pointer_chain(self):
        context = (0x3fc8d178, 4, True, bytes.fromhex("10cdc83f"))
        hal = (0x3fc8cd10, 4, True, bytes.fromhex("00400060"))
        off.check_gpio_data([context, hal])
        for bad in ([(*context[:3], bytes.fromhex("80d1c83f")), hal],
                    [context, (*hal[:3], bytes(4))], [context], [context, hal, hal],
                    [context, (hal[0], 4, False, hal[3])]):
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, "GPIO pointer"):
                off.check_gpio_data(bad)

    def test_literals(self):
        regions = [(p, len(v), False, v) for p, v in off.DROM.items()]
        off.literals(regions)
        for i, (p, n, _, old) in enumerate(regions):
            new = bytes([old[0] ^ 1]) + old[1:]
            for bad in [(p, n, False, new), (p, n, True, old)]:
                with self.subTest(p=hex(p)), self.assertRaisesRegex(ValueError, hex(p)):
                    off.literals([*regions[:i], bad, *regions[i+1:]])

    def test_driver_target_permutation(self):
        table = off.DROM[0x3c177010]
        expected = {}
        for i, number in enumerate(off.DRIVER_IDS):
            name = f"Xdrv{number:02d}"
            expected[f"_Z{len(name)}{name}j"] = (int.from_bytes(table[4*i:4*i+4], "little"), 2)
        symbols = type("Fixture", (), {"select": staticmethod(expected.__getitem__)})
        off.driver_targets(symbols, table)
        with self.assertRaisesRegex(ValueError, "Xdrv01"):
            off.driver_targets(symbols, table[4:8] + table[:4] + table[8:])

    def test_sensor_target_permutation(self):
        expected = {}
        table = bytearray()
        for i, number in enumerate(off.SENSOR_IDS):
            name = f"Xsns{number:02d}"
            addr = 0x42060000 + 0x100 * i
            expected[f"_Z{len(name)}{name}j"] = (addr, 2)
            table.extend(addr.to_bytes(4, "little"))
        symbols = type("Fixture", (), {"select": staticmethod(expected.__getitem__)})
        off.sensor_targets(symbols, bytes(table))
        with self.assertRaisesRegex(ValueError, "Xsns01"):
            off.sensor_targets(symbols, bytes(table[4:8] + table[:4] + table[8:]))

    def test_dispatch_is_unambiguous(self):
        regions = [span for spans in WINDOWS.values() for span in spans]
        for mapping in (off.RANGES, off.DRIVER_RANGES):
            for spans in mapping.values():
                for lo, hi in spans:
                    self.assertTrue(all(end <= lo or hi <= start for start, end in regions))
                    regions.append((lo, hi))

    def test_all_committed_driver_packets(self):
        table = off.DRIVER_IMAGE.read_text()
        rows = re.findall(r"^  \.(?:half|full) (.+), -- (0x[0-9a-f]+)$", table, re.M)
        code = {int(pc, 16): bytes(int(b, 16) for b in re.findall(r"0x[0-9a-f]{2}", row))
                for row, pc in rows}
        self.assertEqual(len(rows), len(code))
        xsns_m = re.search(r'⟨⟨0x3c176f50, 192, false⟩, "([0-9a-f]+)"⟩', table)
        self.assertIsNotNone(xsns_m)
        drom_all = {0x3c176f50: bytes.fromhex(xsns_m.group(1)), **off.DRIVER_DROM}
        chunks = []
        for name, spans in off.DRIVER_RANGES.items():
            for lo, hi in spans:
                buf = b"".join(code[pc] for pc in sorted(code) if lo <= pc < hi)
                packets = off.packets(lo, buf, lo, hi)
                for i in range(0, len(packets), 16):
                    part = packets[i:i+16]
                    chunks.append((part[0][0], part[-1][0] + len(part[-1][1]), name, part))
        chunks.sort()
        self.assertEqual(off.render_drivers(chunks, drom_all), table)
        self.assertEqual(sum(len(seg) for _, _, _, seg in chunks), len(rows))
        with self.assertRaisesRegex(ValueError, "overlapping"):
            off.render_drivers([chunks[0], *chunks], drom_all)

    def test_all_committed_packets(self):
        table = off.IMAGE.read_text()
        rows = re.findall(r"^  \.(?:half|full) (.+), -- (0x[0-9a-f]+)$", table, re.M)
        code = {int(pc, 16): bytes(int(b, 16) for b in re.findall(r"0x[0-9a-f]{2}", row))
                for row, pc in rows}
        self.assertEqual(len(rows), len(code))
        chunks = []
        for name, spans in off.RANGES.items():
            for lo, hi in spans:
                buf = b"".join(code[pc] for pc in sorted(code) if lo <= pc < hi)
                packets = off.packets(lo, buf, lo, hi)
                for i in range(0, len(packets), 12):
                    part = packets[i:i+12]
                    chunks.append((part[0][0], part[-1][0] + len(part[-1][1]), name, part))
        chunks.sort()
        self.assertEqual(off.render(chunks), table)
        self.assertEqual(sum(len(seg) for _, _, _, seg in chunks), len(rows))
        with self.assertRaisesRegex(ValueError, "overlapping"):
            off.render([chunks[0], *chunks])

    @unittest.skipUnless(os.getenv("RV2LEAN_TASMOTA_PAIR"), "TS-D pair unavailable")
    def test_exact_pair_and_mutations(self):
        pair = Path(os.environ["RV2LEAN_TASMOTA_PAIR"])
        elf, app = (pair / "firmware.elf").read_bytes(), (pair / "firmware.bin").read_bytes()
        code, relay = off.IMAGE.read_bytes(), off.RELAY.read_bytes()
        drivers = off.DRIVER_IMAGE.read_bytes()
        report = off.check(elf, app, code, relay, drivers)
        self.assertEqual(report["application_guarantees_closed"], 0)
        self.assertEqual(report["packets"], 1003)
        self.assertEqual(report["driver_packets"], 1729)
        self.assertEqual(report["drivers"], 41)
        self.assertEqual(report["sensors"], 48)
        self.assertTrue(report["same_pair"])
        comparison = off.check(elf, app, code, relay, drivers, compare_build=True)
        self.assertNotEqual(comparison["gate"], report["gate"])
        self.assertTrue(comparison["same_pair"])
        with self.assertRaisesRegex(ValueError, "OFF command image"):
            off.check(elf, app, code.replace(b".half 0x", b".half 0y", 1), relay, drivers, compare_build=True)
        with self.assertRaisesRegex(ValueError, "OFF driver/GPIO image"):
            off.check(elf, app, code, relay, drivers.replace(b".half 0x", b".half 0y", 1), compare_build=True)
        for i, data in enumerate([elf, app, code, relay, drivers]):
            bad = [elf, app, code, relay, drivers]
            pos = data.index(b".half 0x") + 8 if i >= 2 else len(data) // 2
            bad[i] = data[:pos] + bytes([data[pos] ^ 1]) + data[pos+1:]
            with self.subTest(i=i), self.assertRaises(ValueError):
                off.check(*bad)
