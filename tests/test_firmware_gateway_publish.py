"""Regression checks for regeneration of the compiled dispatch witness."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from firmware_gateway_publish import BODY, BOUNDARIES, LITERALS, image, render, window


class GatewayPublishTest(unittest.TestCase):
    def setUp(self):
        self.windows = [(pc, bytes(size)) for _, pc, size in BOUNDARIES]
        self.windows.extend((pc, bytes(end-pc)) for _, pc, end in BODY)
        self.drom = [(addr, name.encode().ljust(8, b"\0")) for name, addr in LITERALS]

    def test_rebind_every_window(self):
        baseline = render(self.windows, self.drom)
        for index, (pc, data) in enumerate(self.windows):
            with self.subTest(pc=hex(pc)):
                changed = self.windows.copy()
                changed[index] = (pc, data[:-1]+b"\x01")
                self.assertNotEqual(render(changed, self.drom), baseline)

    def test_rebind_data(self):
        baseline = render(self.windows, self.drom)
        for index, (addr, data) in enumerate(self.drom):
            with self.subTest(addr=hex(addr)):
                changed = self.drom.copy()
                changed[index] = (addr, b"x"+data[1:])
                with self.assertRaisesRegex(ValueError, hex(addr)):
                    render(self.windows, changed)
                # Every byte in the final compared word matters.
                changed[index] = (addr, data[:-1]+b"x")
                self.assertNotEqual(render(self.windows, changed), baseline)

    def test_missing_and_ambiguous_mapping(self):
        for parts in [[], [(10, b"ab")], [(10, b"abcd"), (11, b"bc")]]:
            with self.assertRaisesRegex(ValueError, "missing or ambiguous bytes"):
                window(parts, 11, 2)

    def test_mixed_width_and_bad_packets(self):
        text = image(10, bytes.fromhex("014513050000"))
        self.assertIn(".half 0x01 0x45, .full (0x13, 0x05, 0x00, 0x00)", text)
        for packet in ["01", "1305", "130500", "1f0000000000"]:
            with self.assertRaisesRegex(ValueError, "incomplete or unsupported"):
                image(10, bytes.fromhex(packet))
