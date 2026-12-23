import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from firmware_gateway_queue import NORMAL, WINDOWS, bind_normal, bind_windows


class GatewayQueueBindingTest(unittest.TestCase):
    def test_every_window_rejects_changed_code(self):
        base = WINDOWS[0][1] - 2
        end = WINDOWS[-1][1] + len(WINDOWS[-1][2])
        fixture = bytearray(end - base)
        for _, pc, code in WINDOWS:
            fixture[pc - base:pc - base + len(code)] = code
        report = bind_windows(base, fixture)
        self.assertEqual([row["pc"] for row in report], [hex(pc) for _, pc, _ in WINDOWS])
        for name, pc, _ in WINDOWS:
            with self.subTest(window=name):
                changed = bytearray(fixture)
                changed[pc - base] ^= 1
                with self.assertRaisesRegex(ValueError, hex(pc)):
                    bind_windows(base, changed)

    def test_every_normal_window_rejects_changed_code(self):
        windows = {sym: (pc, code) for _, sym, pc, code in NORMAL}
        self.assertEqual(len(bind_normal(windows)), len(NORMAL))
        for name, sym, pc, code in NORMAL:
            with self.subTest(window=name):
                changed = bytearray(code)
                changed[-1] ^= 1
                with self.assertRaisesRegex(ValueError, hex(pc)):
                    bind_normal(dict(windows, **{sym: (pc, changed)}))
