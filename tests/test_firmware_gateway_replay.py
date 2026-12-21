"""Gateway image inventory and real paired-executable replay controls."""
import os
from pathlib import Path
import re
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from firmware_edge import changed_pair
from firmware_gateway_replay import IMAGES, SOURCES, certificate, check, derive
from firmware_preflight import preflight


class GatewayReplay(unittest.TestCase):
    def test_all_named_gateway_images_registered(self):
        declared = {
            f"{path.stem}.{name}"
            for path in SOURCES.glob("Gateway*.lean")
            for name in re.findall(r"\bdef\s+(\w+)\s*:\s*C\.Image\s*:=", path.read_text())
        }
        self.assertEqual(declared, set(IMAGES))

    def test_no_image_can_extend_past_the_selected_function(self):
        functions = {}
        for symbol, pc, size in IMAGES.values():
            start, end = functions.get(symbol, (pc, pc))
            functions[symbol] = (min(start, pc), max(end, pc + size))
        bodies = {s: (base, bytes(end - base)) for s, (base, end) in functions.items()}
        source, windows = certificate(bodies)
        self.assertEqual({item["image"] for item in windows}, set(IMAGES))
        self.assertEqual(source.count("_mutation : extract"), len(IMAGES))
        for symbol, (base, data) in bodies.items():
            with self.subTest(symbol=symbol), self.assertRaisesRegex(ValueError, "extent outside"):
                certificate({**bodies, symbol: (base, data[:-1])})


@unittest.skipUnless(os.getenv("RV2LEAN_GATEWAY_PAIR"), "set RV2LEAN_GATEWAY_PAIR for GW-D controls")
class RealGatewayPair(unittest.TestCase):
    def test_rebound_constructor_cannot_reuse_the_proof(self):
        pair = Path(os.environ["RV2LEAN_GATEWAY_PAIR"])
        raw = (pair / "firmware.elf").read_bytes()
        binary = (pair / "firmware.bin").read_bytes()
        identity = preflight(raw, binary)
        _, pc, _ = IMAGES["GatewayQueueLocal.copyCtor"]
        section, = [s for s in identity["executable_sections"]
                    if 0 <= pc - int(s["address"], 16) < s["size"]]
        offset = section["elf_offset"] + pc - int(section["address"], 16)
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            source, report = derive(raw, binary, work)
            self.assertEqual(derive(raw, binary, work, report), (source, report))
            with self.assertRaisesRegex(ValueError, "stale or altered"):
                derive(raw, binary, work, {**report, "images": []})
            # Change the operand in both files and regenerate all checksums.
            # Fresh extraction must still fail in Lean, even without a prior.
            elf2, app2 = changed_pair(raw, binary, identity, pc, offset, 2)
            with self.assertRaisesRegex(ValueError, "differs from the recorded build"):
                derive(elf2, app2, work, report)
            changed, _ = derive(elf2, app2, work)
            self.assertNotEqual(changed, source)
            with self.assertRaisesRegex(ValueError, "rfl"):
                check(changed, work)
