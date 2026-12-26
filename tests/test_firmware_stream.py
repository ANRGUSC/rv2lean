"""EM-D line and lookup proof input controls."""
import os
from pathlib import Path
import random
import shutil
import struct
import subprocess
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from firmware_edge import changed_pair
from firmware_preflight import preflight
from firmware_stream import CODE, TARGET, INIT, STARTUP, generate


class StreamBinding(unittest.TestCase):
    def test_exact_identity_is_default(self):
        with self.assertRaisesRegex(ValueError, "ELF SHA-256"):
            generate(b"wrong firmware", b"wrong bin")

    def test_pinned_slices(self):
        regions = {name: (start, end) for name, start, end in CODE}
        self.assertEqual(len(regions), len(CODE))
        for name, pc in (("retryTest", 0x42011076), ("receive", 0x4201128C), ("ingest", 0x420112A4),
                         ("accumulate", 0x42011368), ("advance", 0x4201133E),
                         ("callbackLaunch", 0x42010F10), ("iterator", 0x420117DA),
                         ("findKey", 0x420116EE), ("resolveSlot", 0x42010B82),
                         ("versionLine", 0x420110D2), ("versionLine", 0x420111B8),
                         ("loopPrologue", 0x420111D6)):
            self.assertLessEqual(regions[name][0], pc)
            self.assertLess(pc, regions[name][1])

    @unittest.skipUnless(os.getenv("RV2LEAN_EMON_PAIR"), "requires EM-D pair")
    def test_all_rebound_slices_change_the_lean_input(self):
        root = Path(os.environ["RV2LEAN_EMON_PAIR"])
        raw = (root / "firmware.elf").read_bytes()
        app = (root / "firmware.bin").read_bytes()
        ident = preflight(raw, app)
        self.assertEqual(generate(raw, app), TARGET.read_bytes())
        self.assertEqual(generate(raw, app, startup=True), STARTUP.read_bytes())
        for name, pc, _ in CODE + INIT:
            startup = name in {row[0] for row in INIT}
            source = STARTUP.read_bytes() if startup else TARGET.read_bytes()
            with self.subTest(name=name):
                section, = [s for s in ident["executable_sections"]
                            if 0 <= pc - int(s["address"], 16) < s["size"]]
                offset = section["elf_offset"] + pc - int(section["address"], 16)
                mutated = changed_pair(raw, app, ident, pc, offset, 4 if raw[offset] & 3 == 3 else 2)
                with self.assertRaisesRegex(ValueError, "differs from the recorded build"):
                    generate(*mutated, startup=startup)
                self.assertNotEqual(generate(*mutated, compare_build=True, startup=startup), source)

    def test_version_parser_and_loop_windows_are_contiguous(self):
        # The two ranges meet each other and the epilogue. A gap would leave
        # part of the return path unbound.
        regions = {name: (start, end) for name, start, end in CODE}
        self.assertEqual(regions["versionLine"], (0x420110AC, 0x420111BA))
        self.assertEqual(regions["loopPrologue"], (0x420111BA, 0x420111E2))
        self.assertEqual(regions["loopEntry"][0], regions["loopPrologue"][1])

    @unittest.skipUnless(os.getenv("RV2LEAN_EMON_PAIR"), "requires EM-D pair")
    def test_every_instruction_of_the_return_path_is_bound(self):
        root = Path(os.environ["RV2LEAN_EMON_PAIR"])
        raw = (root / "firmware.elf").read_bytes()
        app = (root / "firmware.bin").read_bytes()
        ident = preflight(raw, app)
        source = TARGET.read_bytes()
        count = 0
        for name, start, end in CODE:
            if name not in ("versionLine", "loopPrologue"):
                continue
            section, = [s for s in ident["executable_sections"]
                        if 0 <= start - int(s["address"], 16) < s["size"]]
            base = section["elf_offset"] - int(section["address"], 16)
            pc = start
            while pc < end:
                width = 4 if raw[base + pc] & 3 == 3 else 2
                with self.subTest(name=name, pc=hex(pc)):
                    mutated = changed_pair(raw, app, ident, pc, base + pc, width)
                    with self.assertRaisesRegex(ValueError, "differs from the recorded build"):
                        generate(*mutated)
                    self.assertNotEqual(generate(*mutated, compare_build=True), source)
                pc += width
                count += 1
            self.assertEqual(pc, end)
        self.assertEqual(count, 95 + 18)

    # This compares Lean and host arithmetic only. It uses no firmware bytes.
    @unittest.skipUnless(shutil.which("lake"), "requires the pinned Lean toolchain")
    def test_binary32_contract_against_host_encoding(self):
        # A uint32 is exactly representable as a host binary64 input.
        # Probe both sides of every binade, including both tie directions.
        rng = random.Random(251221)
        samples = {0, 1, 2**32 - 1}
        for exponent in range(32):
            for delta in range(-260, 261):
                n = (1 << exponent) + delta
                if 0 <= n < 1 << 32:
                    samples.add(n)
        samples.update(rng.getrandbits(32) for _ in range(100_000))
        values = sorted(samples)
        root = Path(__file__).resolve().parents[1]
        subprocess.run(["lake", "build", "EmonBinary32"], cwd=root, check=True,
                       stdout=subprocess.DEVNULL)
        output = subprocess.check_output(
            ["lake", "env", "lean", "--run", "tests/EmonBinary32Probe.lean"],
            cwd=root, input="".join(f"{n}\n" for n in values), text=True)
        bits = [int(b) for b in output.splitlines()]
        self.assertEqual(len(bits), len(values))
        for n, actual in zip(values, bits):
            expected, = struct.unpack(">I", struct.pack(">f", n))
            self.assertEqual(expected, actual, f"binary32 mismatch at {n}")
