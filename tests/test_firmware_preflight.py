"""Parser controls independent of ESP-IDF, not application evidence."""
from functools import reduce
from hashlib import sha256
from operator import xor
from pathlib import Path
import subprocess
from struct import pack
import sys
import tempfile
import unittest

TOOL = Path(__file__).resolve().parents[1] / "tools" / "firmware_preflight.py"
sys.path.insert(0, str(TOOL.parent))
from firmware_preflight import preflight

# Two different executable sections in one IRAM segment. The first contains
# the boot entry. This fixture tests identity and is never a benchmark success.
START = 0x40380000
CODE = bytes.fromhex("1300000067800000")


def fixture_elf(split_section=False, rtc=False):
    strings = b"\0.boot\0.body\0.shstrtab\0"
    sections = b"".join(pack("<10I", *entry) for entry in [
        (0,) * 10, (1, 1, 6, START, 52, 8 if split_section else 4, 0, 0, 4, 0),
        (7, 1, 6, 0x50000000 if rtc else START + 4, 56, 0 if split_section else 4, 0, 0, 4, 0),
        (13, 3, 0, 0, 60, len(strings), 0, 0, 1, 0),
    ])
    return pack("<16sHHIIIIIHHHHHH", b"\x7fELF\1\1\1", 2, 243, 1, START,
                0, 60 + len(strings), 1, 52, 0, 0, 40, 4, 3) + CODE + strings + sections


def fixture_bin(elf, code=CODE, split_section=False, gap=0, rtc=False):
    header = bytearray(24)
    header[0], header[1], header[12], header[23] = 0xe9, 3 if split_section or rtc else 2, 5, 1
    header[4:8] = pack("<I", START)
    descriptor = bytes.fromhex("3254cdab") + bytes(140) + sha256(elf).digest()
    body = header + pack("<II", 0x3c000020, len(descriptor)) + descriptor
    if split_section or rtc:
        body += pack("<II", START, 4) + code[:4]
        body += pack("<II", 0x50000000 if rtc else START + 4 + gap, 4) + code[4:]
    else:
        body += pack("<II", START, len(code)) + code
    body += bytes(15 - len(body) % 16) + bytes([reduce(xor, descriptor + code, 0xef)])
    return bytes(body) + sha256(body).digest()


class TestFirmwarePreflight(unittest.TestCase):
    def test_two_sections(self):
        elf = fixture_elf()
        report = preflight(elf, fixture_bin(elf))
        self.assertEqual(report["proof_status"], "not_attempted")
        self.assertEqual([x["name"] for x in report["executable_sections"]], [".boot", ".body"])
        self.assertEqual(report["executable_sections"][1]["sha256"], sha256(CODE[4:]).hexdigest())

    def test_rehashed_mutation_after_boot_section(self):
        elf = fixture_elf()
        with self.assertRaisesRegex(ValueError, r"\.body: executable bytes differ"):
            preflight(elf, fixture_bin(elf, CODE[:4] + b"\0" * 4))

    def test_section_can_cross_adjacent_mappings(self):
        elf = fixture_elf(split_section=True)
        report = preflight(elf, fixture_bin(elf, split_section=True))
        (section,) = report["executable_sections"]
        self.assertEqual([part["size"] for part in section["app_parts"]], [4, 4])
        with self.assertRaisesRegex(ValueError, "not mapped"):
            preflight(elf, fixture_bin(elf, split_section=True, gap=4))
        with self.assertRaisesRegex(ValueError, "executable bytes differ"):
            preflight(elf, fixture_bin(elf, CODE[:4] + b"\0" * 4, split_section=True))

    def test_executable_rtc_region_is_checked_not_certified(self):
        elf = fixture_elf(rtc=True)
        result = preflight(elf, fixture_bin(elf, rtc=True))
        self.assertEqual(result["executable_sections"][1]["app_parts"][0]["region"], "rtc")
        self.assertEqual(result["proof_status"], "not_attempted")

    def test_build_pin_is_distinct(self):
        elf = fixture_elf()
        with self.assertRaisesRegex(ValueError, "recorded build"):
            preflight(elf, fixture_bin(elf), expected_app="0" * 64)

    def test_cli_fail_closed(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            elf = fixture_elf()
            (root / "app.elf").write_bytes(elf)
            (root / "app.bin").write_bytes(fixture_bin(elf, CODE[:4] + b"\0" * 4))
            run = subprocess.run([sys.executable, str(TOOL), str(root / "app.elf"),
                                  str(root / "app.bin")], capture_output=True, text=True)
            self.assertEqual(run.returncode, 2)
            self.assertEqual(run.stdout, "")
            self.assertIn("executable bytes differ", run.stderr)


if __name__ == "__main__":
    unittest.main()
