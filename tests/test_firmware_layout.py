"""The heap origin must agree with the ELF marker and the Lean source."""
from io import BytesIO
import os
from pathlib import Path
import sys
import unittest

from elftools.elf.elffile import ELFFile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from firmware_layout import check, heap_start, linked_storage


class FirmwareLayout(unittest.TestCase):
    def test_frozen_bounds(self):
        bases = {"emonwifi": 0x3fc9a180, "gateway": 0x3fca2440, "tasmota": 0x3fc9c3a0}
        source = (ROOT / "benchmarks/firmware-c3/FirmwareHeap.lean").read_bytes()
        check(bases, source)
        for app in bases:
            with self.subTest(app=app), self.assertRaisesRegex(ValueError, "heap limits"):
                check({**bases, app: 0x3fc80000}, source)
        with self.assertRaisesRegex(ValueError, "three heap starts"):
            check({"gateway": 0x3fca2440}, source)

    @unittest.skipUnless(os.getenv("RV2LEAN_TASMOTA_PAIR"), "TS-D pair unavailable")
    def test_reserved_memory_and_alignment_padding(self):
        raw = (Path(os.environ["RV2LEAN_TASMOTA_PAIR"]) / "firmware.elf").read_bytes()
        self.assertEqual(heap_start(raw), 0x3fc9c3a0)
        elf = ELFFile(BytesIO(raw))
        # Alter only the section size in a local copy of the ELF32 header table.
        # A shorter heap marker leaves a gap. Enlarging BSS would overlap the heap.
        for name, size, reason in ((".dram0.heap_start", 0, "heap marker"),
                                   (".dram0.bss", 0x10000, "dynamic memory")):
            index = elf.get_section_index(name)
            field = elf["e_shoff"] + index * elf["e_shentsize"] + 20
            changed = raw[:field] + size.to_bytes(4, "little") + raw[field + 4:]
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, reason):
                heap_start(changed)

    @unittest.skipUnless(os.getenv("RV2LEAN_GATEWAY_PAIR"), "GW-D pair unavailable")
    def test_cached_count_is_signed_minus_one_in_the_loaded_image(self):
        pair = Path(os.environ["RV2LEAN_GATEWAY_PAIR"])
        raw = (pair / "firmware.elf").read_bytes()
        app = (pair / "firmware.bin").read_bytes()
        elf = ELFFile(BytesIO(raw))
        record = linked_storage("gateway", raw, app, elf["e_entry"])
        self.assertEqual(record["queueLength"]["initialized_bytes"], "ffffffff")
        self.assertEqual(record["_Z9jsonQueueB5cxx11"]["size"], 40)
        data = elf.get_section_by_name(".dram0.data")
        pos = data["sh_offset"] + 0x3fc94d0c - data["sh_addr"]
        changed = raw[:pos] + bytes(4) + raw[pos+4:]
        with self.assertRaisesRegex(ValueError, "ELF queueLength initializer"):
            linked_storage("gateway", changed, app, elf["e_entry"])
