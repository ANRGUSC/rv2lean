"""Binding mutation controls. No firmware download or system cross tools required."""
import os
import sys
import unittest
from io import BytesIO
from pathlib import Path

from elftools.elf.elffile import ELFFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from firmware_edge import changed_pair
from firmware_emon import (CODE, DATA, PROOF_INPUT, STORAGE, check_storage, generate,
                           UART_METHODS, check_uart,
                           packets, render, window)
from firmware_preflight import preflight


class EmonBindingTest(unittest.TestCase):
    def test_exact_pair_required_before_elf_inspection(self):
        with self.assertRaisesRegex(ValueError, "ELF SHA-256"):
            generate(b"unrelated ELF", b"unrelated app")

    def test_every_code_and_data_window_is_consumed(self):
        code = [(start, bytes(end-start)) for _, start, end in CODE]
        data = [(start, expected) for _, start, expected in DATA]
        baseline = render(code, data)
        for i, (name, _, _) in enumerate(CODE):
            with self.subTest(name=name):
                start, raw = code[i]
                altered = (start, raw[:-1] + b"\x01")
                self.assertNotEqual(render(code[:i]+[altered]+code[i+1:], data), baseline)
        for i, (name, start, expected) in enumerate(DATA):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, name):
                altered = (start, expected[:-1] + b"\x01")
                render(code, data[:i]+[altered]+data[i+1:])

    def test_windows_are_contained_and_unique(self):
        sections = [(16, b"abcd")]
        self.assertEqual(window(sections, 16, 20), b"abcd")
        for options, start, end in [(sections*2, 16, 20), (sections, 15, 20),
                                    (sections, 16, 21), (sections, 17, 17)]:
            with self.assertRaisesRegex(ValueError, "missing or ambiguous"):
                window(options, start, end)

    def test_widths_and_truncation(self):
        self.assertEqual(packets(bytes.fromhex("014763e09702")),
                         ".half 0x01 0x47,\n   .full (0x63, 0xe0, 0x97, 0x02)")
        for code in (b"\x00", b"\x03\x00", b"\x01\x00\x03\x00\x00"):
            with self.assertRaisesRegex(ValueError, "incomplete instruction"):
                packets(code)


@unittest.skipUnless(os.getenv("RV2LEAN_EMON_PAIR"), "set RV2LEAN_EMON_PAIR for EM-D controls")
class RealEmonPair(unittest.TestCase):
    def test_storage_layout_is_checked_separately_from_code(self):
        raw = (Path(os.environ["RV2LEAN_EMON_PAIR"]) / "firmware.elf").read_bytes()
        elf = ELFFile(BytesIO(raw))
        check_storage(elf)
        table = elf.get_section_by_name(".symtab")
        self.assertEqual(elf.elfclass, 32)
        for i, symbol in enumerate(table.iter_symbols()):
            if symbol.name not in STORAGE:
                continue
            # Both the base and extent matter for the line-buffer layout.
            for offset in (4, 8):
                with self.subTest(name=symbol.name, offset=offset):
                    modified = bytearray(raw)
                    modified[table["sh_offset"] + i * table["sh_entsize"] + offset] ^= 1
                    with self.assertRaisesRegex(ValueError, "unexpected storage layout"):
                        check_storage(ELFFile(BytesIO(modified)))

    def test_bss_layout_matches_startup_fixture(self):
        raw = (Path(os.environ["RV2LEAN_EMON_PAIR"]) / "firmware.elf").read_bytes()
        elf = ELFFile(BytesIO(raw))
        self.assertEqual(elf.elfclass, 32)
        section_number = elf.get_section_index(".dram0.bss")
        header = elf["e_shoff"] + section_number * elf["e_shentsize"]
        # Both mutations still leave the two object slots inside BSS.
        for field, offset in (("sh_addr", 12), ("sh_size", 20)):
            with self.subTest(field=field):
                modified = bytearray(raw)
                modified[header + offset] ^= 16
                with self.assertRaisesRegex(ValueError, "unexpected .dram0.bss layout"):
                    check_storage(ELFFile(BytesIO(modified)))
        symbols = elf.get_section_by_name(".symtab")
        for name in ("_bss_start", "_bss_end"):
            with self.subTest(symbol=name):
                i, = (i for i, s in enumerate(symbols.iter_symbols()) if s.name == name)
                modified = bytearray(raw)
                modified[symbols["sh_offset"] + i * symbols["sh_entsize"] + 4] ^= 16
                with self.assertRaisesRegex(ValueError, "unexpected BSS boundary " + name):
                    check_storage(ELFFile(BytesIO(modified)))

    def test_uart_slots_are_bound_in_both_images(self):
        raw = (Path(os.environ["RV2LEAN_EMON_PAIR"]) / "firmware.elf").read_bytes()
        elf = ELFFile(BytesIO(raw))
        slots = [(addr, pc.to_bytes(4, "little")) for _, addr, pc in UART_METHODS]
        check_uart(elf, slots, slots)
        for index, (addr, _) in enumerate(slots):
            wrong = slots.copy()
            wrong[index] = (addr, slots[(index + 1) % len(slots)][1])
            for side in range(2):
                args = [slots, slots]
                args[side] = wrong
                with self.subTest(slot=index, side=side), self.assertRaisesRegex(ValueError, "UART method"):
                    check_uart(elf, *args)

    def test_rebound_counter_branch_changes_proof_input(self):
        pair = Path(os.environ["RV2LEAN_EMON_PAIR"])
        raw = (pair / "firmware.elf").read_bytes()
        binary = (pair / "firmware.bin").read_bytes()
        original = generate(raw, binary)
        self.assertEqual(original, PROOF_INPUT.read_bytes())
        identity = preflight(raw, binary)
        pc = next(start for name, start, _ in CODE if name == "compareCount")
        section, = [s for s in identity["executable_sections"]
                    if 0 <= pc - int(s["address"], 16) < s["size"]]
        offset = section["elf_offset"] + pc - int(section["address"], 16)
        # Change the branch displacement, preserving packet width and
        # re-binding both the descriptor and the application checksums.
        altered = changed_pair(raw, binary, identity, pc, offset, 4)
        with self.assertRaisesRegex(ValueError, "differs from the recorded build"):
            generate(*altered)
        self.assertNotEqual(generate(*altered, compare_build=True), original)
