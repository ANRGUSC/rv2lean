"""Use the linked specimen from tools/firmware.sh. Mutate ELF32 program headers."""
from pathlib import Path
import io
import json
import struct
import sys
import unittest
from types import SimpleNamespace
from elftools.elf.elffile import ELFFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from firmware import select


class FirmwareTests(unittest.TestCase):
    def setUp(self):
        self.raw = Path("build/fw.elf").read_bytes()
        self.elf = ELFFile(io.BytesIO(self.raw))
        self.args = SimpleNamespace(symbol="mix_key", address=None, size=None, include=[], esp32_c3=True)

    def mutate(self, index, field, value):
        raw = bytearray(self.raw)
        pos = self.elf["e_phoff"] + self.elf["e_phentsize"] * index
        struct.pack_into("<I", raw, pos + 4 * field, value)
        return bytes(raw)

    def test_permissions_and_bounds(self):
        for args, expected in [
            ((0,6,7), "expected R, RW or RX"),
            ((0,5,1), "truncated"),
            ((1,2,0x42010000), "overlapping"),
            ((1,2,0x42020000), "outside ESP32"),
            ((1,7,3), "alignment"),
            ((2,2,0xfffffffc), "wrapping"),
            ((2,0,7), "TLS"),
        ]:
            with self.subTest(args=args), self.assertRaisesRegex(ValueError,expected):
                select(self.mutate(*args),self.args,{})

    def test_address_and_symbol(self):
        symbol = select(self.raw,self.args,{})
        raw=bytearray(self.raw)
        # Strip the section table without changing any program header or load byte.
        struct.pack_into("<I",raw,32,0)
        struct.pack_into("<HHH",raw,46,0,0,0)
        with self.assertRaisesRegex(ValueError,"unique"):
            select(bytes(raw),self.args,{})
        self.args.symbol=None
        self.args.address=0x42010000
        self.args.size=16
        self.assertEqual(select(bytes(raw),self.args,{}),symbol)
        for address,size in [(0x42010001,2),(0x42010000,3),(0x3c010000,2),(0x42010000,2048)]:
            self.args.address,self.args.size=address,size
            with self.assertRaises(ValueError):
                select(bytes(raw),self.args,{})

    def test_memory_transformers(self):
        for name in ("AdvanceCounter", "TxFifo"):
            report = json.loads(Path(f"build/{name}.json").read_text())
            self.assertEqual(report["certificate"], "total transform + whole state")
            self.assertIn("theorem transform_correct", Path(f"build/{name}.lean").read_text())

    def test_report(self):
        report=json.loads(Path("build/App.json").read_text())
        self.assertEqual([s["flags"] for s in report["segments"]],[5,4,6])
        self.assertEqual(report["entry"],"0x42010048")
        self.assertEqual(report["segments"][2]["memsz"],8)
        self.assertEqual(report["segments"][2]["filesz"],4)
        self.assertEqual(len(report["calls"]),6)
        self.assertIn("0x40000068",{c["callee"] for c in report["calls"]})
        self.assertEqual(report["certificate"],"whole state only")
        hints=report["analysis_hints"]
        self.assertEqual([x["relative_to_entry"] for x in hints["stack_adjustments"]],[-16,0])
        self.assertIn(("write","sp",-4),{(x["mode"],x["base"],x["offset"]) for x in hints["memory_accesses"]})
        self.assertIn(("write","absolute",0x3fc90004),{(x["mode"],x["base"],x["offset"]) for x in hints["memory_accesses"]})


if __name__=="__main__":
    unittest.main()
