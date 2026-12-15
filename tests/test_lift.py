import re
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest
import hashlib

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import lift
from cfg import CFG, BRANCH


class ProducerTests(unittest.TestCase):
    def test_layout_schema(self):
        good = dict(size=32, sp=32, args=[8, 12], words=[[8, 0], [12, 1]])
        stub = "def layoutCheck : Test\nend Test\n"
        self.assertIn("theorem accepted", lift.layout_contract(good, stub, "Test"))
        with self.assertRaises(ValueError):
            lift.layout_contract(good, "", "Test")
        for bad in (dict(args=[0]*9), dict(args=[False]), dict(size=-1), dict(sp=2**32),
                    dict(words=[[29, 0]]), dict(words=[[0, 0], [3, 0]]), dict(words=[[0, -1]]),
                    dict(words=[[0, 0, 0]]), dict(extras=[])):
            with self.subTest(case=bad), self.assertRaises(ValueError):
                lift.layout_contract(good | bad, stub, "Test")

    def setUp(self):
        self.raw = (ROOT / "artifacts/c_mix.elf").read_bytes()

    def test_path_budget(self):
        ret = lift.Insn("jalr", (0,1,0))
        branch = lambda n: lift.Insn("beq", (10,11,n*4))
        jump = lambda n: lift.Insn("jal", (0,n*4))
        def budget(ops, entry=0, **limits):
            return CFG(ops, range(0, len(ops)*4, 4), entry).path_budget(BRANCH, **limits)
        # A backwards edge to an earlier common return block need not be a loop.
        self.assertEqual(budget([ret, branch(-1), jump(-2)], 1), (3,2))
        self.assertEqual(budget([jump(0), ret], 1), (1,1))
        self.assertIsNone(budget([branch(0), ret]))
        # Two entries to one cyclic component (no dominating natural header).
        self.assertIsNone(budget([branch(2), jump(1), branch(-1), ret]))
        self.assertEqual(budget([branch(1)]*6+[ret]), (7,64))
        self.assertIsNone(budget([branch(1)]*7+[ret]))
        self.assertIsNone(budget([jump(1),ret], max_depth=1))

    def test_unsupported(self):
        base, _, _, code = lift.extract(self.raw)
        for word in (0x00000073, 0x00100073, 0x0000000f, 0xffffffff, 0x00010001,
                     0x00030067, 0x0080006f, 0x0020006f):
            with self.subTest(word=word), self.assertRaises(ValueError):
                lift.decode(word.to_bytes(4, "little")+code[-4:], base)
        with self.assertRaises(ValueError):
            lift.decode(code[:-4], base)
        with self.assertRaises(ValueError):
            lift.decode(code[-4:]+bytes(4), base)  # Even unreachable junk is rejected.

    def test_header(self):
        ph = struct.unpack_from("<I", self.raw, 28)[0]
        for off, value, fmt in [(4, 2, "B"), (5, 2, "B"), (16, 1, "H"), (18, 62, "H"),
                                (24, 0, "I"), (36, 1, "I"), (ph+24, 7, "I"),
                                (ph+20, 32, "I"), (ph+4, 0xfffffffc, "I")]:
            alt = bytearray(self.raw)
            struct.pack_into("<"+fmt, alt, off, value)
            with self.subTest(offset=off), self.assertRaises((ValueError, lift.ELFError)):
                lift.extract(alt)

    def test_elf_binding(self):
        # A second reader, independent of pyelftools, for the nine fixed fixtures.
        paths = sorted((ROOT/"artifacts").glob("*.elf"))
        self.assertEqual(len(paths), 9)
        for p in paths:
            blob = p.read_bytes()
            name = "".join(x.capitalize() for x in p.stem.split("_"))
            src = (ROOT/f"Generated/{name}.lean").read_text()
            self.assertIn(hashlib.sha256(blob).hexdigest(), src)
            entry, ph = struct.unpack_from("<II", blob, 24)
            self.assertEqual(struct.unpack_from("<H", blob, 44)[0], 1)
            kind, off, base, phys, size, mem, flags, _ = struct.unpack_from("<8I", blob, ph)
            self.assertEqual((kind, phys, mem, flags), (1, base, size, 5))
            self.assertIn(f"entry := 0x{entry:08x}", src)
            self.assertIn(f"base := 0x{base:08x}", src)
            region = src.split("text := [")[1].split("]")[0]
            emitted = bytes(int(n,16) for n in re.findall(r"0x([0-9a-f]{2})", region))
            self.assertEqual(emitted, blob[off:off+size])

    def test_mixed_width(self):
        for elf in (ROOT/"artifacts/imc").glob("*.elf"):
            data = elf.read_bytes()
            entry, ph = struct.unpack_from("<II", data, 24)
            _, off, base, _, size, mem, flags, _ = struct.unpack_from("<8I", data, ph)
            self.assertEqual((base, flags, size), (0x42010000, 5, mem))
            name = "IMC" + "".join(x.capitalize() for x in elf.stem.split("_"))
            source = (ROOT/f"Generated/{name}.lean").read_text()
            self.assertIn(f"entry := 0x{entry:08x}", source)
            self.assertIn(f"base := 0x{base:08x}", source)
            region = source.split("text := [")[1].split("]")[0]
            emitted = bytes(int(n,16) for n in re.findall(r"0x([0-9a-f]{2})", region))
            self.assertEqual(emitted, data[off:off+size])
        data = bytearray((ROOT/"artifacts/imc/c_mix.elf").read_bytes())
        base, _, offset, code = lift.extract(data, compressed=True)
        self.assertEqual(code[0] & 3, 3)
        struct.pack_into("<I", data, 24, base+2)
        with self.assertRaisesRegex(ValueError, "entry splits"):
            lift.generate(data, "Bad")
        with self.assertRaisesRegex(ValueError, "invalid target"):
            lift.decode(bytes.fromhex("6f0020008280"), base, [0,4])
        for bad in ("0000", "0290", "0200", "0260"):
            with self.assertRaises(ValueError):
                lift.decode(bytes.fromhex(bad+"8280"), base, [0,2])

    def test_kernel_rejects_tampering(self):
        original = (ROOT/"Generated/CMix.lean").read_text()
        for old, new in [("0x33, 0x85", "0x13, 0x85"),
                         ("(read s 11) *", "(read s 11) +")]:
            modified = original.replace(old, new, 1)
            self.assertNotEqual(original, modified)
            with tempfile.TemporaryDirectory(dir=ROOT/"build") as tmp:
                file = Path(tmp)/"Mutant.lean"
                file.write_text(modified)
                r = subprocess.run(["lake", "env", "lean", file], cwd=ROOT, text=True,
                                   stderr=subprocess.STDOUT, stdout=subprocess.PIPE, timeout=60)
                self.assertNotEqual(r.returncode, 0)
                self.assertRegex(r.stdout, "Tactic .*(rfl|decide).*(failed|proved that the proposition)|is not definitionally equal")


if __name__ == "__main__":
    unittest.main()
